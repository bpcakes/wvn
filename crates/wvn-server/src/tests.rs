use super::*;
use crate::providers::NativeVerifier;
use std::collections::BTreeMap;
use std::sync::Barrier;
use tempfile::TempDir;
use wvn_core::{
    CborValue::{Array, Bytes, Null, Text, Uint},
    HashAlg::Blake3_256 as B3,
    SigAlg,
};
use wvn_kernel::{FrameHeader, compute_disclosed_entry_commitments, compute_entries_root};
use wvn_sim::{OpenSslPqcKeypair, OpenSslPqcVerifier};

const STRICT: ReadFreshness = ReadFreshness::ReadCut {
    min_seen_ordinal: None,
};

struct Fixture {
    temp: TempDir,
    genesis: Digest,
    key: OpenSslPqcKeypair,
}

fn signed(key: &OpenSslPqcKeypair, header: &FrameHeader, entries: Vec<V>) -> Result<Vec<u8>> {
    let raw = header.encode_canonical()?;
    let signature = key.sign(domains::JFRAME_SIG, &raw)?;
    Ok(cbor_encode(&Array(vec![
        Bytes(raw),
        key.key_id().to_cbor(),
        signature.to_cbor(),
        Array(entries),
    ]))?)
}

impl Fixture {
    fn new() -> Result<Self> {
        let temp = tempfile::tempdir()?;
        let cli = OpenSslPqcVerifier::discover()?;
        let pair =
            |label: &[u8]| OpenSslPqcKeypair::from_seed_label(&cli, SigAlg::MlDsa87, label, B3);
        let key = pair(b"writer-test")?;
        let issuer = pair(b"issuer-test")?;
        let admin = pair(b"admin-test")?;
        let genesis_entry = Array(vec![
            Null,
            Uint(0),
            Array(vec![
                Text("admin".into()),
                Uint(0),
                admin.key_id().to_cbor(),
                admin.verifying_key().to_cbor(),
                Text("issuer".into()),
                issuer.key_id().to_cbor(),
                issuer.verifying_key().to_cbor(),
                Text("writer".into()),
                key.key_id().to_cbor(),
                key.verifying_key().to_cbor(),
            ]),
        ]);
        let leaf =
            compute_disclosed_entry_commitments(B3, 0, 0, &genesis_entry, &BTreeMap::new())?.2;
        let header = FrameHeader {
            ordinal: BoundedSqlInt::ZERO,
            prev_frame_digest: None,
            writer_epoch: PositiveSqlInt::ONE,
            writer_node_id: SegmentId::parse("writer")?,
            journal_clock_ms: BoundedSqlInt::new(1000)?,
            entry_count: 1,
            entries_root: compute_entries_root(B3, &[leaf])?,
        };
        let genesis = header.frame_digest()?;
        let raw = signed(&key, &header, vec![genesis_entry])?;
        bootstrap(temp.path(), &genesis, &raw, &NativeVerifier)?;
        Ok(Self { temp, genesis, key })
    }

    fn open(&self) -> Result<Writer<'_>> {
        Writer::open(
            Options {
                store: self.temp.path(),
                genesis: &self.genesis,
                expected_tip: None,
                node: SegmentId::parse("writer")?,
                claim: None,
                rebuild_view: false,
            },
            Providers {
                signer: &self.key,
                verifier: &NativeVerifier,
                codec: None,
            },
        )
    }

    fn claim(
        &self,
        prior: &JournalReplayState,
        reason: &str,
    ) -> Result<(Vec<u8>, JournalReplayState)> {
        let entries = vec![Array(vec![
            Null,
            Uint(1),
            Array(vec![Uint(2), Text("writer".into()), Text(reason.into())]),
        ])];
        let header = prior.propose_header(
            SegmentId::parse("writer")?,
            BoundedSqlInt::new(11000)?,
            &entries,
        )?;
        let raw = signed(&self.key, &header, entries)?;
        let (candidate, _) =
            verify_store_append(self.temp.path(), prior, &raw, &NativeVerifier, None)?;
        Ok((raw, candidate))
    }
}

#[test]
fn crash_after_put_before_wal_ack_is_replayed_exactly_once() -> Result<()> {
    let fixture = Fixture::new()?;
    let mut node = fixture.open()?;
    ensure!(fixture.open().is_err(), "local node lock was not held");
    node.view.interrupt_cursor_commit()?;
    let err = node.checkpoint().unwrap_err();
    ensure!(
        err.to_string().contains("simulated cursor failure"),
        "{err:#}"
    );
    assert!(node.halted());
    assert!(node.read(STRICT).is_err());
    assert_eq!(node.view.cut()?, (1, fixture.genesis.bytes().to_vec()));
    assert!(fixture.temp.path().join("journal/1.cbor").is_file());
    drop(node);
    let mut recovered = fixture.open()?;
    let cut = recovered.read(STRICT)?;
    assert_eq!((cut.len, cut.restored_len), (2, 1));
    assert_eq!(recovered.state.checkpoints_catalog.len(), 1);
    recovered.checkpoint()?;
    assert_eq!(recovered.read(STRICT)?.len, 3);
    Ok(())
}

#[test]
fn interruption_before_checkpoint_frame_never_grants_snapshot_authority() -> Result<()> {
    let fixture = Fixture::new()?;
    let mut node = fixture.open()?;
    node.checkpoint()?;
    let before = node.read(STRICT)?;
    node.view.snapshot(fixture.temp.path(), before.len)?;
    drop(node);
    let mut reopened = fixture.open()?;
    let restored = reopened.read(STRICT)?;
    assert_eq!(restored.tip, before.tip);
    assert_eq!(restored.restored_len, 1);
    reopened.checkpoint()?;
    assert_eq!(reopened.read(STRICT)?.len, 3);
    Ok(())
}

#[test]
fn conditional_race_retries_the_exact_winner_and_fences_only_the_active_loser() -> Result<()> {
    let fixture = Fixture::new()?;
    let mut active = fixture.open()?;
    let prior = &active.state;
    let left = fixture.claim(prior, "left")?;
    let right = fixture.claim(prior, "right")?;
    let root = fixture.temp.path();
    let barrier = Barrier::new(2);
    let offer = |(raw, candidate): &(Vec<u8>, JournalReplayState), is_claim| {
        storage::commit_frame(root, raw, prior, candidate, &NativeVerifier, is_claim)
    };
    let (a, b) = std::thread::scope(|s| {
        let a = s.spawn(|| {
            barrier.wait();
            offer(&left, true)
        });
        let b = s.spawn(|| {
            barrier.wait();
            offer(&right, true)
        });
        (a.join().unwrap(), b.join().unwrap())
    });
    let (winner, loser, error) = match (a, b) {
        (Ok(()), Err(e)) => (&left, &right, e),
        (Err(e), Ok(())) => (&right, &left, e),
        outcome => panic!("expected exactly one winner: {outcome:?}"),
    };
    assert!(error.to_string().contains("ERR_TAKEOVER_LOST"));
    offer(winner, true)?;
    assert!(
        offer(loser, false)
            .unwrap_err()
            .to_string()
            .contains("ERR_WRITER_FENCED")
    );
    assert_eq!(read_journal_frame(root, 1)?, winner.0);
    assert!(active.read(STRICT).is_err());
    assert!(active.halted());
    assert!(active.checkpoint().is_err());
    assert!(!root.join("journal/2.cbor").try_exists()?);
    Ok(())
}

#[test]
fn retry_revalidates_the_winning_signature_even_with_an_equal_digest() -> Result<()> {
    let fixture = Fixture::new()?;
    let node = fixture.open()?;
    let (raw, candidate) = fixture.claim(&node.state, "retry")?;
    let mut frame = wvn_kernel::SignedJournalFrame::decode_on_disk(&raw)?;
    let mut signature = frame.writer_sig.sig_bytes().to_vec();
    signature[0] ^= 1;
    frame.writer_sig = wvn_core::Signature::new(frame.writer_sig.alg(), signature)?;
    let invalid = cbor_encode(&Array(vec![
        Bytes(frame.header_cbor),
        frame.writer_key_id.to_cbor(),
        frame.writer_sig.to_cbor(),
        Array(frame.entries),
    ]))?;
    let root = fixture.temp.path();
    storage::put(&root.join("journal/1.cbor"), &invalid)?;
    assert!(
        storage::commit_frame(root, &raw, &node.state, &candidate, &NativeVerifier, true).is_err()
    );
    Ok(())
}

#[test]
fn only_access_removals_need_the_takeover_drain() -> Result<()> {
    let access = |kind, flag| -> Result<_> {
        let bytes = cbor_encode(&Array(vec![
            Uint(1),
            Uint(2),
            Text("admin".into()),
            Text("grant".into()),
            Uint(1),
            Uint(2),
            Array(vec![Uint(7), Array(vec![Uint(kind), Array(vec![flag])])]),
        ]))?;
        Ok(Array(vec![
            Null,
            Uint(7),
            Array(vec![Array(vec![Bytes(bytes)])]),
        ]))
    };
    for kind in [0, 1] {
        assert!(narrows(&access(kind, V::Bool(false))?)?);
        assert!(!narrows(&access(kind, V::Bool(true))?)?);
    }
    assert!(!narrows(&access(2, Text("acme".into()))?)?);
    assert!(narrows(&Array(vec![Null, Uint(8), Array(vec![])]))?);
    assert!(narrows(&Array(vec![
        Text("acme".into()),
        Uint(20),
        Array(vec![])
    ]))?);
    Ok(())
}
