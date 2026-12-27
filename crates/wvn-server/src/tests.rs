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
use wvn_verify::store::verify_store_append;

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
            journal_clock_ms: BoundedSqlInt::new(wall_ms()?)?,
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
            prior
                .clock
                .unwrap()
                .prev_clock_ms
                .checked_add(WRITER_READ_LEASE_MS)?,
            &entries,
        )?;
        let raw = signed(&self.key, &header, entries)?;
        let (candidate, _) =
            verify_store_append(self.temp.path(), prior, &raw, &NativeVerifier, None)?;
        Ok((raw, candidate))
    }
}

#[test]
fn clock_bounds_include_downtime_and_precede_step_clamping() -> Result<()> {
    let prev = BoundedSqlInt::new(50)?;
    let auto = FrameClockClass::WriterAutonomousOnly;
    let claim = FrameClockClass::ClaimWriterEpoch;
    let client = FrameClockClass::ClientOrAdminSigned {
        has_live_global_admin_cmd: false,
    };
    for (wall, class, expected) in [
        (0, auto, 50),
        (500, auto, 500),
        (0, claim, 10_050),
        (3_600_051, auto, 3_600_050),
        (86_400_050, claim, 3_600_050),
        (86_400_050, client, 86_400_050),
    ] {
        assert_eq!(ordinary_clock(prev, wall, class)?.get(), expected);
    }
    for class in [auto, claim, client] {
        let err = ordinary_clock(prev, 86_400_051, class).unwrap_err();
        assert_eq!(err.to_string(), "ERR_CLOCK_JUMP_REQUIRES_ADMIN");
    }
    Ok(())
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
    assert!(
        node.publish_checkpoint(BoundedSqlInt::new(before.clock_ms)?, vec![Null])
            .is_err()
    );
    assert!(!node.halted());
    assert!(
        !fixture
            .temp
            .path()
            .join("checkpoints/2.db.zst")
            .try_exists()?
    );
    node.view
        .snapshot(fixture.temp.path(), before.len)?
        .publish()?;
    let dir = fixture.temp.path().join("checkpoints");
    let staged = dir.join(".wvn-1234-0.tmp");
    let unrelated = dir.join(".wvn-1234-00.tmp");
    std::fs::hard_link(dir.join("2.db.zst"), &staged)?;
    std::fs::write(dir.join("2.db.zst"), b"incompatible orphan")?;
    std::fs::write(&unrelated, b"unrelated")?;
    drop(node);
    let mut reopened = fixture.open()?;
    let restored = reopened.read(STRICT)?;
    assert!(!staged.try_exists()?);
    assert_eq!(std::fs::read(unrelated)?, b"unrelated");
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
        storage::commit_frame(
            root,
            raw,
            fixture.key.verifying_key(),
            candidate,
            &NativeVerifier,
            is_claim,
        )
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
        storage::commit_frame(
            root,
            &raw,
            fixture.key.verifying_key(),
            &candidate,
            &NativeVerifier,
            true
        )
        .is_err()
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

#[test]
fn reader_cancellation_keeps_the_storage_lock_until_cleanup() -> Result<()> {
    let fixture = Fixture::new()?;
    let root = fixture.temp.path();
    let mut writer = fixture.open()?;
    let expired = ReaderPin {
        root,
        deadline: continuous_ms()?,
    };
    assert_eq!(
        expired.check().unwrap_err().to_string(),
        "ERR_READ_PIN_EXPIRED"
    );
    let mut gate = None;
    let err = writer
        .with_reader_pin(|_, pin| {
            pin.check()?;
            let file = storage::lock_file(&root.join(".wvnd/admission.lock"))?;
            gate = Some(Flock::lock(file, FlockArg::LockExclusiveNonblock).map_err(|(_, e)| e)?);
            assert_eq!(pin.check().unwrap_err().to_string(), "ERR_STORAGE_BUSY");
            assert!(storage::pin(root, false).is_err());
            let file = storage::lock_file(&root.join(".wvnd/storage.lock"))?;
            assert!(Flock::lock(file, FlockArg::LockExclusiveNonblock).is_err());
            Ok(())
        })
        .unwrap_err();
    assert_eq!(err.to_string(), "ERR_STORAGE_BUSY");
    drop(gate);
    writer.with_pinned_cut(|cut| {
        assert_eq!(cut.len, 1);
        Ok(())
    })?;
    Ok(())
}

#[test]
fn stalled_reader_prevents_recovery_until_retry() -> Result<()> {
    let fixture = Fixture::new()?;
    let root = fixture.temp.path();
    let guard = storage::pin(root, false)?;
    let error = fixture
        .open()
        .err()
        .context("recovered through a live pin")?;
    assert_eq!(error.to_string(), "ERR_STORAGE_BUSY");
    assert!(!root.join("journal/1.cbor").try_exists()?);
    drop(guard);
    assert_eq!(fixture.open()?.read(STRICT)?.len, 1);
    Ok(())
}

#[test]
fn completed_cache_cycles_release_keys_until_the_next_repo_redaction() -> Result<()> {
    use wvn_cas::RedactedDigestEntry;

    let fixture = Fixture::new()?;
    let root = fixture.temp.path();
    let mut writer = fixture.open()?;
    writer.with_pinned_cut(|cut| {
        assert_eq!(cut.len, 1);
        let lock = storage::lock_file(&root.join(".wvnd/storage.lock"))?;
        assert!(Flock::lock(lock, FlockArg::LockExclusiveNonblock).is_err());
        Ok(())
    })?;
    let _guard = storage::pin(root, true)?;
    let mut state = writer.state.clone();
    let add_cycle = |state: &mut JournalReplayState, repo: &str| -> Result<()> {
        let ordinal = BoundedSqlInt::new(state.journal_len())?;
        let digest = wvn_core::digest_bytes(B3, &ordinal.get().to_be_bytes());
        state.frame_digests.push(digest.clone());
        state.repos.insert(repo.to_owned());
        state.redacted_log.push(RedactedDigestEntry {
            repo_id: SegmentId::parse(repo)?,
            digest,
            redacted_at_ordinal: ordinal,
        });
        storage::finish_purges(root, state, &BTreeSet::new())
    };
    let dir = root.join("cache/acme");
    std::fs::create_dir_all(&dir)?;
    let key = dir.join("old");
    let other = dir.join("new");
    storage::put(&key, b"old generation")?;
    add_cycle(&mut state, "acme")?;
    assert!(!key.try_exists()?);
    storage::put(&key, b"refill")?;
    storage::put(&other, b"new key")?;
    storage::finish_purges(root, &state, &BTreeSet::new())?;
    add_cycle(&mut state, "sibling")?;
    assert_eq!(std::fs::read(&key)?, b"refill");
    assert_eq!(std::fs::read(&other)?, b"new key");
    add_cycle(&mut state, "acme")?;
    assert!(!key.try_exists()? && !other.try_exists()?);
    Ok(())
}

#[test]
fn explicit_cache_roots_disambiguate_flat_and_encoded_repositories() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let mut state = JournalReplayState::default();
    state.repos.extend(["g".into(), "a".into(), "third".into()]);
    let legacy = root.join("cache/g/b");
    std::fs::create_dir_all(&legacy)?;
    std::fs::write(legacy.join("thumb"), b"encoded")?;
    let scan = |repo| storage::cache_inventory(root, &state, &BTreeSet::from([repo]));
    assert!(scan("g").is_err() && scan("a").is_err());
    assert!(scan("third")?.is_empty());
    std::fs::rename(root.join("cache"), root.join("cache-local"))?;
    let flat = root.join("cache-logical/g/b");
    std::fs::create_dir_all(&flat)?;
    std::fs::write(flat.join("thumb"), b"flat")?;
    assert_eq!(std::fs::read(&scan("a")?["a"]["thumb"])?, b"encoded");
    assert_eq!(std::fs::read(&scan("g")?["g"]["b/thumb"])?, b"flat");
    Ok(())
}

#[test]
fn failed_upload_burns_sequence_and_orphans_require_drain_and_strict_age() -> Result<()> {
    use std::time::Duration;
    use wvn_cas::{MemberKind, PackKind, build_raw_pack};
    use wvn_core::{FixedUlid, bounds::ORPHAN_MIN_AGE_MS, digest_bytes, encode_fixed_ulid};
    use wvn_verify::store::discover_pack_files;

    let fixture = Fixture::new()?;
    let root = fixture.temp.path();
    let repo = SegmentId::parse("acme")?;
    let source = root.join("incoming");
    let bytes = b"upload test";
    let (mut raw, _, _, _) = build_raw_pack(
        &repo,
        PackKind::DataPack,
        B3,
        &FixedUlid::from_epoch_seq(PositiveSqlInt::ONE, 90)?,
        &[(digest_bytes(B3, bytes), MemberKind::WholeBlob, bytes)],
    )?;
    let mut writer = fixture.open()?;
    writer.state.repo_hash_algs.insert("acme".into(), B3);
    raw[3] ^= 1;
    std::fs::write(&source, &raw)?;
    assert!(writer.upload(repo.clone(), File::open(&source)?).is_err());
    drop(writer);

    let mut writer = fixture.open()?;
    writer.state.repo_hash_algs.insert("acme".into(), B3);
    raw[3] ^= 1;
    std::fs::write(&source, raw)?;
    let meta = writer.upload(repo.clone(), File::open(&source)?)?;
    let id = encode_fixed_ulid(1, 2)?;
    assert!(meta.physical_key.contains(&id));
    let unrelated = writer.upload(repo.clone(), File::open(&source)?)?;
    let key = &meta.physical_key;
    let path = &discover_pack_files(root)?[key];
    let clock = writer.lease.last_journal_clock_ms.get();
    let set_age = |age| -> Result<()> {
        File::options()
            .write(true)
            .open(path)?
            .set_modified(UNIX_EPOCH + Duration::from_millis(clock - age))?;
        Ok(())
    };
    let _guard = storage::pin(root, true)?;
    set_age(ORPHAN_MIN_AGE_MS + 1)?;
    assert_eq!(writer.reap_at(continuous_ms()? + uploads::DRAIN_MS)?, 0);
    writer.abort_upload(key)?;
    assert_eq!(writer.reap_at(continuous_ms()?)?, 0);
    let after_drain = continuous_ms()? + uploads::DRAIN_MS;
    set_age(ORPHAN_MIN_AGE_MS)?;
    assert_eq!(writer.reap_at(after_drain)?, 0);
    set_age(ORPHAN_MIN_AGE_MS + 1)?;
    writer.state.seen_pack_ulids.insert(id.clone());
    assert_eq!(writer.reap_at(after_drain)?, 0);
    writer.state.seen_pack_ulids.remove(&id);
    // The second reservation expires during this scan. It must not
    // prevent deleting the first incarnation of the same pack bytes.
    assert_eq!(writer.reap_at(after_drain + 30 * 60_000)?, 1);
    assert!(!path.try_exists()?);
    assert!(discover_pack_files(root)?.contains_key(&unrelated.physical_key));
    let (hi, lo) = encode_local_nibble_segment(&repo);
    let receipts = root
        .join("authority/deletes/pack")
        .join(hi)
        .join(lo)
        .join(&id);
    let done = receipts.join(format!("{id}.done.cbor"));
    assert_eq!(storage::read_record(&done)?.as_array()?[3], Uint(0));
    // Simulate exit between unlink and the terminal observation.
    std::fs::remove_file(&done)?;
    storage::put(
        &root.join(".wvnd/reaping.cbor"),
        &cbor_encode(&Text(key.clone()))?,
    )?;
    drop(_guard);
    drop(writer);
    let mut writer = fixture.open()?;
    assert_eq!(storage::read_record(&done)?.as_array()?[3], Uint(1));
    let _guard = storage::pin(root, true)?;
    assert_eq!(writer.reap_at(continuous_ms()? + uploads::DRAIN_MS)?, 0);
    assert_eq!(storage::read_record(&done)?.as_array()?[3], Uint(1));
    Ok(())
}
