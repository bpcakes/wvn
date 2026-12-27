//! Bounded-memory two-pass streaming `WVNBNDL1` `PortableBundle` verifier (`PS-WIRE-REL-01`,
//! `PS-CORE-05`).

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wvn_cas::{
    BundleStreamReader, SignedPortableBundleManifest, ZstdCodec, verify_bundle_meta_page_schedule,
};
use wvn_core::cbor::encode as cbor_encode;
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::SegmentId;
use wvn_kernel::{JournalReplayState, scan_bundle_frame_repo_seeds};

use crate::historical_members::HistoricalPackStore;

static BUNDLE_SPOOL_SEQ: AtomicU64 = AtomicU64::new(0);

/// Summary returned by [`verify_portable_bundle_reader`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleVerificationReport {
    pub manifest: SignedPortableBundleManifest,
    pub manifest_signer: String,
    pub journal_len: u64,
    pub tip_frame_digest: Digest,
    pub verified_packs: usize,
    pub verified_retired_widx: usize,
    pub state: JournalReplayState,
}

struct SpoolDirGuard(PathBuf);

impl SpoolDirGuard {
    fn create() -> Result<Self> {
        let seq = BUNDLE_SPOOL_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("wvn-bundle-verify-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir).map_err(|e| {
            CoreError::InvalidBundle(format!("create bundle spool dir failed: {e}"))
        })?;
        Ok(Self(dir))
    }
}

impl Drop for SpoolDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Stream and cryptographically verify an entire `WVNBNDL1` `PortableBundle` from any
/// `std::io::Read` source (`PS-WIRE-REL-01`, `PS-CORE-05`). Frame and pack
/// payloads are spooled to disk. Indexes and replay state grow with history.
///
/// 1. Streams `BundleMetaPage`s one by one without buffering raw CBOR pages or re-encoding the
///    inventory, checking page digests, ascending keys, zero disclosure, totals, and canonical
///    greedy column-order schedule via `verify_bundle_meta_page_schedule`.
/// 2. Streams `SignedJournalFrame`s into Pass 1 `JournalReplayState` while spooling verified frame
///    bytes sequentially to a private temp file; verifies `tip_frame_digest`, inventory equality,
///    and `SignedPortableBundleManifest` PQC signature + `GlobalAdmin` / `RepoAdmin(filter_repo)`.
/// 3. Streams every pack incrementally into private spooled pack files, checks strict EOF, and
///    builds [`HistoricalPackStore`] verifying EVERY pack's checksum, `.widx`, `RawDict0`, member
///    content IDs, and `RetiredWidx` (`kind = 16`) payloads.
/// 4. Runs Pass 2 full content-aware replay over the spooled frames against [`HistoricalPackStore`].
pub fn verify_portable_bundle_reader<R: Read>(
    reader: R,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
    codec: Option<&dyn ZstdCodec>,
) -> Result<BundleVerificationReport> {
    let mut stream = BundleStreamReader::open(reader)?;
    let signed_manifest = stream.signed_manifest().clone();
    let filter_repo = signed_manifest
        .manifest
        .filter_repo
        .as_ref()
        .map(SegmentId::as_str)
        .map(str::to_owned);

    // 1. Stream `BundleMetaPage`s one by one; retain ONLY decoded inventory + per-row CBOR lengths
    //    (ZERO buffering of raw pages or duplicate re-encoded pages!).
    let mut expected_packs = Vec::new();
    let mut expected_reds = Vec::new();
    let mut expected_rrefs = Vec::new();
    let mut page_row_counts = Vec::new();
    let mut p_lens = Vec::new();
    let mut r_lens = Vec::new();
    let mut t_lens = Vec::new();

    while let Some((page, _raw)) = stream.next_meta_page()? {
        page_row_counts.push((
            page.packs.len(),
            page.redacted_digests.len(),
            page.retired_refs.len(),
        ));
        for pm in page.packs {
            p_lens.push(cbor_encode(&pm.to_cbor())?.len());
            expected_packs.push(pm);
        }
        for rd in page.redacted_digests {
            r_lens.push(cbor_encode(&rd.to_cbor())?.len());
            expected_reds.push(rd);
        }
        for rr in page.retired_refs {
            t_lens.push(cbor_encode(&rr.to_cbor())?.len());
            expected_rrefs.push(rr);
        }
    }
    verify_bundle_meta_page_schedule(&page_row_counts, &p_lens, &r_lens, &t_lens)?;
    drop((page_row_counts, p_lens, r_lens, t_lens));

    let spool = SpoolDirGuard::create()?;
    let frames_spool_path = spool.0.join("frames.spool");

    // 2. Stream raw frames sequentially into `frames.spool` while pre-scanning disclosed
    //    `CreateRepository` `repo_scope_seed` values (so filtered bundles whose target repository
    //    is created AFTER earlier repositories' withheld frames can still verify non-omission),
    //    then replay Pass 1 over the spooled frames.
    let mut pre_scanned_seeds: BTreeMap<String, [u8; 32]> = BTreeMap::new();
    let mut frame_count = 0u64;
    {
        let mut fw =
            BufWriter::new(File::create(&frames_spool_path).map_err(|e| {
                CoreError::InvalidBundle(format!("create frame spool failed: {e}"))
            })?);
        while let Some(frame_raw) = stream.next_frame()? {
            scan_bundle_frame_repo_seeds(&frame_raw, &mut pre_scanned_seeds)?;
            let flen = u32::try_from(frame_raw.len())
                .map_err(|_| CoreError::InvalidBundle("frame length exceeds u32".into()))?;
            fw.write_all(&flen.to_be_bytes())
                .and_then(|()| fw.write_all(&frame_raw))
                .map_err(|e| CoreError::InvalidBundle(format!("write frame spool failed: {e}")))?;
            frame_count += 1;
        }
        fw.flush()
            .map_err(|e| CoreError::InvalidBundle(format!("flush frame spool failed: {e}")))?;
    }

    let mut pass1 = JournalReplayState::new(Some(genesis_anchor.clone()));
    {
        let mut fr = BufReader::new(
            File::open(&frames_spool_path)
                .map_err(|e| CoreError::InvalidBundle(format!("open frame spool failed: {e}")))?,
        );
        let mut len_buf = [0u8; 4];
        let mut frame_buf = Vec::new();
        for _ in 0..frame_count {
            fr.read_exact(&mut len_buf).map_err(|e| {
                CoreError::InvalidBundle(format!("read spooled frame len failed: {e}"))
            })?;
            let flen = u32::from_be_bytes(len_buf) as usize;
            frame_buf.resize(flen, 0);
            fr.read_exact(&mut frame_buf)
                .map_err(|e| CoreError::InvalidBundle(format!("read spooled frame failed: {e}")))?;
            pass1.apply_bundle_frame_with_seeds_and_store(
                &frame_buf,
                filter_repo.as_deref(),
                Some(&pre_scanned_seeds),
                verifier,
                None,
            )?;
        }
    }

    let tip = pass1
        .tip_frame_digest()
        .ok_or_else(|| CoreError::InvalidBundle("empty bundle frame stream".into()))?
        .clone();
    if tip != signed_manifest.manifest.tip_frame_digest {
        return Err(CoreError::InvalidBundle(
            "bundle tip_frame_digest disagrees with replayed journal tip".into(),
        ));
    }
    if let Some(exp) = expected_tip {
        if &tip != exp {
            return Err(CoreError::InvalidBundle(
                "bundle tip_frame_digest disagrees with expected_tip".into(),
            ));
        }
    }
    if let Some(ref f_repo) = filter_repo {
        if !pass1.repos.contains(f_repo) {
            return Err(CoreError::InvalidBundle(format!(
                "filtered bundle for {f_repo:?} omitted its CreateRepository entry"
            )));
        }
    }

    // 3. Reconcile replayed active packs, redactions, and retired_refs with BundleMetaPages.
    if pass1.active_pack_metas(filter_repo.as_deref()) != expected_packs
        || pass1.redacted_entries(filter_repo.as_deref()) != expected_reds
        || pass1.retired_pack_refs(filter_repo.as_deref()) != expected_rrefs
    {
        return Err(CoreError::InvalidBundle(
            "PortableBundle active packs, redactions, or retired_refs disagree with replayed log"
                .into(),
        ));
    }

    // 4. Verify SignedPortableBundleManifest PQC signature and GlobalAdmin / RepoAdmin role.
    let manifest_signer = pass1.identity.verify_bundle_manifest_signer(
        filter_repo.as_deref(),
        &signed_manifest.manifest_cbor,
        &signed_manifest.signer_key_id,
        &signed_manifest.sig,
        verifier,
    )?;

    // 5. Stream every pack from the bundle into private spooled files in O(64 KiB) chunks,
    //    enforcing exact pack ordering, byte lengths, and strict EOF before Pass 2.
    let mut spooled_packs: BTreeMap<String, PathBuf> = BTreeMap::new();
    for (idx, expected_meta) in expected_packs.iter().enumerate() {
        let ppath = spool.0.join(format!("pack_{idx}.bin"));
        let mut pw = BufWriter::new(File::create(&ppath).map_err(|e| {
            CoreError::InvalidBundle(format!("create pack spool file failed: {e}"))
        })?);
        let Some(pkey) = stream.stream_copy_next_pack(expected_meta, &mut pw)? else {
            return Err(CoreError::InvalidBundle(
                "bundle ended before all declared packs were streamed".into(),
            ));
        };
        pw.flush()
            .map_err(|e| CoreError::InvalidBundle(format!("flush pack spool failed: {e}")))?;
        spooled_packs.insert(pkey, ppath);
    }
    stream.finish()?;

    // 6. Build and fully verify EVERY pack's members + RetiredWidx payloads via HistoricalPackStore.
    let mut redacted_at: BTreeMap<(String, Vec<u8>), u64> = BTreeMap::new();
    for r in &pass1.redacted_log {
        redacted_at
            .entry((r.repo_id.as_str().to_owned(), r.digest.bytes().to_vec()))
            .or_insert(r.redacted_at_ordinal.get());
    }
    let pack_store = HistoricalPackStore::build_and_verify(
        &expected_packs,
        &spooled_packs,
        &expected_rrefs,
        &pass1.retired_at_ordinal,
        redacted_at,
        std::mem::take(&mut pass1.live_redacted_by_repo),
        codec,
    )?;

    drop((
        pass1,
        expected_packs,
        expected_rrefs,
        expected_reds,
        spooled_packs,
    ));

    // 7. Pass 2: full content-aware semantic replay over spooled frames against HistoricalPackStore.
    let mut pass2 = JournalReplayState::new(Some(genesis_anchor.clone()));
    let mut fr = BufReader::new(
        File::open(&frames_spool_path)
            .map_err(|e| CoreError::InvalidBundle(format!("reopen frame spool failed: {e}")))?,
    );
    let mut len_buf = [0u8; 4];
    let mut frame_buf = Vec::new();
    for _ in 0..frame_count {
        fr.read_exact(&mut len_buf)
            .map_err(|e| CoreError::InvalidBundle(format!("read spooled frame len failed: {e}")))?;
        let flen = u32::from_be_bytes(len_buf) as usize;
        frame_buf.resize(flen, 0);
        fr.read_exact(&mut frame_buf)
            .map_err(|e| CoreError::InvalidBundle(format!("read spooled frame failed: {e}")))?;
        pass2.apply_bundle_frame_with_seeds_and_store(
            &frame_buf,
            filter_repo.as_deref(),
            Some(&pre_scanned_seeds),
            verifier,
            Some(&pack_store),
        )?;
    }

    Ok(BundleVerificationReport {
        manifest: signed_manifest,
        manifest_signer,
        journal_len: pass2.journal_len(),
        tip_frame_digest: tip,
        verified_packs: pack_store.verified_pack_count(),
        verified_retired_widx: pack_store.verified_retired_count(),
        state: pass2,
    })
}
