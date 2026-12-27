//! Two-pass offline 2050 verification of raw on-disk `PackStore` directories (`PS-CORE-05`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::path::{Path, PathBuf};

use wvn_cas::{ZstdCodec, decode_local_nibble_segment, verify_pack_seek_streaming};
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_kernel::JournalReplayState;

use crate::historical_members::HistoricalPackStore;

/// Summary returned by [`verify_store_directory`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreVerificationReport {
    pub journal_len: u64,
    pub tip_frame_digest: Digest,
    pub verified_active_packs: usize,
    pub verified_unreferenced_packs: usize,
    pub verified_retired_widx: usize,
    pub state: JournalReplayState,
}

// RedactContent is a singleton with at least one target. Its ordinal identifies
// every retired key in that operation, including packs with no target bytes.
fn purge_inventory<'a>(
    retired_at: &'a BTreeMap<String, u64>,
    redaction_frames: &BTreeSet<u64>,
    archived_copies: impl Iterator<Item = &'a String>,
) -> BTreeSet<String> {
    retired_at
        .iter()
        .filter_map(|(key, ord)| redaction_frames.contains(ord).then_some(key))
        .chain(archived_copies)
        .cloned()
        .collect()
}

/// Index physical pack paths by their logical keys in either supported directory layout.
pub fn discover_pack_files(store_dir: &Path) -> Result<BTreeMap<String, PathBuf>> {
    // Discover all pack files under `store_dir/packs/`, normalizing LocalPackStore `a-p` nibbles.
    let mut disk_packs: BTreeMap<String, PathBuf> = BTreeMap::new();
    let pdir = store_dir.join("packs");
    if pdir
        .try_exists()
        .map_err(|e| CoreError::InvalidPack(e.to_string()))?
    {
        if pdir.is_symlink() {
            return Err(CoreError::InvalidPack(
                "pack directory is a symbolic link".into(),
            ));
        }
        let mut stack = vec![pdir];
        while let Some(dir) = stack.pop() {
            let entries = std::fs::read_dir(&dir).map_err(|e| {
                CoreError::InvalidPack(format!("cannot read packs dir {dir:?}: {e}"))
            })?;
            for ent in entries {
                let ent =
                    ent.map_err(|e| CoreError::InvalidPack(format!("pack dir entry error: {e}")))?;
                let path = ent.path();
                let kind = ent
                    .file_type()
                    .map_err(|e| CoreError::InvalidPack(e.to_string()))?;
                if kind.is_symlink() {
                    return Err(CoreError::InvalidPack("symbolic link in pack store".into()));
                }
                if kind.is_dir() {
                    stack.push(path);
                } else if kind.is_file() {
                    let ext = path.extension().and_then(|s| s.to_str());
                    if matches!(ext, Some("wtpack" | "wdpack")) {
                        let rel = path.strip_prefix(store_dir).map_err(|e| {
                            CoreError::InvalidPack(format!("pack path prefix error: {e}"))
                        })?;
                        let parts: Vec<&str> = rel
                            .components()
                            .map(|c| c.as_os_str().to_str())
                            .collect::<Option<Vec<_>>>()
                            .ok_or_else(|| {
                                CoreError::InvalidPack("non-UTF8 pack path on disk".into())
                            })?;
                        let logical_key = if parts.len() == 5
                            && parts[0] == "packs"
                            && matches!(parts[3], "trees" | "data")
                        {
                            if let Ok(seg) = decode_local_nibble_segment(parts[1], parts[2]) {
                                format!("packs/{}/{}/{}", seg.as_str(), parts[3], parts[4])
                            } else {
                                parts.join("/")
                            }
                        } else {
                            parts.join("/")
                        };
                        if disk_packs.insert(logical_key.clone(), path).is_some() {
                            return Err(CoreError::InvalidPack(format!(
                                "duplicate logical pack key on disk: {logical_key:?}"
                            )));
                        }
                    }
                }
            }
        }
    }
    Ok(disk_packs)
}

/// Read one journal frame with the wire limit enforced before allocation.
pub fn read_journal_frame(root: &Path, ordinal: u64) -> Result<Vec<u8>> {
    use std::io::Read;
    use wvn_core::bounds::MAX_JOURNAL_FRAME_BYTES;
    let path = root.join("journal").join(format!("{ordinal}.cbor"));
    let io = |e| CoreError::InvalidFrame(format!("read {path:?}: {e}"));
    let meta = path.symlink_metadata().map_err(io)?;
    if !meta.is_file() || meta.len() > MAX_JOURNAL_FRAME_BYTES as u64 {
        return Err(CoreError::InvalidFrame(format!(
            "invalid journal object {path:?}"
        )));
    }
    let mut raw = Vec::with_capacity(meta.len() as usize);
    File::open(&path)
        .map_err(io)?
        .take(MAX_JOURNAL_FRAME_BYTES as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(io)?;
    if raw.len() as u64 != meta.len() {
        return Err(CoreError::InvalidFrame(
            "journal frame changed while reading".into(),
        ));
    }
    Ok(raw)
}

// Count canonical names without retaining/sorting an ordinal vector. A
// directory cannot contain two identical names, so count == max + 1 proves
// contiguity once aliases (including zero padding) have been rejected.
fn journal_len(root: &Path) -> Result<u64> {
    let dir = root.join("journal");
    let io = |e| CoreError::InvalidFrame(format!("journal directory {dir:?}: {e}"));
    if !dir.symlink_metadata().map_err(io)?.is_dir() {
        return Err(CoreError::InvalidFrame(
            "expected a local journal directory".into(),
        ));
    }
    let mut count = 0u64;
    let mut max = 0u64;
    for entry in std::fs::read_dir(&dir).map_err(io)? {
        let entry = entry.map_err(io)?;
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("cbor") {
            continue;
        }
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| CoreError::InvalidFrame("non-UTF8 journal filename".into()))?;
        let ordinal: u64 = stem.parse().map_err(|_| {
            CoreError::InvalidFrame(format!("non-numeric journal filename {stem:?}"))
        })?;
        if ordinal > wvn_core::bounds::MAX_JOURNAL_ORDINAL
            || stem != ordinal.to_string()
            || !entry.file_type().map_err(io)?.is_file()
        {
            return Err(CoreError::InvalidFrame(format!(
                "invalid journal object {path:?}"
            )));
        }
        max = max.max(ordinal);
        count += 1;
    }
    if count != max + 1 {
        return Err(CoreError::InvalidFrame(
            "non-contiguous or empty journal/<ordinal>.cbor directory".into(),
        ));
    }
    Ok(count)
}
/// Offline 2050 verification of a raw on-disk `PackStore` directory (`journal/0..N.cbor` + `packs/`).
///
/// Executes BOTH mandatory verification passes (`PS-CORE-05`):
/// 1. **Pass 1**: Replays `journal/0..N.cbor`, verifies signatures/clock/footprints/inventories,
///    discovers all packs (normalizing `LocalPackStore` `a-p` nibble paths), verifies EVERY active
///    pack's footer, BLAKE3-256 checksum, `.widx`, `RawDict0`, EVERY member frame + content ID, and
///    every `RetiredWidx` (`kind = 16`) payload, plus audits all unreferenced packs on disk for
///    zero surviving redacted digests (`ERR_UNPURGED_REDACTED_PACK`).
/// 2. **Pass 2**: Replays `journal/0..N.cbor` against the verified [`HistoricalPackStore`] enforcing
///    full historical content-aware semantics across every log entry.
pub fn verify_store_directory(
    store_dir: &Path,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
    codec: Option<&dyn ZstdCodec>,
) -> Result<StoreVerificationReport> {
    let (report, _) = verify_directory(
        store_dir,
        genesis_anchor,
        expected_tip,
        verifier,
        codec,
        false,
    )?;
    Ok(report)
}

/// Recover a writer's disposable view after an interrupted purge. Complete
/// both verification passes. The keys cover signed redaction retirements
/// and earlier retired copies of the erased bytes. No read or acknowledgement is safe
/// until these keys have been removed. Ordinary verification stays strict.
pub fn inspect_store_for_recovery(
    store_dir: &Path,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
    codec: Option<&dyn ZstdCodec>,
) -> Result<(StoreVerificationReport, BTreeSet<String>)> {
    verify_directory(
        store_dir,
        genesis_anchor,
        expected_tip,
        verifier,
        codec,
        true,
    )
}

fn verify_directory(
    store_dir: &Path,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
    codec: Option<&dyn ZstdCodec>,
    recover: bool,
) -> Result<(StoreVerificationReport, BTreeSet<String>)> {
    let len = journal_len(store_dir)?;
    // Pass 1: cryptographic journal fold & inventory collection.
    let mut pass1 = JournalReplayState::new(Some(genesis_anchor.clone()));
    for ord in 0..len {
        let raw = read_journal_frame(store_dir, ord)?;
        pass1.apply_on_disk_frame(&raw, verifier)?;
    }

    let tip = pass1
        .tip_frame_digest()
        .ok_or_else(|| CoreError::InvalidFrame("empty store journal".into()))?
        .clone();
    if let Some(exp) = expected_tip {
        if &tip != exp {
            return Err(CoreError::InvalidFrame(
                "store tip_frame_digest disagrees with expected_tip".into(),
            ));
        }
    }

    let (pack_store, verified_unreferenced_packs, pending) =
        verify_catalog(store_dir, pass1, codec, recover)?;
    // Pass 2: complete historical content-aware semantic replay against verified HistoricalPackStore.
    let mut pass2 = JournalReplayState::new(Some(genesis_anchor.clone()));
    for ord in 0..len {
        let raw = read_journal_frame(store_dir, ord)?;
        pass2.apply_on_disk_frame_with_store(&raw, verifier, Some(&pack_store))?;
    }

    if pass2.tip_frame_digest() != Some(&tip) || journal_len(store_dir)? != len {
        return Err(CoreError::InvalidFrame(
            "store journal changed between verification passes".into(),
        ));
    }
    Ok((
        StoreVerificationReport {
            journal_len: pass2.journal_len(),
            tip_frame_digest: tip,
            verified_active_packs: pack_store.verified_pack_count(),
            verified_unreferenced_packs,
            verified_retired_widx: pack_store.verified_retired_count(),
            state: pass2,
        },
        pending,
    ))
}

fn verify_catalog<'a>(
    store_dir: &Path,
    mut pass1: JournalReplayState,
    codec: Option<&'a dyn ZstdCodec>,
    recover: bool,
) -> Result<(HistoricalPackStore<'a>, usize, BTreeSet<String>)> {
    let disk_packs = discover_pack_files(store_dir)?;
    let active_metas = pass1.active_pack_metas(None);
    let active_keys: BTreeSet<&str> = active_metas
        .iter()
        .map(|m| m.physical_key.as_str())
        .collect();

    let mut redaction_frames = BTreeSet::new();
    let mut redacted_at: BTreeMap<(String, Vec<u8>), u64> = BTreeMap::new();
    for r in &pass1.redacted_log {
        redaction_frames.insert(r.redacted_at_ordinal.get());
        redacted_at
            .entry((r.repo_id.as_str().to_owned(), r.digest.bytes().to_vec()))
            .or_insert(r.redacted_at_ordinal.get());
    }

    // Authenticate every archived index before authorizing a purge of an
    // earlier retired copy. An unregistered orphan can never authorize itself.
    let pack_store = HistoricalPackStore::build_and_verify(
        &active_metas,
        &disk_packs,
        &pass1.retired_refs,
        &pass1.retired_at_ordinal,
        redacted_at,
        std::mem::take(&mut pass1.live_redacted_by_repo),
        codec,
    )?;
    let purge_keys = purge_inventory(
        &pass1.retired_at_ordinal,
        &redaction_frames,
        pack_store.erased_retirements(),
    );
    for key in &purge_keys {
        if active_keys.contains(key.as_str()) || (!recover && disk_packs.contains_key(key)) {
            return Err(CoreError::protocol(
                "ERR_UNPURGED_REDACTED_PACK",
                format!("pack {key:?} in the redaction inventory is still present"),
            ));
        }
    }

    // Audit any unreferenced/draining packs on disk: valid structure and ZERO redacted digests.
    let mut verified_unreferenced_packs = 0usize;
    for (pkey, path) in &disk_packs {
        if active_keys.contains(pkey.as_str()) || purge_keys.contains(pkey) {
            continue;
        }
        let file = File::open(path)
            .map_err(|e| CoreError::InvalidPack(format!("open extra pack {path:?} failed: {e}")))?;
        let (_footer, _widx_dig, entries) = verify_pack_seek_streaming(file)?;
        let parts: Vec<&str> = pkey.split('/').collect();
        let repo_name = if parts.len() >= 4 { parts[1] } else { "" };
        if let Some(redacted) = pack_store.erased_ids(repo_name) {
            if entries.iter().any(|e| redacted.contains(&e.member_id)) {
                return Err(CoreError::protocol(
                    "ERR_UNPURGED_REDACTED_PACK",
                    format!("unreferenced/retired pack {pkey:?} on disk contains redacted digest"),
                ));
            }
        }
        verified_unreferenced_packs += 1;
    }

    Ok((pack_store, verified_unreferenced_packs, purge_keys))
}

/// Validate a proposed signed frame against a previously verified full-store
/// cut. An append must still win the conditional write at this exact ordinal.
/// Only the new frame runs twice, and purely administrative frames need no
/// new pack reads. The authoritative state is untouched on every failure.
pub fn verify_store_append(
    store_dir: &Path,
    prior: &JournalReplayState,
    raw: &[u8],
    verifier: &dyn PqcVerifier,
    codec: Option<&dyn ZstdCodec>,
) -> Result<(JournalReplayState, BTreeSet<String>)> {
    let mut first = prior.clone();
    first.apply_on_disk_frame(raw, verifier)?;
    let frame = wvn_kernel::SignedJournalFrame::decode_on_disk(raw)?;
    if frame
        .entries
        .iter()
        .all(|e| wvn_kernel::parse_log_entry_envelope(e).is_ok_and(|(_, tag, _)| tag <= 9))
    {
        return Ok((first, BTreeSet::new()));
    }
    let redaction = first.redacted_log.len() > prior.redacted_log.len();
    let (packs, _, purge_keys) = verify_catalog(store_dir, first, codec, redaction)?;
    let mut next = prior.clone();
    next.apply_on_disk_frame_with_store(raw, verifier, Some(&packs))?;
    Ok((next, purge_keys))
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn journal_scan_rejects_gaps_aliases_and_nonfiles() {
        let spool = crate::spool::SpoolDirGuard::create().unwrap();
        let dir = spool.0.join("journal");
        std::fs::create_dir(&dir).unwrap();
        assert!(journal_len(&spool.0).is_err());
        File::create(dir.join("1.cbor")).unwrap();
        assert!(journal_len(&spool.0).is_err());
        File::create(dir.join("0.cbor")).unwrap();
        assert_eq!(journal_len(&spool.0).unwrap(), 2);
        File::create(dir.join("01.cbor")).unwrap();
        File::create(dir.join("3.cbor")).unwrap();
        assert!(journal_len(&spool.0).is_err());
        std::fs::remove_file(dir.join("01.cbor")).unwrap();
        std::fs::create_dir(dir.join("2.cbor")).unwrap();
        assert!(journal_len(&spool.0).is_err());
    }

    #[test]
    fn purge_checks_every_retirement_in_a_redaction_frame() {
        let retired = BTreeMap::from([
            ("earlier.wdpack".to_owned(), 3),
            ("target.wdpack".to_owned(), 7),
            ("companion.wtpack".to_owned(), 7),
            ("draining.wdpack".to_owned(), 8),
        ]);
        let frames = BTreeSet::from([7]);
        let earlier = "earlier.wdpack".to_owned();
        assert_eq!(
            purge_inventory(&retired, &frames, std::iter::once(&earlier)),
            BTreeSet::from([
                "target.wdpack".to_owned(),
                "companion.wtpack".to_owned(),
                earlier
            ])
        );
    }
}
