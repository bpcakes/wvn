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
fn check_purge(
    physical_key: &str,
    retired_at: &BTreeMap<String, u64>,
    redaction_frames: &BTreeSet<u64>,
) -> Result<()> {
    if retired_at
        .get(physical_key)
        .is_some_and(|ord| redaction_frames.contains(ord))
    {
        return Err(CoreError::protocol(
            "ERR_UNPURGED_REDACTED_PACK",
            format!("pack {physical_key:?} retired by RedactContent is still on disk"),
        ));
    }
    Ok(())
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
    let jdir = store_dir.join("journal");
    let mut ordinals: Vec<u64> = Vec::new();
    let rd = std::fs::read_dir(&jdir).map_err(|e| {
        CoreError::InvalidFrame(format!("cannot read journal directory {jdir:?}: {e}"))
    })?;
    for entry in rd {
        let entry =
            entry.map_err(|e| CoreError::InvalidFrame(format!("journal dir entry error: {e}")))?;
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("cbor") {
            let stem = path
                .file_stem()
                .and_then(|s| s.to_str())
                .ok_or_else(|| CoreError::InvalidFrame("non-UTF8 journal filename".into()))?;
            let ord: u64 = stem.parse().map_err(|_| {
                CoreError::InvalidFrame(format!("non-numeric journal filename {stem:?}"))
            })?;
            ordinals.push(ord);
        }
    }
    ordinals.sort_unstable();
    if ordinals.is_empty()
        || ordinals
            .iter()
            .enumerate()
            .any(|(idx, &ord)| ord != idx as u64)
    {
        return Err(CoreError::InvalidFrame(
            "non-contiguous or empty journal/<ordinal>.cbor directory".into(),
        ));
    }

    // Pass 1: cryptographic journal fold & inventory collection.
    let mut pass1 = JournalReplayState::new(Some(genesis_anchor.clone()));
    for &ord in &ordinals {
        let frame_path = jdir.join(format!("{ord}.cbor"));
        let raw = std::fs::read(&frame_path)
            .map_err(|e| CoreError::InvalidFrame(format!("failed reading {frame_path:?}: {e}")))?;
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

    // Discover all pack files under `store_dir/packs/`, normalizing LocalPackStore `a-p` nibbles.
    let mut disk_packs: BTreeMap<String, PathBuf> = BTreeMap::new();
    let pdir = store_dir.join("packs");
    if pdir.exists() {
        let mut stack = vec![pdir];
        while let Some(dir) = stack.pop() {
            let entries = std::fs::read_dir(&dir).map_err(|e| {
                CoreError::InvalidPack(format!("cannot read packs dir {dir:?}: {e}"))
            })?;
            for ent in entries {
                let ent =
                    ent.map_err(|e| CoreError::InvalidPack(format!("pack dir entry error: {e}")))?;
                let path = ent.path();
                if path.is_dir() {
                    stack.push(path);
                } else if path.is_file() {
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

    for key in disk_packs.keys() {
        check_purge(key, &pass1.retired_at_ordinal, &redaction_frames)?;
    }

    // Audit any unreferenced/draining packs on disk: valid structure and ZERO redacted digests.
    let mut verified_unreferenced_packs = 0usize;
    for (pkey, path) in &disk_packs {
        if active_keys.contains(pkey.as_str()) {
            continue;
        }
        let file = File::open(path)
            .map_err(|e| CoreError::InvalidPack(format!("open extra pack {path:?} failed: {e}")))?;
        let (_footer, _widx_dig, entries) = verify_pack_seek_streaming(file)?;
        let parts: Vec<&str> = pkey.split('/').collect();
        let repo_name = if parts.len() >= 4 { parts[1] } else { "" };
        if let Some(redacted) = pass1.live_redacted_by_repo.get(repo_name) {
            if entries.iter().any(|e| redacted.contains(&e.member_id)) {
                return Err(CoreError::protocol(
                    "ERR_UNPURGED_REDACTED_PACK",
                    format!("unreferenced/retired pack {pkey:?} on disk contains redacted digest"),
                ));
            }
        }
        verified_unreferenced_packs += 1;
    }

    drop((active_keys, redaction_frames));
    // Build and fully verify EVERY active pack + member content ID + RetiredWidx payload.
    let pack_store = HistoricalPackStore::build_and_verify(
        &active_metas,
        &disk_packs,
        &pass1.retired_refs,
        &pass1.retired_at_ordinal,
        redacted_at,
        std::mem::take(&mut pass1.live_redacted_by_repo),
        codec,
    )?;

    drop((pass1, disk_packs, active_metas));

    // Pass 2: complete historical content-aware semantic replay against verified HistoricalPackStore.
    let mut pass2 = JournalReplayState::new(Some(genesis_anchor.clone()));
    for &ord in &ordinals {
        let frame_path = jdir.join(format!("{ord}.cbor"));
        let raw = std::fs::read(&frame_path)
            .map_err(|e| CoreError::InvalidFrame(format!("failed reading {frame_path:?}: {e}")))?;
        pass2.apply_on_disk_frame_with_store(&raw, verifier, Some(&pack_store))?;
    }

    if pass2.tip_frame_digest() != Some(&tip) {
        return Err(CoreError::InvalidFrame(
            "store journal changed between verification passes".into(),
        ));
    }
    Ok(StoreVerificationReport {
        journal_len: pass2.journal_len(),
        tip_frame_digest: tip,
        verified_active_packs: pack_store.verified_pack_count(),
        verified_unreferenced_packs,
        verified_retired_widx: pack_store.verified_retired_count(),
        state: pass2,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn purge_checks_every_retirement_in_a_redaction_frame() {
        let retired = BTreeMap::from([
            ("target.wdpack".to_owned(), 7),
            ("companion.wtpack".to_owned(), 7),
            ("draining.wdpack".to_owned(), 8),
        ]);
        let frames = BTreeSet::from([7]);
        for key in ["target.wdpack", "companion.wtpack"] {
            let error = check_purge(key, &retired, &frames).unwrap_err();
            assert!(error.to_string().contains("ERR_UNPURGED_REDACTED_PACK"));
        }
        check_purge("draining.wdpack", &retired, &frames).unwrap();
        check_purge("staging.wtpack", &retired, &frames).unwrap();
    }
}
