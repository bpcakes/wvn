//! In-memory historical pack index and lazy on-demand verified member reader implementing
//! `wvn_kernel::MemberStore` (`PS-CORE-05`, `PS-WIRE-PACK-01..02`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::File;
use std::path::PathBuf;

use wvn_cas::{
    CatalogedPackMeta, MemberKind, PackFooter, PackKind, RetiredPackRef, WidxEntry, ZstdCodec,
    pack::read_verified_member_with_dependency, parse_raw_widx_directory,
    read_verified_member_seek_for_repo, verify_pack_seek_streaming,
};
use wvn_core::crypto::{Digest, HashAlg};
use wvn_core::error::{CoreError, Result};
use wvn_kernel::{MemberStore, PackCut, PackMemberSet, is_redactable_kind};

#[derive(Debug)]
struct IndexedPack {
    repo_id: String,
    path: PathBuf,
    #[cfg(unix)]
    identity: FileIdentity,
    footer: PackFooter,
    required_dicts: BTreeSet<Vec<u8>>,
    entries: BTreeMap<(Vec<u8>, MemberKind), WidxEntry>,
}

// Reuse is local to one writer on a managed immutable filesystem. Detect
// replacement, truncation and in-place changes before reusing verified data.
#[cfg(unix)]
#[derive(Debug, PartialEq, Eq)]
struct FileIdentity {
    dev: u64,
    ino: u64,
    len: u64,
    ctime: (i64, i64),
    mtime: (i64, i64),
}

#[cfg(unix)]
impl From<std::fs::Metadata> for FileIdentity {
    fn from(meta: std::fs::Metadata) -> Self {
        use std::os::unix::fs::MetadataExt;
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            len: meta.len(),
            ctime: (meta.ctime(), meta.ctime_nsec()),
            mtime: (meta.mtime(), meta.mtime_nsec()),
        }
    }
}

#[derive(Debug)]
struct RetiredStamp {
    retire_ordinal: u64,
    repo_id: String,
    pack_kind: PackKind,
    hash_alg: HashAlg,
    widx_digest: Digest,
    index_offset: u64,
    index_len: u64,
    members: BTreeSet<(Vec<u8>, MemberKind)>,
}

/// Historical pack store that verifies every active pack's full member closure and `RetiredWidx`
/// (`kind = 16`) payloads up front while reading member bytes lazily on demand from disk.
pub struct HistoricalPackStore<'a> {
    codec: Option<&'a dyn ZstdCodec>,
    packs: BTreeMap<String, IndexedPack>,
    /// An extra passed the structure and redaction audit only. Never use
    /// this cache to admit a registration. Rewrites rebuild it from scratch.
    #[cfg(unix)]
    audited_extras: BTreeMap<String, FileIdentity>,
    /// Inverted index `(repo_id, member_id, kind) -> Vec<physical_key>` across both active
    /// packs and retired stamps so cut-scoped lookups avoid scanning all active packs.
    member_index: BTreeMap<(String, Vec<u8>, MemberKind), Vec<String>>,
    /// `(repo_id, member_id, kind) -> physical_key` of a surviving pack holding that member.
    surviving_locator: BTreeMap<(String, Vec<u8>, MemberKind), String>,
    /// Per-repo `RawDict0` (`kind = 5`, `<= 64 KiB`) map for `flags = 0x03` decompression.
    dicts_by_repo: BTreeMap<String, BTreeMap<Vec<u8>, Vec<u8>>>,
    /// `physical_key -> RetiredStamp` decoded from surviving `RetiredWidx` (`kind = 16`) payloads.
    retired_stamps: BTreeMap<String, RetiredStamp>,
    /// `(repo_id, member_id) -> ordinal` of first `RedactContent` erasing that digest.
    redacted_at: BTreeMap<(String, Vec<u8>), u64>,
    /// Live redacted digests per repo at the end of the journal.
    live_redacted: BTreeMap<String, BTreeSet<Vec<u8>>>,
}

impl fmt::Debug for HistoricalPackStore<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HistoricalPackStore")
            .field("packs", &self.packs.len())
            .field("retired_stamps", &self.retired_stamps.len())
            .field("redacted_at", &self.redacted_at.len())
            .finish()
    }
}

impl<'a> HistoricalPackStore<'a> {
    /// Verify every active pack (footer, BLAKE3-256, `.widx`, `RawDict0`, and EVERY member frame +
    /// content ID), verify and decode every `RetiredWidx` (`kind = 16`) payload backing `retired_refs`,
    /// and construct a lazy [`HistoricalPackStore`].
    #[allow(clippy::too_many_arguments)]
    pub fn build_and_verify(
        active_metas: &[CatalogedPackMeta],
        pack_paths: &BTreeMap<String, PathBuf>,
        retired_refs: &[RetiredPackRef],
        retired_at_ordinal: &BTreeMap<String, u64>,
        redacted_at: BTreeMap<(String, Vec<u8>), u64>,
        live_redacted: BTreeMap<String, BTreeSet<Vec<u8>>>,
        codec: Option<&'a dyn ZstdCodec>,
    ) -> Result<Self> {
        Self::build(
            active_metas,
            pack_paths,
            retired_refs,
            retired_at_ordinal,
            redacted_at,
            live_redacted,
            codec,
            BTreeMap::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        active_metas: &[CatalogedPackMeta],
        pack_paths: &BTreeMap<String, PathBuf>,
        retired_refs: &[RetiredPackRef],
        retired_at_ordinal: &BTreeMap<String, u64>,
        redacted_at: BTreeMap<(String, Vec<u8>), u64>,
        live_redacted: BTreeMap<String, BTreeSet<Vec<u8>>>,
        codec: Option<&'a dyn ZstdCodec>,
        mut dicts_by_repo: BTreeMap<String, BTreeMap<Vec<u8>, Vec<u8>>>,
    ) -> Result<Self> {
        let mut packs: BTreeMap<String, IndexedPack> = BTreeMap::new();
        let mut member_index: BTreeMap<(String, Vec<u8>, MemberKind), Vec<String>> =
            BTreeMap::new();
        let mut surviving_locator: BTreeMap<(String, Vec<u8>, MemberKind), String> =
            BTreeMap::new();

        // Pass A: stream-verify footer + BLAKE3-256 + `.widx` for every active pack, reject any
        // live-redacted member still physically present, and harvest inline `RawDict0` (`kind = 5`).
        for meta in active_metas {
            let path = pack_paths.get(&meta.physical_key).ok_or_else(|| {
                CoreError::InvalidPack(format!(
                    "missing active pack on disk: {:?}",
                    meta.physical_key
                ))
            })?;
            let mut file = File::open(path)
                .map_err(|e| CoreError::InvalidPack(format!("open pack {path:?} failed: {e}")))?;
            #[cfg(unix)]
            let identity = file
                .metadata()
                .map_err(|e| CoreError::InvalidPack(e.to_string()))?
                .into();
            let (footer, widx_dig, entries) = verify_pack_seek_streaming(&mut file)?;
            if footer.pack_kind != meta.pack_kind
                || footer.hash_alg != meta.hash_alg
                || footer.entry_count != meta.entry_count
                || footer.index_offset != meta.index_offset
                || footer.index_len != meta.index_len
                || footer.pack_blake3_32.as_slice() != meta.pack_digest.bytes()
                || widx_dig != meta.widx_digest
            {
                return Err(CoreError::InvalidPack(format!(
                    "pack {:?} disagrees with CatalogedPackMeta",
                    meta.physical_key
                )));
            }
            let repo = meta.repo_id.as_str();
            let redacted = live_redacted.get(repo);
            let mut entry_map = BTreeMap::new();
            for e in entries {
                if redacted.is_some_and(|rs| rs.contains(&e.member_id)) {
                    return Err(CoreError::protocol(
                        "ERR_UNPURGED_REDACTED_PACK",
                        format!(
                            "active pack {:?} still contains redacted digest",
                            meta.physical_key
                        ),
                    ));
                }
                if e.kind == MemberKind::RawDict0 {
                    let dict_bytes = read_verified_member_seek_for_repo(
                        &mut file,
                        &footer,
                        &e,
                        codec,
                        &BTreeMap::new(),
                        Some(repo),
                    )?;
                    dicts_by_repo
                        .entry(repo.to_owned())
                        .or_default()
                        .insert(e.member_id.clone(), dict_bytes);
                }
                member_index
                    .entry((repo.to_owned(), e.member_id.clone(), e.kind))
                    .or_default()
                    .push(meta.physical_key.clone());
                surviving_locator
                    .entry((repo.to_owned(), e.member_id.clone(), e.kind))
                    .or_insert_with(|| meta.physical_key.clone());
                entry_map.insert((e.member_id.clone(), e.kind), e);
            }
            packs.insert(
                meta.physical_key.clone(),
                IndexedPack {
                    repo_id: repo.to_owned(),
                    path: path.clone(),
                    #[cfg(unix)]
                    identity,
                    footer,
                    required_dicts: BTreeSet::new(),
                    entries: entry_map,
                },
            );
        }

        // Pass B: verify EVERY non-RawDict0 member frame (compression envelope, decompression, and
        // exact content ID) and collect verified `RetiredWidx` (`kind = 16`) payloads!
        let mut retired_widx_payloads: BTreeMap<(String, Vec<u8>), Vec<u8>> = BTreeMap::new();
        for (pkey, ipack) in &mut packs {
            let empty_dicts = BTreeMap::new();
            let dicts = dicts_by_repo.get(&ipack.repo_id).unwrap_or(&empty_dicts);
            let mut file = File::open(&ipack.path)
                .map_err(|e| CoreError::InvalidPack(format!("reopen pack {pkey:?} failed: {e}")))?;
            for entry in ipack.entries.values() {
                if entry.kind == MemberKind::RawDict0 {
                    continue;
                }
                let (body, dictionary) = read_verified_member_with_dependency(
                    &mut file,
                    &ipack.footer,
                    entry,
                    codec,
                    dicts,
                    Some(&ipack.repo_id),
                )?;
                if let Some(id) = dictionary {
                    ipack.required_dicts.insert(id);
                }
                if ipack.footer.pack_kind == PackKind::TreePack
                    && entry.kind == MemberKind::RetiredWidx
                {
                    retired_widx_payloads
                        .insert((ipack.repo_id.clone(), entry.member_id.clone()), body);
                }
            }
        }

        // Pass C: validate every `RetiredPackRef` against its verified `RetiredWidx` (`kind = 16`)
        // payload and build historical `retired_stamps` for cut-accurate lookup!
        let mut retired_stamps: BTreeMap<String, RetiredStamp> = BTreeMap::new();
        for rr in retired_refs {
            let repo = rr.repo_id.as_str().to_owned();
            let wbytes = retired_widx_payloads
                .get(&(repo.clone(), rr.widx_digest.bytes().to_vec()))
                .ok_or_else(|| {
                    CoreError::InvalidPack(format!(
                        "missing verified RetiredWidx (kind=16) payload for retired pack {:?}",
                        rr.physical_key
                    ))
                })?;
            let entries = parse_raw_widx_directory(wbytes, rr.pack_kind, rr.hash_alg, None)?;
            let index_offset = entries
                .last()
                .map_or(0, |e| e.offset + u64::from(e.compressed_len));
            let index_len = wbytes.len() as u64;
            let members: BTreeSet<(Vec<u8>, MemberKind)> =
                entries.into_iter().map(|e| (e.member_id, e.kind)).collect();
            for (mid, kind) in &members {
                member_index
                    .entry((repo.clone(), mid.clone(), *kind))
                    .or_default()
                    .push(rr.physical_key.clone());
            }
            let r_ord = *retired_at_ordinal.get(&rr.physical_key).ok_or_else(|| {
                CoreError::InvalidPack(format!(
                    "missing retire_ordinal for retired pack {:?}",
                    rr.physical_key
                ))
            })?;
            retired_stamps.insert(
                rr.physical_key.clone(),
                RetiredStamp {
                    retire_ordinal: r_ord,
                    repo_id: repo,
                    pack_kind: rr.pack_kind,
                    hash_alg: rr.hash_alg,
                    widx_digest: rr.widx_digest.clone(),
                    index_offset,
                    index_len,
                    members,
                },
            );
        }

        Ok(Self {
            codec,
            packs,
            #[cfg(unix)]
            audited_extras: BTreeMap::new(),
            member_index,
            surviving_locator,
            dicts_by_repo,
            retired_stamps,
            redacted_at,
            live_redacted,
        })
    }

    pub(crate) fn is_active(&self, key: &str) -> bool {
        self.packs.contains_key(key)
    }

    pub(crate) fn unchanged(&self, paths: &BTreeMap<String, PathBuf>) -> bool {
        #[cfg(unix)]
        return self.packs.iter().all(|(key, pack)| {
            paths.get(key) == Some(&pack.path)
                && pack
                    .path
                    .symlink_metadata()
                    .is_ok_and(|m| m.is_file() && FileIdentity::from(m) == pack.identity)
        });
        #[cfg(not(unix))]
        {
            let _ = paths;
            false
        }
    }

    /// Extend a verified prefix only for pure additions. A retirement can
    /// remove a dictionary, witness or surviving copy and always rebuilds.
    pub(crate) fn extend_verified(
        &mut self,
        added: &[CatalogedPackMeta],
        paths: &BTreeMap<String, PathBuf>,
    ) -> Result<()> {
        if added.is_empty() {
            return Ok(());
        }
        let mut dictionaries = BTreeMap::new();
        let mut keys = BTreeSet::new();
        for meta in added {
            if self.is_active(&meta.physical_key)
                || self.retired_stamps.contains_key(&meta.physical_key)
                || !keys.insert(&meta.physical_key)
            {
                return Err(CoreError::InvalidPack("reused physical pack key".into()));
            }
            let repo = meta.repo_id.as_str();
            if let Some(dicts) = self.dicts_by_repo.get(repo) {
                dictionaries
                    .entry(repo.to_owned())
                    .or_insert_with(|| dicts.clone());
            }
        }
        let extra = Self::build(
            added,
            paths,
            &[],
            &BTreeMap::new(),
            BTreeMap::new(),
            self.live_redacted.clone(),
            self.codec,
            dictionaries,
        )?;
        self.dicts_by_repo.extend(extra.dicts_by_repo);
        self.packs.extend(extra.packs);
        for (key, paths) in extra.member_index {
            self.member_index.entry(key).or_default().extend(paths);
        }
        self.surviving_locator.extend(extra.surviving_locator);
        Ok(())
    }

    /// Number of active packs verified and indexed.
    #[must_use]
    pub fn verified_pack_count(&self) -> usize {
        self.packs.len()
    }

    /// A signed redaction also reaches copies retired by an earlier rewrite.
    /// Only upload-authenticated archived indexes may nominate these objects.
    pub(crate) fn erased_retirements(&self) -> impl Iterator<Item = &String> {
        self.retired_stamps.iter().filter_map(|(key, stamp)| {
            let erased = self.live_redacted.get(&stamp.repo_id)?;
            stamp
                .members
                .iter()
                .any(|(id, _)| erased.contains(id))
                .then_some(key)
        })
    }

    pub(crate) fn audit_extra(&mut self, key: &str, path: &std::path::Path) -> Result<()> {
        let file = File::open(path)
            .map_err(|e| CoreError::InvalidPack(format!("open extra pack {path:?} failed: {e}")))?;
        #[cfg(unix)]
        let identity = FileIdentity::from(
            file.metadata()
                .map_err(|e| CoreError::InvalidPack(e.to_string()))?,
        );
        #[cfg(unix)]
        if self.audited_extras.get(key) == Some(&identity) {
            return Ok(());
        }
        let (_, _, entries) = verify_pack_seek_streaming(file)?;
        let repo = key.split('/').nth(1).unwrap_or_default();
        if let Some(redacted) = self.live_redacted.get(repo) {
            if entries.iter().any(|e| redacted.contains(&e.member_id)) {
                return Err(CoreError::protocol(
                    "ERR_UNPURGED_REDACTED_PACK",
                    format!("unreferenced/retired pack {key:?} on disk contains redacted digest"),
                ));
            }
        }
        #[cfg(unix)]
        self.audited_extras.insert(key.into(), identity);
        Ok(())
    }

    pub(crate) fn prune_extras(&mut self, paths: &BTreeMap<String, PathBuf>) {
        #[cfg(unix)]
        self.audited_extras
            .retain(|key, _| paths.contains_key(key) && !self.packs.contains_key(key));
        #[cfg(not(unix))]
        let _ = paths;
    }

    /// Number of `RetiredWidx` (`kind = 16`) retired pack stamps verified.
    #[must_use]
    pub fn verified_retired_count(&self) -> usize {
        self.retired_stamps.len()
    }

    fn read_from_pack(&self, pkey: &str, member_id: &[u8], kind: MemberKind) -> Result<Vec<u8>> {
        let ipack = self
            .packs
            .get(pkey)
            .ok_or_else(|| CoreError::InvalidPack(format!("indexed pack {pkey:?} disappeared")))?;
        let entry = ipack
            .entries
            .get(&(member_id.to_vec(), kind))
            .ok_or_else(|| CoreError::InvalidPack(format!("member missing from pack {pkey:?}")))?;
        let empty_dicts = BTreeMap::new();
        let dicts = self
            .dicts_by_repo
            .get(&ipack.repo_id)
            .unwrap_or(&empty_dicts);
        let mut file = File::open(&ipack.path).map_err(|e| {
            CoreError::InvalidPack(format!("open pack {:?} failed: {e}", ipack.path))
        })?;
        read_verified_member_seek_for_repo(
            &mut file,
            &ipack.footer,
            entry,
            self.codec,
            dicts,
            Some(&ipack.repo_id),
        )
    }

    /// Helper exposing the hash algorithm of a verified pack, if indexed.
    #[must_use]
    pub fn pack_hash_alg(&self, pkey: &str) -> Option<HashAlg> {
        self.packs.get(pkey).map(|p| p.footer.hash_alg)
    }

    /// Helper exposing a pack's `PackKind` and `widx_digest` check if needed.
    #[must_use]
    pub fn pack_kind(&self, pkey: &str) -> Option<PackKind> {
        self.packs.get(pkey).map(|p| p.footer.pack_kind)
    }

    #[must_use]
    pub fn is_live_redacted(&self, repo_id: &str, digest: &Digest) -> bool {
        self.live_redacted
            .get(repo_id)
            .is_some_and(|s| s.contains(digest.bytes()))
    }

    // PS-CORE-05 requires both a visible original pack and a surviving index
    // or an archive stamped strictly later than this read. A sibling rewrite
    // cannot supply that proof at its own ordinal, even in the pre-frame cut.
    fn has_cut_witness(
        &self,
        key: &(String, Vec<u8>, MemberKind),
        ordinal: u64,
        visible: &PackCut<'_>,
    ) -> bool {
        self.member_index.get(key).is_some_and(|packs| {
            packs.iter().any(|pk| {
                visible.contains(pk)
                    && (self.packs.get(pk).is_some_and(|p| p.repo_id == key.0)
                        || self
                            .retired_stamps
                            .get(pk)
                            .is_some_and(|s| s.repo_id == key.0 && s.retire_ordinal > ordinal))
            })
        })
    }
}

impl MemberStore for HistoricalPackStore<'_> {
    fn resolve_member(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
        allow_future_redaction: bool,
        allow_already_redacted: bool,
    ) -> Result<Option<Vec<u8>>> {
        let idx_key = (repo_id.to_owned(), member_id.to_vec(), kind);
        if !self.has_cut_witness(&idx_key, ordinal, visible_packs) {
            return Err(CoreError::InvalidPack(format!(
                "missing .widx closure in isolated cut for kind={kind:?} at ordinal {ordinal}"
            )));
        }

        // Once provenance is proven, any verified surviving copy supplies the bytes.
        if let Some(surv_pk) = self.surviving_locator.get(&idx_key) {
            return Ok(Some(self.read_from_pack(surv_pk, member_id, kind)?));
        }

        // Otherwise it may be absent ONLY if it is a redactable DataPack kind erased by
        //    `RedactContent` strictly after `ordinal` (or `allow_already_redacted`).
        if let Some(&r_ord) = self
            .redacted_at
            .get(&(repo_id.to_owned(), member_id.to_vec()))
        {
            if r_ord > ordinal || allow_already_redacted {
                if !is_redactable_kind(kind) {
                    return Err(CoreError::InvalidPack(format!(
                        "RedactContent forbidden on non-DataPack kind {kind:?}"
                    )));
                }
                if allow_future_redaction {
                    return Ok(None);
                }
            }
        }

        Err(CoreError::InvalidPack(format!(
            "non-redacted member kind={kind:?} lost across pack retirement at ordinal {ordinal}"
        )))
    }

    fn member_in_cut(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
    ) -> bool {
        let idx_key = (repo_id.to_owned(), member_id.to_vec(), kind);
        self.has_cut_witness(&idx_key, ordinal, visible_packs)
    }

    fn redacted_at_ordinal(&self, repo_id: &str, member_id: &[u8]) -> Option<u64> {
        self.redacted_at
            .get(&(repo_id.to_owned(), member_id.to_vec()))
            .copied()
    }

    fn pack_member_set(&self, repo_id: &str, physical_key: &str) -> Result<Option<PackMemberSet>> {
        if let Some(ipack) = self.packs.get(physical_key) {
            if ipack.repo_id == repo_id {
                return Ok(Some(ipack.entries.keys().cloned().collect()));
            }
        }
        if let Some(stamp) = self.retired_stamps.get(physical_key) {
            if stamp.repo_id == repo_id {
                return Ok(Some(stamp.members.clone()));
            }
        }
        Ok(None)
    }

    fn verify_registered_pack(
        &self,
        repo_id: &str,
        meta: &CatalogedPackMeta,
        ordinal: u64,
        visible: &PackCut<'_>,
    ) -> Result<PackMemberSet> {
        if let Some(ipack) = self.packs.get(&meta.physical_key) {
            if ipack.repo_id != repo_id
                || ipack.footer.pack_kind != meta.pack_kind
                || ipack.footer.hash_alg != meta.hash_alg
                || ipack.footer.entry_count != meta.entry_count
                || ipack.footer.index_offset != meta.index_offset
                || ipack.footer.index_len != meta.index_len
                || ipack.footer.pack_blake3_32.as_slice() != meta.pack_digest.bytes()
                || ipack.entries.len() != meta.entry_count as usize
            {
                return Err(CoreError::InvalidPack(format!(
                    "registered active pack {:?} disagrees with CatalogedPackMeta",
                    meta.physical_key
                )));
            }
            // Decompression may use any surviving copy of the dictionary. Its
            // membership must also be witnessed at registration, even for
            // compressed members never requested by a later tree walk.
            for id in &ipack.required_dicts {
                if !self.member_in_cut(repo_id, id, MemberKind::RawDict0, ordinal, visible) {
                    return Err(CoreError::InvalidPack(format!(
                        "missing RawDict0 in isolated cut for {:?} at ordinal {ordinal}",
                        meta.physical_key
                    )));
                }
            }
            return Ok(ipack.entries.keys().cloned().collect());
        }
        if let Some(stamp) = self.retired_stamps.get(&meta.physical_key) {
            if stamp.retire_ordinal > ordinal {
                let expected_size = stamp
                    .index_offset
                    .checked_add(stamp.index_len)
                    .and_then(|v| v.checked_add(64))
                    .ok_or_else(|| CoreError::InvalidPack("retired pack size overflow".into()))?;
                if stamp.repo_id != repo_id
                    || stamp.pack_kind != meta.pack_kind
                    || stamp.hash_alg != meta.hash_alg
                    || stamp.widx_digest != meta.widx_digest
                    || stamp.members.len() != meta.entry_count as usize
                    || meta.pack_size_bytes != expected_size
                    || meta.index_offset != stamp.index_offset
                    || meta.index_len != stamp.index_len
                {
                    return Err(CoreError::InvalidPack(format!(
                        "RetiredWidx dimensions disagree with original CatalogedPackMeta for {:?}",
                        meta.physical_key
                    )));
                }
                return Ok(stamp.members.clone());
            }
        }
        Err(CoreError::InvalidPack(format!(
            "missing physical pack {:?} at ordinal {ordinal}",
            meta.physical_key
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn historical_purge_is_bound_to_both_repository_and_erased_member() -> Result<()> {
        let mut store = HistoricalPackStore::build_and_verify(
            &[],
            &BTreeMap::new(),
            &[],
            &BTreeMap::new(),
            BTreeMap::from([(("a".to_owned(), vec![1; 32]), 12)]),
            BTreeMap::from([("a".to_owned(), BTreeSet::from([vec![1; 32]]))]),
            None,
        )?;
        let stamp = |repo: &str, byte| RetiredStamp {
            retire_ordinal: 3,
            repo_id: repo.into(),
            pack_kind: PackKind::DataPack,
            hash_alg: HashAlg::Blake3_256,
            widx_digest: Digest::new(HashAlg::Blake3_256, vec![0; 32]).unwrap(),
            index_offset: 0,
            index_len: 0,
            members: BTreeSet::from([(vec![byte; 32], MemberKind::WholeBlob)]),
        };
        store.retired_stamps = BTreeMap::from([
            ("earlier".to_owned(), stamp("a", 1)),
            ("same_digest_in_sibling".to_owned(), stamp("b", 1)),
            ("unrelated".to_owned(), stamp("a", 2)),
        ]);
        assert_eq!(
            store
                .erased_retirements()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["earlier"]
        );
        Ok(())
    }
}
