//! Sans-IO historical pack member store boundary (`MemberStore`) and Ring 0 content-closure
//! verification engine (`PS-CORE-05`, `PS-WIRE-TREE-01..02`, `PS-WIRE-PACK-03`, `PS-WIRE-CHK-01..04`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{CatalogedPackMeta, FastCdcSplitter, MemberKind};
use wvn_core::bounds::{BoundedSqlInt, FASTCDC_MAX};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, DigestHasher, HashAlg, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{validate_scoped_id, validate_segment_id, validate_slash_id};
use wvn_core::unicode17::{is_nfc_u17, simple_casefold_u17, validate_repo_path};

use crate::auth::path_rule_prefix;

/// Maximum `FileChangeSet` total encoded `(RepoPath, FileChange)` CBOR bytes (`256 MiB`).
pub const MAX_FILE_CHANGE_TOTAL_CBOR_BYTES: usize = 268_435_456;
/// Maximum `ScopeManifestPage` / `FileChangePage` CBOR bytes (`24 MiB`).
pub const MAX_SCOPE_PAGE_CBOR_BYTES: usize = 25_165_824;
/// Maximum unchunked `WholeBlob` size (`256 KiB`).
pub const WHOLE_BLOB_MAX_BYTES: u64 = 262_144;
/// Maximum chunks in a `ChunkManifest`.
pub const MAX_MANIFEST_CHUNKS: usize = 16_384;
/// Maximum expanded files, directories, and inline bytes in a `Tree` DAG (`PS-WIRE-TREE-01`).
pub const MAX_TREE_EXPANDED_PATHS: u64 = 1_048_576;
pub const MAX_TREE_EXPANDED_DIRS: u64 = 1_048_576;
pub const MAX_TREE_EXPANDED_INLINE_BYTES: u64 = 268_435_456;

/// Parsed `.widx` `(member_id_bytes, MemberKind)` membership set for one pack.
pub type PackMemberSet = BTreeSet<(Vec<u8>, MemberKind)>;

/// Zero-clone membership view over the set of pack `physical_key`s visible to one repository at
/// a journal ordinal (`pre_frame_active_packs ∪ entry_added_packs`), avoiding O(N^2) per-frame
/// cloning of `active_packs` keys (`PS-CORE-05`).
#[derive(Debug, Clone, Copy)]
pub struct PackCut<'a> {
    active_map: Option<&'a BTreeMap<String, CatalogedPackMeta>>,
    key_set: Option<&'a BTreeSet<String>>,
    frame_excluded: Option<&'a BTreeSet<String>>,
    frame_retired: Option<&'a BTreeSet<String>>,
    own_added: &'a [String],
}

impl<'a> PackCut<'a> {
    /// Build a zero-clone pre-frame cut from the current `active_packs[repo]` map minus packs
    /// added earlier in the same frame, union packs retired earlier in the same frame and packs
    /// explicitly added by this entry.
    #[must_use]
    pub const fn new(
        active_map: Option<&'a BTreeMap<String, CatalogedPackMeta>>,
        frame_excluded: Option<&'a BTreeSet<String>>,
        frame_retired: Option<&'a BTreeSet<String>>,
        own_added: &'a [String],
    ) -> Self {
        Self {
            active_map,
            key_set: None,
            frame_excluded,
            frame_retired,
            own_added,
        }
    }

    /// Build a zero-clone cut matching the exact current `active_packs[repo]` map.
    #[must_use]
    pub const fn from_active_map(
        active_map: Option<&'a BTreeMap<String, CatalogedPackMeta>>,
    ) -> Self {
        Self {
            active_map,
            key_set: None,
            frame_excluded: None,
            frame_retired: None,
            own_added: &[],
        }
    }

    /// Build a cut from an explicit `BTreeSet<String>` of pack keys (convenient for unit tests).
    #[must_use]
    pub const fn from_key_set(key_set: &'a BTreeSet<String>) -> Self {
        Self {
            active_map: None,
            key_set: Some(key_set),
            frame_excluded: None,
            frame_retired: None,
            own_added: &[],
        }
    }

    /// Extend this cut with an additional slice of pack keys without cloning the base map.
    #[must_use]
    pub const fn with_extra(self, own_added: &'a [String]) -> Self {
        Self { own_added, ..self }
    }

    /// Whether `physical_key` belongs to this visibility cut.
    #[must_use]
    pub fn contains(&self, physical_key: &str) -> bool {
        if self.own_added.iter().any(|k| k == physical_key) {
            return true;
        }
        if self
            .frame_retired
            .is_some_and(|retired| retired.contains(physical_key))
        {
            return true;
        }
        if self
            .frame_excluded
            .is_some_and(|excl| excl.contains(physical_key))
        {
            return false;
        }
        if let Some(m) = self.active_map {
            return m.contains_key(physical_key);
        }
        if let Some(s) = self.key_set {
            return s.contains(physical_key);
        }
        false
    }
}

/// Sans-IO historical pack member resolver injected into `JournalReplayState` for the complete
/// content-aware 2050 verification pass (`PS-CORE-05`).
pub trait MemberStore {
    /// Resolve `(repo_id, member_id, kind)` strictly at journal ordinal `ordinal` against
    /// `visible_packs` (active packs at `ordinal` union any packs added by the entry).
    #[allow(clippy::too_many_arguments)]
    fn resolve_member(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
        allow_future_redaction: bool,
        allow_already_redacted: bool,
    ) -> Result<Option<Vec<u8>>>;

    /// Check whether `(repo_id, member_id, kind)` exists in `visible_packs` at `ordinal`
    /// without decoding member bytes.
    fn member_in_cut(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
    ) -> bool;

    /// Ordinal at which `(repo_id, member_id)` was redacted in this history, if any.
    fn redacted_at_ordinal(&self, repo_id: &str, member_id: &[u8]) -> Option<u64>;

    /// Parsed `.widx` `(member_id, MemberKind)` set for a surviving or `RetiredWidx`-archived pack.
    fn pack_member_set(&self, repo_id: &str, physical_key: &str) -> Result<Option<PackMemberSet>>;

    /// Verify that a pack registered at `ordinal` exists in the store (either surviving or
    /// `RetiredWidx`-archived with `retire_ordinal > ordinal`), matches its `.widx` dimensions
    /// (`pack_kind`, `hash_alg`, `widx_digest`, `entry_count`, `pack_size_bytes`, `index_offset`,
    /// `index_len`), and return its verified member set for registration-time checks.
    fn verify_registered_pack(
        &self,
        repo_id: &str,
        meta: &CatalogedPackMeta,
        ordinal: u64,
    ) -> Result<PackMemberSet>;
}

/// Whether `kind` is a `DataPack` member kind eligible for `RedactContent` (`{3, 4, 5}`).
#[must_use]
pub const fn is_redactable_kind(kind: MemberKind) -> bool {
    matches!(
        kind,
        MemberKind::WholeBlob | MemberKind::FastCdcChunk | MemberKind::RawDict0
    )
}

/// Flattened file metadata from `TreeEntry::File`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatFileInfo {
    pub blob_id: Digest,
    pub repr_id: Digest,
    pub is_chunked: bool,
    pub executable: bool,
    pub size_bytes: u64,
}

/// Canonical flattened leaf entry inside a verified Merkle `Tree` (`PS-WIRE-TREE-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FlatEntry {
    File(FlatFileInfo),
    Symlink(Vec<u8>),
    Submodule(u8, Vec<u8>),
    Conflict(CborValue),
}

/// Complete recursively verified Merkle `Tree` closure (`PS-WIRE-TREE-01`).
///
/// Retains ONLY structural `FlatEntry` metadata — never full file payloads (`PS-CORE-05`).
/// Callers needing bytes for specific paths (`.wvn/policy.*`, 3-way differing paths, `ProseGuard`)
/// resolve them lazily on demand via [`resolve_flat_file_bytes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedTreeClosure {
    pub flat_files: BTreeMap<String, FlatEntry>,
    pub total_dirs: u64,
    pub has_conflicts: bool,
}

/// Resolve a member from `MemberStore` after enforcing `repo_alg` and pre-ordinal redaction refusal.
#[allow(clippy::too_many_arguments)]
pub fn resolve_member_checked(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    digest: &Digest,
    kind: MemberKind,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
) -> Result<Option<Vec<u8>>> {
    if digest.alg() != repo_alg {
        return Err(CoreError::InvalidPack(format!(
            "member digest HashAlg {:?} != repo default_hash_alg {:?}",
            digest.alg(),
            repo_alg
        )));
    }
    if !allow_already_redacted && live_redacted.is_some_and(|s| s.contains(digest.bytes())) {
        return Err(CoreError::protocol(
            "ERR_REDACTED_CONTENT_REINTRODUCED",
            "record references already-redacted digest",
        ));
    }
    store.resolve_member(
        repo_id,
        digest.bytes(),
        kind,
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_already_redacted,
    )
}

/// Lazily resolve one `FlatEntry::File`'s payload bytes on demand from `MemberStore`.
///
/// - Returns `Ok(None)` when `entry` is absent, not a regular file, chunked while
///   `allow_chunked == false`, already redacted when `allow_already_redacted == true`, or
///   future-redacted when `allow_future_redaction == true`.
#[allow(clippy::too_many_arguments)]
pub fn resolve_flat_file_bytes(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    entry: Option<&FlatEntry>,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
    allow_chunked: bool,
) -> Result<Option<Vec<u8>>> {
    let Some(FlatEntry::File(f)) = entry else {
        return Ok(None);
    };
    if f.is_chunked && !allow_chunked {
        return Ok(None);
    }
    if allow_already_redacted
        && store
            .redacted_at_ordinal(repo_id, f.blob_id.bytes())
            .is_some_and(|r_ord| r_ord <= ordinal)
    {
        return Ok(None);
    }
    if !f.is_chunked {
        return resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            &f.blob_id,
            MemberKind::WholeBlob,
            ordinal,
            visible_packs,
            allow_future_redaction,
            allow_already_redacted,
        );
    }
    let (_, bytes) = verify_blob_closure(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        &f.blob_id,
        &f.repr_id,
        true,
        f.size_bytes,
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_already_redacted,
        true,
    )?;
    Ok(bytes)
}

/// Verify a `WholeBlob` (`<= 256 KiB`) or `ChunkManifest` + `FastCDCChunk` (`>= 262,145 B`) closure
/// in streaming `O(1)` memory when `collect_bytes == false`, enforcing pinned normalized FastCDC
/// boundaries and whole-blob digest equality whenever all chunks are unredacted (`PS-WIRE-PACK-03`).
#[allow(clippy::too_many_arguments)]
pub fn verify_blob_closure(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    blob_id: &Digest,
    repr_id: &Digest,
    is_chunked: bool,
    size_bytes: u64,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
    collect_bytes: bool,
) -> Result<(PackMemberSet, Option<Vec<u8>>)> {
    let _ = BoundedSqlInt::new(size_bytes)?;
    let mut used = PackMemberSet::new();
    if !is_chunked {
        if size_bytes > WHOLE_BLOB_MAX_BYTES || repr_id != blob_id {
            return Err(CoreError::InvalidPack(
                "unchunked blob exceeds 256 KiB or repr_id != blob_id".into(),
            ));
        }
        let raw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            blob_id,
            MemberKind::WholeBlob,
            ordinal,
            visible_packs,
            allow_future_redaction,
            allow_already_redacted,
        )?;
        if let Some(ref b) = raw {
            if b.len() as u64 != size_bytes {
                return Err(CoreError::InvalidPack(
                    "WholeBlob size_bytes mismatch".into(),
                ));
            }
        }
        used.insert((blob_id.bytes().to_vec(), MemberKind::WholeBlob));
        return Ok((used, if collect_bytes { raw } else { None }));
    }

    if size_bytes <= WHOLE_BLOB_MAX_BYTES {
        return Err(CoreError::InvalidPack(
            "chunked blob must be >= 262,145 B".into(),
        ));
    }
    let cm_raw = resolve_member_checked(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        repr_id,
        MemberKind::ChunkManifest,
        ordinal,
        visible_packs,
        false,
        allow_already_redacted,
    )?
    .ok_or_else(|| CoreError::InvalidPack("missing ChunkManifest".into()))?;
    used.insert((repr_id.bytes().to_vec(), MemberKind::ChunkManifest));

    let cm_val = cbor_decode(&cm_raw)?;
    let cm = cm_val.as_array()?;
    if cm.len() != 4 || cm[0].as_u64()? != 1 {
        return Err(CoreError::InvalidPack("malformed ChunkManifest".into()));
    }
    let whole_id = Digest::from_cbor(&cm[1])?;
    let total_sz = cm[2].as_u64()?;
    let chunks_arr = cm[3].as_array()?;
    if &whole_id != blob_id
        || total_sz != size_bytes
        || chunks_arr.is_empty()
        || chunks_arr.len() > MAX_MANIFEST_CHUNKS
    {
        return Err(CoreError::protocol(
            "ERR_BLOB_TOO_MANY_CHUNKS",
            "ChunkManifest header, size, or chunk count mismatch",
        ));
    }

    let mut tot = 0u64;
    let mut hasher: Option<DigestHasher> = Some(DigestHasher::new(repo_alg));
    let mut splitter: Option<FastCdcSplitter> = Some(FastCdcSplitter::new());
    let mut actual_lens: Vec<usize> = Vec::with_capacity(chunks_arr.len());
    let mut joined: Option<Vec<u8>> = if collect_bytes {
        Some(Vec::new())
    } else {
        None
    };
    let mut declared_lens = Vec::with_capacity(chunks_arr.len());
    for pair in chunks_arr {
        let pa = pair.as_array()?;
        if pa.len() != 2 {
            return Err(CoreError::InvalidPack(
                "malformed ChunkManifest chunk pair".into(),
            ));
        }
        let cid = Digest::from_cbor(&pa[0])?;
        let clen = pa[1].as_u64()?;
        if clen < 1 || clen > FASTCDC_MAX as u64 {
            return Err(CoreError::InvalidPack(
                "ChunkManifest chunk_len out of 1..=FASTCDC_MAX".into(),
            ));
        }
        declared_lens.push(clen as usize);
        let craw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            &cid,
            MemberKind::FastCdcChunk,
            ordinal,
            visible_packs,
            allow_future_redaction,
            allow_already_redacted,
        )?;
        match craw {
            Some(bytes) => {
                if bytes.len() as u64 != clen {
                    return Err(CoreError::InvalidPack(
                        "FastCDCChunk length mismatch".into(),
                    ));
                }
                if let Some(ref mut h) = hasher {
                    h.update(&bytes);
                }
                if let Some(ref mut s) = splitter {
                    s.feed(&bytes, &mut actual_lens);
                }
                if let Some(ref mut acc) = joined {
                    acc.extend_from_slice(&bytes);
                }
            }
            None => {
                hasher = None;
                splitter = None;
                joined = None;
            }
        }
        tot = tot
            .checked_add(clen)
            .ok_or_else(|| CoreError::InvalidPack("ChunkManifest total overflow".into()))?;
        used.insert((cid.bytes().to_vec(), MemberKind::FastCdcChunk));
    }
    if tot != size_bytes {
        return Err(CoreError::InvalidPack(
            "ChunkManifest total_size_bytes mismatch".into(),
        ));
    }
    if let (Some(h), Some(s)) = (hasher, splitter) {
        if &h.finalize() != blob_id {
            return Err(CoreError::InvalidPack(
                "ChunkManifest whole_blob_id disagrees with streamed chunk bytes".into(),
            ));
        }
        s.finish(&mut actual_lens);
        if actual_lens != declared_lens {
            return Err(CoreError::protocol(
                "ERR_NON_CANONICAL_FASTCDC_CUTS",
                "ChunkManifest cuts disagree with pinned normalized FastCDC",
            ));
        }
    }
    Ok((used, joined))
}

/// Resolved whole or chunked blob closure: `(used_members, referenced_blob_ids, joined_bytes)`.
pub type ResolvedBlobClosure = (PackMemberSet, BTreeSet<Vec<u8>>, Option<Vec<u8>>);

/// Resolve a `WholeBlob` (`kind = 3`) OR `ChunkManifest` (`kind = 2` + `kind = 4`) payload
/// (used for `session_trace_blob` and `log_blob_id`).
#[allow(clippy::too_many_arguments)]
pub fn resolve_whole_or_chunked_blob(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    dig: &Digest,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    collect_bytes: bool,
) -> Result<ResolvedBlobClosure> {
    if dig.alg() != repo_alg {
        return Err(CoreError::InvalidPack(
            "blob/manifest HashAlg mismatch".into(),
        ));
    }
    let has_k2 = store.member_in_cut(
        repo_id,
        dig.bytes(),
        MemberKind::ChunkManifest,
        ordinal,
        visible_packs,
    );
    let has_k3 = store.member_in_cut(
        repo_id,
        dig.bytes(),
        MemberKind::WholeBlob,
        ordinal,
        visible_packs,
    );
    if has_k2 {
        if has_k3 {
            return Err(CoreError::InvalidPack(
                "ambiguous WholeBlob and ChunkManifest under same digest".into(),
            ));
        }
        let cm_raw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            dig,
            MemberKind::ChunkManifest,
            ordinal,
            visible_packs,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing ChunkManifest".into()))?;
        let cm_val = cbor_decode(&cm_raw)?;
        let cm = cm_val.as_array()?;
        if cm.len() != 4 || cm[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack("invalid ChunkManifest".into()));
        }
        let whole_id = Digest::from_cbor(&cm[1])?;
        let total_sz = BoundedSqlInt::new(cm[2].as_u64()?)?.get();
        let chunks = cm[3].as_array()?;
        if total_sz <= WHOLE_BLOB_MAX_BYTES
            || chunks.is_empty()
            || chunks.len() > MAX_MANIFEST_CHUNKS
        {
            return Err(CoreError::InvalidPack(
                "invalid ChunkManifest size or chunk count for log/trace".into(),
            ));
        }
        let (used, full) = verify_blob_closure(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            &whole_id,
            dig,
            true,
            total_sz,
            ordinal,
            visible_packs,
            allow_future_redaction,
            false,
            collect_bytes,
        )?;
        let mut blob_ids = BTreeSet::new();
        blob_ids.insert(dig.bytes().to_vec());
        blob_ids.insert(whole_id.bytes().to_vec());
        for (mid, kind) in &used {
            if *kind == MemberKind::FastCdcChunk {
                blob_ids.insert(mid.clone());
            }
        }
        return Ok((used, blob_ids, full));
    }
    let raw = resolve_member_checked(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        dig,
        MemberKind::WholeBlob,
        ordinal,
        visible_packs,
        allow_future_redaction,
        false,
    )?;
    let mut used = PackMemberSet::new();
    used.insert((dig.bytes().to_vec(), MemberKind::WholeBlob));
    let mut blob_ids = BTreeSet::new();
    blob_ids.insert(dig.bytes().to_vec());
    Ok((used, blob_ids, if collect_bytes { raw } else { None }))
}

/// Recursively verify every `Tree` (`kind = 1`) and `File`/`Conflict` blob (`kind = 2/3/4`)
/// against `visible_packs` at `ordinal`, enforcing sorting, NFC, Unicode 17 simple casefolding,
/// conflict/submodule rollups, and DAG expansion limits (`PS-WIRE-TREE-01`).
#[allow(clippy::too_many_arguments)]
pub fn verify_tree_closure(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    root_tree_id: &Digest,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
) -> Result<VerifiedTreeClosure> {
    let mut flat_files = BTreeMap::new();

    #[allow(clippy::too_many_arguments)]
    fn walk(
        store: &dyn MemberStore,
        live_redacted: Option<&BTreeSet<Vec<u8>>>,
        repo_id: &str,
        repo_alg: HashAlg,
        tid: &Digest,
        prefix: &str,
        ordinal: u64,
        visible_packs: &PackCut<'_>,
        allow_future_redaction: bool,
        allow_already_redacted: bool,
        flat_files: &mut BTreeMap<String, FlatEntry>,
    ) -> Result<(u64, u64, u64, bool, bool)> {
        let t_raw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            tid,
            MemberKind::Tree,
            ordinal,
            visible_packs,
            false,
            allow_already_redacted,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing Tree member".into()))?;
        let t_val = cbor_decode(&t_raw)?;
        let tobj = t_val.as_array()?;
        if tobj.len() != 4 || tobj[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack("malformed Tree object".into()));
        }
        let has_conf = tobj[1].as_bool()?;
        let has_sub = tobj[2].as_bool()?;
        let entries = tobj[3].as_array()?;
        if entries.len() > 65_536 {
            return Err(CoreError::InvalidPack("Tree.entries exceeds 65,536".into()));
        }
        if !prefix.is_empty() && entries.is_empty() {
            return Err(CoreError::InvalidPack(
                "non-root Tree directory must be non-empty".into(),
            ));
        }

        let mut prev_name: Option<&[u8]> = None;
        let mut seen_cf: BTreeSet<String> = BTreeSet::new();
        let mut exp_files = 0u64;
        let mut exp_dirs = 1u64;
        let mut exp_bytes = (prefix.len() as u64) + 32;
        let mut calc_conf = false;
        let mut calc_sub = false;

        for pair in entries {
            let pa = pair.as_array()?;
            if pa.len() != 2 {
                return Err(CoreError::InvalidPack("malformed Tree entry pair".into()));
            }
            let name = pa[0].as_text()?;
            if !is_nfc_u17(name) {
                return Err(CoreError::InvalidIdentifier(format!(
                    "TreeEntry name not Unicode 17.0.0 NFC: {name:?}"
                )));
            }
            let nb = name.as_bytes();
            if !(1..=255).contains(&nb.len())
                || name.contains('/')
                || name.contains('\0')
                || name == "."
                || name == ".."
            {
                return Err(CoreError::InvalidIdentifier(format!(
                    "illegal TreeEntry name {name:?}"
                )));
            }
            if let Some(prev) = prev_name {
                if nb <= prev {
                    return Err(CoreError::InvalidPack(
                        "Tree entries not strictly sorted by UTF-8 name".into(),
                    ));
                }
            }
            prev_name = Some(nb);
            let cf = simple_casefold_u17(name);
            if !seen_cf.insert(cf) {
                return Err(CoreError::InvalidPack(
                    "Unicode 17 simple_casefold collision in Tree directory".into(),
                ));
            }

            let full_p = if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}/{name}")
            };
            validate_repo_path(&full_p)?;
            let fp_len = full_p.len() as u64;

            let ent = pa[1].as_array()?;
            if ent.len() != 2 {
                return Err(CoreError::InvalidPack("malformed TreeEntry".into()));
            }
            let etag = ent[0].as_u64()?;
            let ebody = ent[1].as_array()?;
            match etag {
                0 => {
                    if ebody.len() != 5 {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::File must have 5 fields".into(),
                        ));
                    }
                    let bid = Digest::from_cbor(&ebody[0])?;
                    let rid = Digest::from_cbor(&ebody[1])?;
                    let is_chk = ebody[2].as_bool()?;
                    let exe = ebody[3].as_bool()?;
                    let sz = BoundedSqlInt::new(ebody[4].as_u64()?)?.get();
                    let _ = verify_blob_closure(
                        store,
                        live_redacted,
                        repo_id,
                        repo_alg,
                        &bid,
                        &rid,
                        is_chk,
                        sz,
                        ordinal,
                        visible_packs,
                        allow_future_redaction,
                        allow_already_redacted,
                        false,
                    )?;
                    flat_files.insert(
                        full_p,
                        FlatEntry::File(FlatFileInfo {
                            blob_id: bid,
                            repr_id: rid,
                            is_chunked: is_chk,
                            executable: exe,
                            size_bytes: sz,
                        }),
                    );
                    exp_files += 1;
                    exp_bytes += fp_len + nb.len() as u64 + 80;
                }
                1 => {
                    if ebody.len() != 1 {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::Symlink must have 1 field".into(),
                        ));
                    }
                    let tgt = ebody[0].as_bytes()?;
                    if !(1..=4096).contains(&tgt.len()) {
                        return Err(CoreError::InvalidPack(
                            "symlink target_bytes out of 1..=4096".into(),
                        ));
                    }
                    flat_files.insert(full_p, FlatEntry::Symlink(tgt.to_vec()));
                    exp_files += 1;
                    exp_bytes += fp_len + nb.len() as u64 + tgt.len() as u64 + 32;
                }
                2 => {
                    if ebody.len() != 3 {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::Directory must have 3 fields".into(),
                        ));
                    }
                    let ctid = Digest::from_cbor(&ebody[0])?;
                    let c_conf = ebody[1].as_bool()?;
                    let c_sub = ebody[2].as_bool()?;
                    let (sub_f, sub_d, sub_b, actual_conf, actual_sub) = walk(
                        store,
                        live_redacted,
                        repo_id,
                        repo_alg,
                        &ctid,
                        &full_p,
                        ordinal,
                        visible_packs,
                        allow_future_redaction,
                        allow_already_redacted,
                        flat_files,
                    )?;
                    if c_conf != actual_conf || c_sub != actual_sub {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::Directory conflict/submodule rollup mismatch".into(),
                        ));
                    }
                    exp_files += sub_f;
                    exp_dirs += sub_d;
                    exp_bytes += nb.len() as u64 + sub_b;
                    calc_conf |= actual_conf;
                    calc_sub |= actual_sub;
                }
                3 => {
                    if ebody.len() != 1 {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::GitSubmodule must have 1 field".into(),
                        ));
                    }
                    let (gtag, goid) = parse_git_oid(&ebody[0])?;
                    flat_files.insert(full_p, FlatEntry::Submodule(gtag, goid));
                    exp_files += 1;
                    exp_bytes += fp_len + nb.len() as u64 + 64;
                    calc_sub = true;
                }
                4 => {
                    if ebody.len() != 2 {
                        return Err(CoreError::InvalidPack(
                            "TreeEntry::Conflict must have 2 fields".into(),
                        ));
                    }
                    validate_conflict_body(
                        store,
                        live_redacted,
                        repo_id,
                        repo_alg,
                        &ebody[0],
                        &ebody[1],
                        ordinal,
                        visible_packs,
                        allow_future_redaction,
                        allow_already_redacted,
                    )?;
                    let c_len = cbor_encode(&ent[1])?.len() as u64;
                    flat_files.insert(full_p, FlatEntry::Conflict(ent[1].clone()));
                    exp_files += 1;
                    exp_bytes += fp_len + nb.len() as u64 + c_len;
                    calc_conf = true;
                }
                _ => {
                    return Err(CoreError::InvalidPack(format!(
                        "unknown TreeEntry tag {etag}"
                    )));
                }
            }
            if exp_files > MAX_TREE_EXPANDED_PATHS
                || exp_dirs > MAX_TREE_EXPANDED_DIRS
                || exp_bytes > MAX_TREE_EXPANDED_INLINE_BYTES
            {
                return Err(CoreError::protocol(
                    "ERR_TREE_EXPANSION_LIMIT",
                    "Tree exceeds DAG expansion cardinality or inline byte budget",
                ));
            }
        }
        if has_conf != calc_conf || has_sub != calc_sub {
            return Err(CoreError::InvalidPack(
                "Tree has_conflicts/has_submodules rollup mismatch".into(),
            ));
        }
        Ok((exp_files, exp_dirs, exp_bytes, calc_conf, calc_sub))
    }

    let (_, total_dirs, _, has_conflicts, _) = walk(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        root_tree_id,
        "",
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_already_redacted,
        &mut flat_files,
    )?;
    Ok(VerifiedTreeClosure {
        flat_files,
        total_dirs,
        has_conflicts,
    })
}

pub fn parse_git_oid(v: &CborValue) -> Result<(u8, Vec<u8>)> {
    let arr = v.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidPack("GitOid must have 2 fields".into()));
    }
    let tag = u8::try_from(arr[0].as_u64()?)
        .map_err(|_| CoreError::InvalidPack("invalid GitOid tag".into()))?;
    let want_len = match tag {
        0 => 20,
        1 => 32,
        _ => return Err(CoreError::InvalidPack("GitOid tag must be 0 or 1".into())),
    };
    let bytes = arr[1].as_bytes()?;
    if bytes.len() != want_len {
        return Err(CoreError::InvalidPack("GitOid byte length mismatch".into()));
    }
    Ok((tag, bytes.to_vec()))
}

#[allow(clippy::too_many_arguments)]
fn validate_conflict_body(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    base_side: &CborValue,
    pos_sides: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
) -> Result<()> {
    let psides = pos_sides.as_array()?;
    if !(2..=16).contains(&psides.len()) {
        return Err(CoreError::InvalidPack(
            "Conflict positive_sides count outside 2..=16".into(),
        ));
    }
    let mut terms: Vec<&CborValue> = Vec::with_capacity(psides.len() + 1);
    if !base_side.is_null() {
        terms.push(base_side);
    }
    for ps in psides {
        let psa = ps.as_array()?;
        if psa.len() != 2 {
            return Err(CoreError::InvalidPack("malformed ConflictSide".into()));
        }
        let orig = psa[1].as_array()?;
        if orig.len() != 4 {
            return Err(CoreError::InvalidPack(
                "malformed ConflictSide.origin".into(),
            ));
        }
        validate_segment_id(orig[0].as_text()?)?;
        let _ = Digest::from_cbor(&orig[1])?;
        if orig[2].as_u64()? > u64::from(u32::MAX) {
            return Err(CoreError::InvalidPack(
                "ConflictSide.start_line exceeds u32".into(),
            ));
        }
        let sym = orig[3].as_text()?;
        if sym.len() > 256 {
            return Err(CoreError::InvalidPack(
                "ConflictSide.symbol_or_context exceeds 256 B".into(),
            ));
        }
        terms.push(&psa[0]);
    }
    for tm in terms {
        let ta = tm.as_array()?;
        if ta.len() != 2 {
            return Err(CoreError::InvalidPack("malformed ConflictTerm".into()));
        }
        let ttag = ta[0].as_u64()?;
        let tb = ta[1].as_array()?;
        match ttag {
            0 => {
                if tb.len() != 5 {
                    return Err(CoreError::InvalidPack(
                        "ConflictTerm::File must have 5 fields".into(),
                    ));
                }
                let bid = Digest::from_cbor(&tb[0])?;
                let rid = Digest::from_cbor(&tb[1])?;
                let is_chk = tb[2].as_bool()?;
                let _exe = tb[3].as_bool()?;
                let sz = BoundedSqlInt::new(tb[4].as_u64()?)?.get();
                let _ = verify_blob_closure(
                    store,
                    live_redacted,
                    repo_id,
                    repo_alg,
                    &bid,
                    &rid,
                    is_chk,
                    sz,
                    ordinal,
                    visible_packs,
                    allow_future_redaction,
                    allow_already_redacted,
                    false,
                )?;
            }
            1 => {
                if tb.len() != 1 || !(1..=4096).contains(&tb[0].as_bytes()?.len()) {
                    return Err(CoreError::InvalidPack(
                        "ConflictTerm::Symlink invalid".into(),
                    ));
                }
            }
            2 => {
                if tb.len() != 1 {
                    return Err(CoreError::InvalidPack(
                        "ConflictTerm::Submodule invalid".into(),
                    ));
                }
                let _ = parse_git_oid(&tb[0])?;
            }
            _ => {
                return Err(CoreError::InvalidPack("unknown ConflictTerm tag".into()));
            }
        }
    }
    Ok(())
}

/// Decode inline `[0, Map]` or paged `[1, [FileChangePageDigest; 1..=64]]` `FileChangeSet`
/// enforcing strict ascending `cbor_encode(RepoPath)` order across pages and the 256 MiB cap.
#[allow(clippy::too_many_arguments)]
pub fn decode_file_change_set(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    fcset: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
) -> Result<Vec<(String, CborValue)>> {
    let arr = fcset.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidPack("malformed FileChangeSet".into()));
    }
    let mut pairs: Vec<(String, CborValue)> = Vec::new();
    match arr[0].as_u64()? {
        0 => {
            let items = arr[1].as_map()?;
            for (k, v) in items {
                pairs.push((k.as_text()?.to_owned(), v.clone()));
            }
        }
        1 => {
            let page_digs = arr[1].as_array()?;
            if page_digs.is_empty() || page_digs.len() > 64 {
                return Err(CoreError::InvalidPack(
                    "FileChangeSet page count outside 1..=64".into(),
                ));
            }
            let mut prev_key_enc: Option<Vec<u8>> = None;
            for (expected_idx, pdig_val) in page_digs.iter().enumerate() {
                let pdig = Digest::from_cbor(pdig_val)?;
                let raw = resolve_member_checked(
                    store,
                    live_redacted,
                    repo_id,
                    repo_alg,
                    &pdig,
                    MemberKind::FileChangePage,
                    ordinal,
                    visible_packs,
                    false,
                    false,
                )?
                .ok_or_else(|| CoreError::InvalidPack("missing FileChangePage".into()))?;
                if raw.len() > MAX_SCOPE_PAGE_CBOR_BYTES {
                    return Err(CoreError::InvalidPack(
                        "FileChangePage exceeds 24 MiB".into(),
                    ));
                }
                let pval = cbor_decode(&raw)?;
                let pobj = pval.as_array()?;
                if pobj.len() != 3
                    || pobj[0].as_u64()? != 1
                    || pobj[1].as_u64()? != expected_idx as u64
                {
                    return Err(CoreError::InvalidPack(
                        "FileChangePage header or page_idx mismatch".into(),
                    ));
                }
                for (k, v) in pobj[2].as_map()? {
                    let ks = k.as_text()?;
                    let kenc = cbor_encode(k)?;
                    if let Some(ref prev) = prev_key_enc {
                        if kenc <= *prev {
                            return Err(CoreError::InvalidPack(
                                "FileChangePages keys not strictly ascending across pages".into(),
                            ));
                        }
                    }
                    prev_key_enc = Some(kenc);
                    pairs.push((ks.to_owned(), v.clone()));
                }
            }
        }
        _ => {
            return Err(CoreError::InvalidPack("unknown FileChangeSet tag".into()));
        }
    }
    let mut tot_bytes = 0usize;
    for (k, v) in &pairs {
        tot_bytes = tot_bytes
            .saturating_add(cbor_encode(&CborValue::Text(k.clone()))?.len())
            .saturating_add(cbor_encode(v)?.len());
    }
    if pairs.len() > MAX_TREE_EXPANDED_PATHS as usize
        || tot_bytes > MAX_FILE_CHANGE_TOTAL_CBOR_BYTES
    {
        return Err(CoreError::protocol(
            "ERR_FILE_CHANGES_BYTE_LIMIT",
            "FileChangeSet exceeds 1,048,576 entries or 256 MiB admission cap",
        ));
    }
    Ok(pairs)
}

/// Apply Bonsai `FileChangeSet` to `base_flat` in `O(N log N)`, validating `CopyInfo` against
/// `prior_revs` and `non_canonical_lfs_blob <= 1024 B`, returning `(expected_flat, touched_paths)`.
#[allow(clippy::too_many_arguments)]
pub fn apply_file_changes<F>(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    base_flat: &BTreeMap<String, FlatEntry>,
    fc_pairs: &[(String, CborValue)],
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    has_prior_leaf: F,
) -> Result<(BTreeMap<String, FlatEntry>, BTreeSet<String>)>
where
    F: Fn(&Digest, &str) -> bool,
{
    let mut expected = base_flat.clone();
    let mut touched = BTreeSet::new();

    for (fpath, fchg_val) in fc_pairs {
        validate_repo_path(fpath)?;
        touched.insert(fpath.clone());
        let fchg = fchg_val.as_array()?;
        if fchg.len() != 2 {
            return Err(CoreError::InvalidPack("malformed FileChange".into()));
        }
        let ftag = fchg[0].as_u64()?;
        let fbody = fchg[1].as_array()?;
        if ftag == 4 {
            if !fbody.is_empty() || expected.remove(fpath).is_none() {
                return Err(CoreError::InvalidPack(format!(
                    "FileChange::Delete invalid or on absent path {fpath:?}"
                )));
            }
            continue;
        }

        // Prune any ancestor regular file that is now becoming a directory.
        let mut anc_cur = String::new();
        let segs: Vec<&str> = fpath.split('/').collect();
        for seg in &segs[..segs.len() - 1] {
            if !anc_cur.is_empty() {
                anc_cur.push('/');
            }
            anc_cur.push_str(seg);
            if expected.remove(&anc_cur).is_some() {
                touched.insert(anc_cur.clone());
            }
        }

        // Prune any descendants under `fpath + "/"` if a directory is replaced by a leaf.
        let dir_pref = format!("{fpath}/");
        let to_remove: Vec<String> = expected
            .range(dir_pref.clone()..)
            .take_while(|(k, _)| k.starts_with(&dir_pref))
            .map(|(k, _)| k.clone())
            .collect();
        for child in to_remove {
            expected.remove(&child);
            touched.insert(child);
        }

        match ftag {
            0 => {
                if fbody.len() != 7 {
                    return Err(CoreError::InvalidPack(
                        "FileChange::UpsertFile must have 7 fields".into(),
                    ));
                }
                let bid = Digest::from_cbor(&fbody[0])?;
                let rid = Digest::from_cbor(&fbody[1])?;
                let is_chk = fbody[2].as_bool()?;
                let exe = fbody[3].as_bool()?;
                let sz = BoundedSqlInt::new(fbody[4].as_u64()?)?.get();
                if !fbody[6].is_null() {
                    let lfs = Digest::from_cbor(&fbody[6])?;
                    if let Some(lfs_raw) = resolve_member_checked(
                        store,
                        live_redacted,
                        repo_id,
                        repo_alg,
                        &lfs,
                        MemberKind::WholeBlob,
                        ordinal,
                        visible_packs,
                        true,
                        false,
                    )? {
                        if lfs_raw.len() > 1024 {
                            return Err(CoreError::InvalidPack(
                                "non_canonical_lfs_blob > 1024 B".into(),
                            ));
                        }
                    }
                }
                if !fbody[5].is_null() {
                    let ci = fbody[5].as_array()?;
                    if ci.len() != 2 {
                        return Err(CoreError::InvalidPack("malformed CopyInfo".into()));
                    }
                    let from_rev = Digest::from_cbor(&ci[0])?;
                    let from_path = ci[1].as_text()?;
                    validate_repo_path(from_path)?;
                    if !has_prior_leaf(&from_rev, from_path) {
                        return Err(CoreError::InvalidPack(
                            "CopyInfo references unpublished Revision or missing source leaf"
                                .into(),
                        ));
                    }
                    touched.insert(from_path.to_owned());
                }
                expected.insert(
                    fpath.clone(),
                    FlatEntry::File(FlatFileInfo {
                        blob_id: bid,
                        repr_id: rid,
                        is_chunked: is_chk,
                        executable: exe,
                        size_bytes: sz,
                    }),
                );
            }
            1 => {
                if fbody.len() != 2 {
                    return Err(CoreError::InvalidPack(
                        "FileChange::UpsertSymlink must have 2 fields".into(),
                    ));
                }
                let tgt = fbody[0].as_bytes()?;
                if !(1..=4096).contains(&tgt.len()) {
                    return Err(CoreError::InvalidPack(
                        "UpsertSymlink target_bytes out of bounds".into(),
                    ));
                }
                if !fbody[1].is_null() {
                    let ci = fbody[1].as_array()?;
                    if ci.len() != 2 {
                        return Err(CoreError::InvalidPack("malformed CopyInfo".into()));
                    }
                    let from_rev = Digest::from_cbor(&ci[0])?;
                    let from_path = ci[1].as_text()?;
                    validate_repo_path(from_path)?;
                    if !has_prior_leaf(&from_rev, from_path) {
                        return Err(CoreError::InvalidPack(
                            "CopyInfo references unpublished Revision or missing source leaf"
                                .into(),
                        ));
                    }
                    touched.insert(from_path.to_owned());
                }
                expected.insert(fpath.clone(), FlatEntry::Symlink(tgt.to_vec()));
            }
            2 => {
                if fbody.len() != 1 {
                    return Err(CoreError::InvalidPack(
                        "FileChange::UpsertSubmodule invalid".into(),
                    ));
                }
                let (gtag, goid) = parse_git_oid(&fbody[0])?;
                expected.insert(fpath.clone(), FlatEntry::Submodule(gtag, goid));
            }
            3 => {
                expected.insert(fpath.clone(), FlatEntry::Conflict(fchg[1].clone()));
            }
            _ => {
                return Err(CoreError::InvalidPack(format!(
                    "unknown FileChange tag {ftag}"
                )));
            }
        }
    }

    Ok((expected, touched))
}

/// Validate 8-field `ProvenanceRecord` (`PS-WIRE-TREE-02`).
pub fn validate_provenance_record(
    prov: &CborValue,
    want_actor: Option<&str>,
    want_sponsor: Option<&str>,
    want_sponsor_kind: Option<u8>,
    want_thread: Option<&str>,
) -> Result<String> {
    let arr = prov.as_array()?;
    if arr.len() != 8 {
        return Err(CoreError::InvalidFrame(
            "ProvenanceRecord must have 8 fields".into(),
        ));
    }
    let p_act = arr[0].as_text()?;
    validate_segment_id(p_act)?;
    let p_spk = u8::try_from(arr[1].as_u64()?)
        .map_err(|_| CoreError::InvalidFrame("provenance.sponsor_kind invalid".into()))?;
    if p_spk > 1 {
        return Err(CoreError::InvalidFrame(
            "provenance.sponsor_kind must be 0 or 1".into(),
        ));
    }
    let p_sp = arr[2].as_text()?;
    validate_segment_id(p_sp)?;
    if !arr[3].is_null() {
        validate_segment_id(arr[3].as_text()?)?;
    }
    if !arr[4].is_null() {
        validate_segment_id(arr[4].as_text()?)?;
    }
    let p_thr = arr[5].as_text()?;
    validate_segment_id(p_thr)?;
    if !arr[6].is_null() {
        validate_segment_id(arr[6].as_text()?)?;
    }
    if !arr[7].is_null() {
        validate_slash_id(arr[7].as_text()?)?;
    }
    if want_actor.is_some_and(|w| p_act != w) {
        return Err(CoreError::InvalidFrame(
            "provenance.actor_id disagrees with caller actor_id".into(),
        ));
    }
    if want_sponsor.is_some_and(|w| p_sp != w) {
        return Err(CoreError::InvalidFrame(
            "provenance.sponsor_id disagrees with caller sponsor_id".into(),
        ));
    }
    if want_sponsor_kind.is_some_and(|w| p_spk != w) {
        return Err(CoreError::InvalidFrame(
            "provenance.sponsor_kind disagrees with enrolled sponsor".into(),
        ));
    }
    if want_thread.is_some_and(|w| p_thr != w) {
        return Err(CoreError::InvalidFrame(
            "provenance.thread_id disagrees with capability token thread_id".into(),
        ));
    }
    Ok(p_thr.to_owned())
}

/// Validate `SaltedTextBlob` (`[1, salt(32), text(0..=max_len)]`) and return the text.
pub fn validate_salted_text_blob(val: &CborValue, max_len: usize) -> Result<String> {
    let arr = val.as_array()?;
    if arr.len() != 3 || arr[0].as_u64()? != 1 || arr[1].as_bytes()?.len() != 32 {
        return Err(CoreError::InvalidPack("malformed SaltedTextBlob".into()));
    }
    let text = arr[2].as_text()?;
    if text.len() > max_len {
        return Err(CoreError::InvalidPack(
            "SaltedTextBlob text exceeds bound".into(),
        ));
    }
    Ok(text.to_owned())
}

/// Validate `SaltedBytesBlob` (`[1, salt(32), payload]`).
pub fn validate_salted_bytes_blob(val: &CborValue) -> Result<()> {
    let arr = val.as_array()?;
    if arr.len() != 3 || arr[0].as_u64()? != 1 || arr[1].as_bytes()?.len() != 32 {
        return Err(CoreError::InvalidPack("malformed SaltedBytesBlob".into()));
    }
    let _ = arr[2].as_bytes()?;
    Ok(())
}

/// Validate `SaltedEnvMap` (`[1, salt(32), Map<tstr(1..256), tstr(0..4096)>]`).
pub fn validate_salted_env_map(val: &CborValue) -> Result<BTreeMap<String, String>> {
    let arr = val.as_array()?;
    if arr.len() != 3 || arr[0].as_u64()? != 1 || arr[1].as_bytes()?.len() != 32 {
        return Err(CoreError::InvalidPack("malformed SaltedEnvMap".into()));
    }
    let mut out = BTreeMap::new();
    for (k, v) in arr[2].as_map()? {
        let ks = k.as_text()?;
        let vs = v.as_text()?;
        if !(1..=256).contains(&ks.len()) || vs.len() > 4096 {
            return Err(CoreError::InvalidPack(
                "SaltedEnvMap entry length out of bounds".into(),
            ));
        }
        out.insert(ks.to_owned(), vs.to_owned());
    }
    Ok(out)
}

/// Validate 6-field `IntentProse` (`PS-WIRE-TREE-02`).
pub fn validate_intent_prose(val: &CborValue) -> Result<()> {
    let arr = val.as_array()?;
    if arr.len() != 6 || arr[0].as_u64()? != 1 || arr[1].as_bytes()?.len() != 32 {
        return Err(CoreError::InvalidPack(
            "malformed salted IntentProse".into(),
        ));
    }
    let goal = arr[2].as_text()?;
    if !(1..=16_384).contains(&goal.len()) {
        return Err(CoreError::InvalidPack(
            "IntentProse.goal length invalid".into(),
        ));
    }
    let criteria = arr[3].as_array()?;
    if criteria.len() > 128 {
        return Err(CoreError::InvalidPack(
            "IntentProse.acceptance_criteria > 128".into(),
        ));
    }
    for c in criteria {
        if !(1..=4096).contains(&c.as_text()?.len()) {
            return Err(CoreError::InvalidPack(
                "IntentProse.acceptance_criteria item length invalid".into(),
            ));
        }
    }
    let decisions = arr[4].as_array()?;
    if decisions.len() > 64 {
        return Err(CoreError::InvalidPack("IntentProse.decisions > 64".into()));
    }
    for d in decisions {
        let da = d.as_array()?;
        if da.len() != 3
            || !(1..=512).contains(&da[0].as_text()?.len())
            || !(1..=4096).contains(&da[1].as_text()?.len())
            || !(1..=8192).contains(&da[2].as_text()?.len())
        {
            return Err(CoreError::InvalidPack(
                "IntentProse.decision malformed or length invalid".into(),
            ));
        }
    }
    let constraints = arr[5].as_array()?;
    if constraints.len() > 64 {
        return Err(CoreError::InvalidPack(
            "IntentProse.constraints > 64".into(),
        ));
    }
    for cn in constraints {
        if !(1..=4096).contains(&cn.as_text()?.len()) {
            return Err(CoreError::InvalidPack(
                "IntentProse.constraints item length invalid".into(),
            ));
        }
    }
    Ok(())
}

/// Validate 11-field `CheckSpec` (`PS-WIRE-CHK-02`).
pub fn validate_check_spec_obj(val: &CborValue) -> Result<()> {
    let arr = val.as_array()?;
    if arr.len() != 11 || arr[0].as_u64()? != 1 {
        return Err(CoreError::InvalidPack(
            "CheckSpec must be 11-field v1 array".into(),
        ));
    }
    validate_scoped_id(arr[1].as_text()?)?;
    let argv = arr[2].as_array()?;
    if !(1..=256).contains(&argv.len()) {
        return Err(CoreError::InvalidPack(
            "CheckSpec.command_argv must have 1..=256 entries".into(),
        ));
    }
    for a in argv {
        if !(1..=4096).contains(&a.as_text()?.len()) {
            return Err(CoreError::InvalidPack(
                "CheckSpec.command_argv item length invalid".into(),
            ));
        }
    }
    let _ = arr[3].as_bool()?;
    let _ = arr[4].as_bool()?;
    let _ = arr[5].as_bool()?;
    let _ = arr[6].as_bool()?;
    let drvs = arr[7].as_map()?;
    if drvs.len() > 256 {
        return Err(CoreError::InvalidPack(
            "CheckSpec.driver_blobs exceeds 256".into(),
        ));
    }
    for (k, v) in drvs {
        validate_repo_path(k.as_text()?)?;
        let va = v.as_array()?;
        if va.len() != 2 {
            return Err(CoreError::InvalidPack(
                "CheckSpec.driver_blobs value must be [Digest, bool]".into(),
            ));
        }
        let _ = Digest::from_cbor(&va[0])?;
        let _ = va[1].as_bool()?;
    }
    let srules = arr[8].as_array()?;
    if srules.len() > 1024 {
        return Err(CoreError::InvalidPack(
            "CheckSpec.scope_rules exceeds 1024".into(),
        ));
    }
    for sr in srules {
        if !(1..=1024).contains(&sr.as_text()?.len()) {
            return Err(CoreError::InvalidPack(
                "CheckSpec.scope_rules item length invalid".into(),
            ));
        }
    }
    if !arr[9].is_null() && arr[9].as_u64()? > u64::from(u32::MAX) {
        return Err(CoreError::InvalidPack(
            "CheckSpec.min_discovered_tests exceeds u32".into(),
        ));
    }
    if arr[10].as_u64()? > 8 {
        return Err(CoreError::InvalidPack(
            "CheckSpec.flake_retries exceeds 8".into(),
        ));
    }
    Ok(())
}

/// Validate 6-field `EnvFingerprint` (`PS-WIRE-CHK-02`).
pub fn validate_env_fp_obj(val: &CborValue) -> Result<()> {
    let arr = val.as_array()?;
    if arr.len() != 6 || arr[0].as_u64()? != 1 {
        return Err(CoreError::InvalidPack(
            "EnvFingerprint must be 6-field v1 array".into(),
        ));
    }
    let argv = arr[1].as_array()?;
    if !(1..=256).contains(&argv.len()) {
        return Err(CoreError::InvalidPack(
            "EnvFingerprint.expanded_argv must have 1..=256 entries".into(),
        ));
    }
    for a in argv {
        if !(1..=4096).contains(&a.as_text()?.len()) {
            return Err(CoreError::InvalidPack(
                "EnvFingerprint.expanded_argv item length invalid".into(),
            ));
        }
    }
    if !arr[2].is_null() {
        let _ = Digest::from_cbor(&arr[2])?;
    }
    let _ = Digest::from_cbor(&arr[3])?;
    let _ = Digest::from_cbor(&arr[4])?;
    let fixs = arr[5].as_array()?;
    if fixs.len() > 64 {
        return Err(CoreError::InvalidPack(
            "EnvFingerprint.fixture_digests exceeds 64".into(),
        ));
    }
    for fx in fixs {
        let fa = fx.as_array()?;
        if fa.len() != 2 {
            return Err(CoreError::InvalidPack(
                "EnvFingerprint.fixture_digests entry malformed".into(),
            ));
        }
        validate_segment_id(fa[0].as_text()?)?;
        let _ = Digest::from_cbor(&fa[1])?;
    }
    Ok(())
}

/// Validate `ArtifactDescriptor` (`PS-WIRE-CHK-01`).
pub fn validate_artifact_descriptor(val: &CborValue) -> Result<()> {
    let arr = val.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidPack(
            "malformed ArtifactDescriptor".into(),
        ));
    }
    let tag = arr[0].as_u64()?;
    let body = arr[1].as_array()?;
    let ameta = match tag {
        0 => {
            if body.len() != 6 {
                return Err(CoreError::InvalidPack(
                    "InternalBlob ArtifactDescriptor expects 6 fields".into(),
                ));
            }
            let _ = Digest::from_cbor(&body[0])?;
            let _ = Digest::from_cbor(&body[1])?;
            let _ = body[2].as_bool()?;
            let _ = BoundedSqlInt::new(body[3].as_u64()?)?;
            validate_segment_id(body[4].as_text()?)?;
            &body[5]
        }
        1 => {
            if body.len() != 4 {
                return Err(CoreError::InvalidPack(
                    "ExternalDigestUri ArtifactDescriptor expects 4 fields".into(),
                ));
            }
            if !(1..=4096).contains(&body[0].as_text()?.len()) {
                return Err(CoreError::InvalidPack(
                    "ArtifactDescriptor.uri length invalid".into(),
                ));
            }
            let _ = Digest::from_cbor(&body[1])?;
            validate_segment_id(body[2].as_text()?)?;
            &body[3]
        }
        _ => {
            return Err(CoreError::InvalidPack(
                "unknown ArtifactDescriptor tag".into(),
            ));
        }
    };
    let m = ameta.as_map()?;
    if m.len() > 256 {
        return Err(CoreError::InvalidPack(
            "ArtifactDescriptor.meta exceeds 256 entries".into(),
        ));
    }
    for (k, v) in m {
        validate_segment_id(k.as_text()?)?;
        if v.as_text()?.len() > 4096 {
            return Err(CoreError::InvalidPack(
                "ArtifactDescriptor.meta value exceeds 4096 B".into(),
            ));
        }
    }
    Ok(())
}

/// Exact `PS-WIRE-CHK-02` segment-aware glob matcher (`*` within 1 segment, `**` 0..N segments).
#[must_use]
pub fn seg_glob_match(rule: &str, path: &str) -> bool {
    fn match_one(pat: &str, seg: &str) -> bool {
        let parts: Vec<&str> = pat.split('*').collect();
        if parts.len() == 1 {
            return pat == seg;
        }
        let first = parts[0];
        let last = parts[parts.len() - 1];
        if !seg.starts_with(first) || !seg.ends_with(last) || seg.len() < first.len() + last.len() {
            return false;
        }
        let mut pos = first.len();
        let end = seg.len() - last.len();
        for mid in &parts[1..parts.len() - 1] {
            if let Some(rel) = seg[pos..end].find(mid) {
                pos += rel + mid.len();
            } else {
                return false;
            }
        }
        true
    }

    let r_segs: Vec<&str> = rule.split('/').collect();
    let p_segs: Vec<&str> = path.split('/').collect();
    let pn = p_segs.len();

    // O(|r_segs| * |p_segs|) iterative DP: zero recursion and zero exponential `**` backtracking.
    let mut dp = vec![false; pn + 1];
    dp[0] = true;
    for r_seg in r_segs {
        let mut next = vec![false; pn + 1];
        if r_seg == "**" {
            let mut seen = false;
            for j in 0..=pn {
                seen |= dp[j];
                next[j] = seen;
            }
        } else {
            for j in 0..pn {
                if dp[j] && match_one(r_seg, p_segs[j]) {
                    next[j + 1] = true;
                }
            }
        }
        dp = next;
    }
    dp[pn]
}

#[inline]
const fn cbor_uint_len(v: u64) -> usize {
    if v < 24 {
        1
    } else if v <= u8::MAX as u64 {
        2
    } else if v <= u16::MAX as u64 {
        3
    } else if v <= u32::MAX as u64 {
        5
    } else {
        9
    }
}

/// Pack `ScopeManifestPage`s greedily (`<= 65,536` items & `<= 24 MiB` CBOR/page, `<= 64` pages)
/// in linear `O(N)` time using exact incremental canonical CBOR length accounting and return the
/// canonical `ScopeDigest` (`PS-WIRE-CHK-02`).
pub fn pack_scope_manifest_digest(
    sorted_entries: &[(String, CborValue)],
    sorted_dirs: &[(Option<String>, Vec<String>)],
    alg: HashAlg,
) -> Result<Digest> {
    let mut page_digests: Vec<CborValue> = Vec::new();
    let mut ei = 0usize;
    let mut di = 0usize;
    let ne = sorted_entries.len();
    let nd = sorted_dirs.len();
    let mut pending_e: Option<(CborValue, CborValue, usize)> = None;
    let mut pending_d: Option<(CborValue, usize)> = None;

    while ei < ne || di < nd || page_digests.is_empty() {
        let p_idx = page_digests.len();
        if p_idx >= 64 {
            return Err(CoreError::protocol(
                "ERR_SCOPE_PAGE_OVERFLOW",
                "ScopeManifest exceeds 64 pages",
            ));
        }
        // ScopeManifestPage = [1, p_idx, map(cur_e), arr(cur_d)]:
        // 1 (4-elem array hdr) + 1 (Uint(1)) + cbor_uint_len(p_idx)
        let fixed_hdr = 2 + cbor_uint_len(p_idx as u64);
        let mut cur_e: Vec<(CborValue, CborValue)> = Vec::new();
        let mut cur_d: Vec<CborValue> = Vec::new();
        let mut e_bytes = 0usize;
        let mut d_bytes = 0usize;

        while ei < ne && cur_e.len() < 65_536 {
            let (k_val, v_val, item_len) = match pending_e.take() {
                Some(p) => p,
                None => {
                    let k = CborValue::Text(sorted_entries[ei].0.clone());
                    let v = sorted_entries[ei].1.clone();
                    let len = cbor_encode(&k)?.len() + cbor_encode(&v)?.len();
                    (k, v, len)
                }
            };
            let next_e_len = cur_e.len() + 1;
            let next_e_bytes = e_bytes + item_len;
            let trial_len = fixed_hdr
                + cbor_uint_len(next_e_len as u64)
                + next_e_bytes
                + cbor_uint_len(cur_d.len() as u64)
                + d_bytes;
            if trial_len > MAX_SCOPE_PAGE_CBOR_BYTES {
                pending_e = Some((k_val, v_val, item_len));
                break;
            }
            cur_e.push((k_val, v_val));
            e_bytes = next_e_bytes;
            ei += 1;
        }
        while di < nd && cur_d.len() < 65_536 {
            let (d_val, item_len) = match pending_d.take() {
                Some(p) => p,
                None => {
                    let (ref dp, ref dm) = sorted_dirs[di];
                    let dv = CborValue::Array(vec![
                        dp.as_ref()
                            .map_or(CborValue::Null, |s| CborValue::Text(s.clone())),
                        CborValue::Array(dm.iter().cloned().map(CborValue::Text).collect()),
                    ]);
                    let len = cbor_encode(&dv)?.len();
                    (dv, len)
                }
            };
            let next_d_len = cur_d.len() + 1;
            let next_d_bytes = d_bytes + item_len;
            let trial_len = fixed_hdr
                + cbor_uint_len(cur_e.len() as u64)
                + e_bytes
                + cbor_uint_len(next_d_len as u64)
                + next_d_bytes;
            if trial_len > MAX_SCOPE_PAGE_CBOR_BYTES {
                pending_d = Some((d_val, item_len));
                break;
            }
            cur_d.push(d_val);
            d_bytes = next_d_bytes;
            di += 1;
        }
        if cur_e.is_empty() && cur_d.is_empty() && (ei < ne || di < nd) {
            return Err(CoreError::protocol(
                "ERR_SCOPE_PAGE_OVERFLOW",
                "single ScopeManifest item exceeds 24 MiB page budget",
            ));
        }
        let expected_page_len = fixed_hdr
            + cbor_uint_len(cur_e.len() as u64)
            + e_bytes
            + cbor_uint_len(cur_d.len() as u64)
            + d_bytes;
        let page_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(p_idx as u64),
            CborValue::Map(cur_e),
            CborValue::Array(cur_d),
        ]))?;
        debug_assert_eq!(page_cbor.len(), expected_page_len);
        let pdig = domain_digest(alg, domains::SCOPE_PAGE, &page_cbor);
        page_digests.push(pdig.to_cbor());
    }

    let sman_cbor = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(false),
        CborValue::Array(page_digests),
        CborValue::Uint(ne as u64),
        CborValue::Uint(nd as u64),
    ]))?;
    Ok(domain_digest(alg, domains::SCOPE, &sman_cbor))
}

/// Compute exact `ScopeDigest` for `cand_tree` under `cspec_obj` (`PS-WIRE-CHK-02`).
pub fn compute_scope_digest_for_tree(
    repo_alg: HashAlg,
    cand_tree: &Digest,
    flat_files: &BTreeMap<String, FlatEntry>,
    total_dirs: u64,
    cspec_obj: &CborValue,
) -> Result<Digest> {
    let cs = cspec_obj.as_array()?;
    let strict_in = cs[3].as_bool()?;
    let rules = cs[8].as_array()?;
    if !strict_in {
        let sman_cbor = cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bool(true),
            CborValue::Array(vec![cand_tree.to_cbor()]),
            CborValue::Uint(flat_files.len() as u64),
            CborValue::Uint(total_dirs),
        ]))?;
        return Ok(domain_digest(repo_alg, domains::SCOPE, &sman_cbor));
    }

    let mut rule_strs = Vec::with_capacity(rules.len());
    for r in rules {
        rule_strs.push(r.as_text()?);
    }

    let mut selected: Vec<(String, CborValue)> = Vec::new();
    let mut dir_children: BTreeMap<Option<String>, BTreeSet<String>> = BTreeMap::new();
    dir_children.insert(None, BTreeSet::new());

    for (p, entry) in flat_files {
        let mut hit = false;
        for r in &rule_strs {
            let (neg, pat) = match r.strip_prefix('!') {
                Some(rest) => (true, rest),
                None => (false, *r),
            };
            if seg_glob_match(pat, p) {
                hit = !neg;
            }
        }
        if !hit {
            continue;
        }
        let sc_ent = match entry {
            FlatEntry::Conflict(_) => {
                return Err(CoreError::InvalidPack(
                    "Conflict entry inside strict_inputs scope".into(),
                ));
            }
            FlatEntry::File(f) => CborValue::Array(vec![
                CborValue::Uint(0),
                CborValue::Array(vec![
                    f.blob_id.to_cbor(),
                    CborValue::Bool(f.executable),
                    CborValue::Uint(f.size_bytes),
                ]),
            ]),
            FlatEntry::Symlink(tgt) => CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Array(vec![CborValue::Bytes(tgt.clone())]),
            ]),
            FlatEntry::Submodule(gtag, goid) => CborValue::Array(vec![
                CborValue::Uint(2),
                CborValue::Array(vec![CborValue::Array(vec![
                    CborValue::Uint(u64::from(*gtag)),
                    CborValue::Bytes(goid.clone()),
                ])]),
            ]),
        };
        selected.push((p.clone(), sc_ent));

        let mut parent_d: Option<String> = None;
        for seg in p.split('/') {
            dir_children
                .entry(parent_d.clone())
                .or_default()
                .insert(seg.to_owned());
            parent_d = Some(match parent_d {
                None => seg.to_owned(),
                Some(prev) => format!("{prev}/{seg}"),
            });
        }
        dir_children.remove(&Some(p.clone()));
    }

    // Sort directory listings with `None` first, then raw UTF-8 ascending.
    let mut sorted_dirs: Vec<(Option<String>, Vec<String>)> = dir_children
        .into_iter()
        .map(|(d, ch)| (d, ch.into_iter().collect()))
        .collect();
    sorted_dirs.sort_by(|a, b| match (&a.0, &b.0) {
        (None, None) => std::cmp::Ordering::Equal,
        (None, Some(_)) => std::cmp::Ordering::Less,
        (Some(_), None) => std::cmp::Ordering::Greater,
        (Some(sa), Some(sb)) => sa.as_bytes().cmp(sb.as_bytes()),
    });

    pack_scope_manifest_digest(&selected, &sorted_dirs, repo_alg)
}

/// Compute runner-verifiable salted consumer `UpstreamBindCommit` (`PS-WIRE-LOG-04`).
pub fn compute_upstream_bind_commit(
    up_repo: &str,
    up_branch: &str,
    up_rev_id: &Digest,
    up_tree_id: &Digest,
    bind_nonce: &[u8; 32],
    alg: HashAlg,
) -> Result<Digest> {
    let payload = cbor_encode(&CborValue::Array(vec![
        CborValue::Text(up_repo.to_owned()),
        CborValue::Text(up_branch.to_owned()),
        up_rev_id.to_cbor(),
        up_tree_id.to_cbor(),
    ]))?;
    let mut buf = Vec::with_capacity(32 + payload.len());
    buf.extend_from_slice(bind_nonce);
    buf.extend_from_slice(&payload);
    Ok(domain_digest(alg, domains::UPSTREAM_BIND, &buf))
}

/// Tier-3 irreversible / migration path predicate (`PS-MUT-LAND-01`).
#[must_use]
pub fn is_tier3_irreversible_path(path: &str, repo_irrev_keys: &BTreeSet<String>) -> bool {
    let segs: Vec<&str> = path.split('/').collect();
    if segs.contains(&".wvn") || segs.contains(&"migrations") {
        return true;
    }
    if !segs.contains(&".sqlx")
        && segs
            .last()
            .is_some_and(|s| simple_casefold_u17(s).ends_with(".sql"))
    {
        return true;
    }
    repo_irrev_keys.contains(path)
        || repo_irrev_keys
            .iter()
            .any(|rk| path_rule_prefix(Some(rk.as_str()), Some(path)))
}

struct DecodedLockfileGraph {
    ids: BTreeSet<String>,
    local_ids: BTreeSet<String>,
    edges: BTreeSet<(String, String, u8)>,
    roots: BTreeSet<String>,
    lock_blob_id: Option<Digest>,
}

fn lock_field(s: &str, tail: &str) -> String {
    format!("{}:{s}:{tail}", s.len())
}

fn lock_node_id_local(name: &str, ver: &str, manifest_path: &str) -> String {
    format!(
        "local:{}",
        lock_field(name, &lock_field(ver, manifest_path))
    )
}

fn lock_node_id_ext(name: &str, ver: &str, uri: &str, pin: &str) -> String {
    format!(
        "ext:{}",
        lock_field(name, &lock_field(ver, &lock_field(uri, pin)))
    )
}

fn reachable_lock_nodes(
    ids: &BTreeSet<String>,
    edges: &BTreeSet<(String, String, u8)>,
    roots: &BTreeSet<String>,
) -> BTreeSet<String> {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (u, v, _) in edges {
        adj.entry(u.as_str()).or_default().push(v.as_str());
    }
    let mut vis: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<&str> = roots
        .iter()
        .filter(|r| ids.contains(*r))
        .map(String::as_str)
        .collect();
    while let Some(cur) = stack.pop() {
        if vis.insert(cur.to_owned()) {
            if let Some(nbrs) = adj.get(cur) {
                for &nxt in nbrs {
                    if !vis.contains(nxt) {
                        stack.push(nxt);
                    }
                }
            }
        }
    }
    vis
}

fn decode_cbor_lockfile_graph(raw: &[u8], want_fmt: u8) -> Option<DecodedLockfileGraph> {
    let val = cbor_decode(raw).ok()?;
    let obj = val.as_array().ok()?;
    if obj.len() != 6 || obj[0].as_u64().ok()? != 1 || obj[1].as_u64().ok()? != u64::from(want_fmt)
    {
        return None;
    }
    let lock_blob_id = if obj[2].is_null() {
        None
    } else {
        Some(Digest::from_cbor(&obj[2]).ok()?)
    };
    let raw_nodes = obj[3].as_array().ok()?;
    let raw_edges = obj[4].as_array().ok()?;
    let raw_roots = obj[5].as_array().ok()?;
    if lock_blob_id.is_none()
        && (!raw_nodes.is_empty() || !raw_edges.is_empty() || !raw_roots.is_empty())
    {
        return None;
    }
    if raw_nodes.len() > 65_536 || raw_edges.len() > 65_536 || raw_roots.len() > 65_536 {
        return None;
    }
    let mut ids = BTreeSet::new();
    let mut local_ids = BTreeSet::new();
    for nd_val in raw_nodes {
        let nd = nd_val.as_array().ok()?;
        if nd.len() != 2 {
            return None;
        }
        let kind = nd[0].as_u64().ok()?;
        let body = nd[1].as_array().ok()?;
        match kind {
            0 => {
                if body.len() != 3 {
                    return None;
                }
                let nm = body[0].as_text().ok()?;
                let vr = body[1].as_text().ok()?;
                let mp = body[2].as_text().ok()?;
                if nm.is_empty()
                    || vr.is_empty()
                    || mp.is_empty()
                    || nm.len() > 256
                    || vr.len() > 256
                {
                    return None;
                }
                validate_repo_path(mp).ok()?;
                let nid = lock_node_id_local(nm, vr, mp);
                if nid.len() > 512 || !ids.insert(nid.clone()) {
                    return None;
                }
                local_ids.insert(nid);
            }
            1 => {
                if body.len() != 4 {
                    return None;
                }
                let nm = body[0].as_text().ok()?;
                let vr = body[1].as_text().ok()?;
                let uri = body[2].as_text().ok()?;
                let pin = body[3].as_text().ok()?;
                if nm.is_empty()
                    || vr.is_empty()
                    || uri.is_empty()
                    || pin.is_empty()
                    || nm.len() > 256
                    || vr.len() > 256
                    || uri.len() > 2048
                    || pin.len() > 256
                {
                    return None;
                }
                if uri.starts_with("git+") {
                    let hash_cnt = uri.bytes().filter(|&b| b == b'#').count();
                    let suf = format!("#{pin}");
                    if !matches!(pin.len(), 40 | 64)
                        || !pin.bytes().all(|b| b.is_ascii_hexdigit())
                        || hash_cnt != 1
                        || !uri.ends_with(&suf)
                    {
                        return None;
                    }
                } else if !(uri.starts_with("registry+") || uri.starts_with("sparse+")) {
                    return None;
                }
                let nid = lock_node_id_ext(nm, vr, uri, pin);
                if nid.len() > 512 || !ids.insert(nid) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let mut edges = BTreeSet::new();
    for ed_val in raw_edges {
        let ed = ed_val.as_array().ok()?;
        if ed.len() != 3 {
            return None;
        }
        let u = ed[0].as_text().ok()?;
        let v = ed[1].as_text().ok()?;
        let k = u8::try_from(ed[2].as_u64().ok()?).ok()?;
        if k > 2 || u.len() > 512 || v.len() > 512 || !ids.contains(u) || !ids.contains(v) {
            return None;
        }
        if !edges.insert((u.to_owned(), v.to_owned(), k)) {
            return None;
        }
    }
    let mut roots = BTreeSet::new();
    let mut raw_roots_vec = Vec::with_capacity(raw_roots.len());
    for rt_val in raw_roots {
        let rt = rt_val.as_text().ok()?;
        if rt.len() > 512 || !ids.contains(rt) || !roots.insert(rt.to_owned()) {
            return None;
        }
        raw_roots_vec.push(rt.to_owned());
    }
    let want_roots: Vec<String> = reachable_lock_nodes(&ids, &edges, &local_ids)
        .into_iter()
        .collect();
    if !local_ids.is_subset(&roots) || raw_roots_vec != want_roots {
        return None;
    }
    Some(DecodedLockfileGraph {
        ids,
        local_ids,
        edges,
        roots,
        lock_blob_id,
    })
}

/// Verify the 4-witness Tier-2 `LockfileGraph` union obligations (`PS-WIRE-POL-01`, `LockTier.lean`).
#[must_use]
pub fn verify_tier2_lockfile_union(
    lock_fmt: Option<u8>,
    cbor_witnesses: &[Vec<u8>],
    expected_lockfile_blob_ids: &[Option<Digest>; 4],
    stable_manifest_paths: &BTreeSet<String>,
) -> bool {
    let Some(fmt) = lock_fmt else {
        return false;
    };
    if fmt > 1 || cbor_witnesses.len() != 4 {
        return false;
    }
    let (Some(b0), Some(ap), Some(tg), Some(cd)) = (
        decode_cbor_lockfile_graph(&cbor_witnesses[0], fmt),
        decode_cbor_lockfile_graph(&cbor_witnesses[1], fmt),
        decode_cbor_lockfile_graph(&cbor_witnesses[2], fmt),
        decode_cbor_lockfile_graph(&cbor_witnesses[3], fmt),
    ) else {
        return false;
    };
    if [
        &b0.lock_blob_id,
        &ap.lock_blob_id,
        &tg.lock_blob_id,
        &cd.lock_blob_id,
    ] != [
        &expected_lockfile_blob_ids[0],
        &expected_lockfile_blob_ids[1],
        &expected_lockfile_blob_ids[2],
        &expected_lockfile_blob_ids[3],
    ] {
        return false;
    }
    for lnid in &cd.local_ids {
        let Some(rest) = lnid.strip_prefix("local:") else {
            return false;
        };
        let Some((nlen_s, rest)) = rest.split_once(':') else {
            return false;
        };
        let Ok(nlen) = nlen_s.parse::<usize>() else {
            return false;
        };
        if rest.len() <= nlen || rest.as_bytes()[nlen] != b':' {
            return false;
        }
        let rest = &rest[nlen + 1..];
        let Some((vlen_s, rest)) = rest.split_once(':') else {
            return false;
        };
        let Ok(vlen) = vlen_s.parse::<usize>() else {
            return false;
        };
        if rest.len() <= vlen || rest.as_bytes()[vlen] != b':' {
            return false;
        }
        let mpath = &rest[vlen + 1..];
        if !stable_manifest_paths.contains(mpath) {
            return false;
        }
    }
    let union_n: BTreeSet<&String> = ap.ids.union(&tg.ids).collect();
    if !cd.ids.iter().all(|n| union_n.contains(n)) {
        return false;
    }
    let union_e: BTreeSet<&(String, String, u8)> = ap.edges.union(&tg.edges).collect();
    if !cd.edges.iter().all(|e| union_e.contains(e)) {
        return false;
    }
    for n in ap.ids.difference(&b0.ids) {
        if !cd.ids.contains(n) {
            return false;
        }
    }
    for e in ap.edges.difference(&b0.edges) {
        if !cd.edges.contains(e) {
            return false;
        }
    }
    if tg.roots != tg.ids || cd.roots != cd.ids {
        return false;
    }
    for rem_n in b0.ids.difference(&ap.ids) {
        if cd.ids.contains(rem_n) && !tg.roots.contains(rem_n) {
            return false;
        }
    }
    for rem_e in b0.edges.difference(&ap.edges) {
        if cd.edges.contains(rem_e) && (!tg.edges.contains(rem_e) || !tg.roots.contains(&rem_e.0)) {
            return false;
        }
    }
    true
}
