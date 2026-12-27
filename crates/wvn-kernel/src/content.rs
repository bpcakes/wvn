//! Sans-IO historical pack member store boundary (`MemberStore`) and Ring 0 content-closure
//! verification engine (`PS-CORE-05`, `PS-WIRE-TREE-01..02`, `PS-WIRE-PACK-03`, `PS-WIRE-CHK-01..04`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{CatalogedPackMeta, ChunkManifest, FastCdcSplitter, MemberKind};
use wvn_core::bounds::{BoundedSqlInt, MAX_CBOR_CONTAINER_LEN};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, DigestHasher, HashAlg, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{validate_scoped_id, validate_segment_id, validate_slash_id};
use wvn_core::unicode17::{is_nfc_u17, simple_casefold_u17, validate_repo_path};

mod prose;
pub use prose::prose_guard_matches;

use crate::auth::path_rule_prefix;
pub use crate::flat_files::FlatFiles;

/// Maximum `FileChangeSet` total encoded `(RepoPath, FileChange)` CBOR bytes (`256 MiB`).
pub const MAX_FILE_CHANGE_TOTAL_CBOR_BYTES: usize = 268_435_456;
const MAX_FILE_CHANGE_PAGES: usize = 64;
/// Maximum `ScopeManifestPage` / `FileChangePage` CBOR bytes (`24 MiB`).
pub const MAX_SCOPE_PAGE_CBOR_BYTES: usize = 25_165_824;
/// Maximum unchunked `WholeBlob` size (`256 KiB`).
pub const WHOLE_BLOB_MAX_BYTES: u64 = 262_144;
pub use wvn_core::bounds::MAX_MANIFEST_CHUNKS;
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
    /// Each surviving physical envelope's RawDict0 dependency must be in `visible`.
    fn verify_registered_pack(
        &self,
        repo_id: &str,
        meta: &CatalogedPackMeta,
        ordinal: u64,
        visible: &PackCut<'_>,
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
/// Small policy and merge inputs use [`resolve_flat_file_bytes`]. ProseGuard
/// compares ranges through a chunk reader without joining the payloads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedTreeClosure {
    pub flat_files: FlatFiles,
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

/// Payload retention during blob verification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlobRead {
    Discard,
    Collect,
    /// Validate the complete SaltedBytesBlob envelope using a bounded prefix.
    SaltedTrace,
}

impl From<bool> for BlobRead {
    fn from(collect: bool) -> Self {
        if collect {
            Self::Collect
        } else {
            Self::Discard
        }
    }
}

// [1, bstr(32), bstr(n)]: array, version, salt header, salt, payload header.
const TRACE_PREFIX: usize = 4 + 32 + 9;

fn validate_trace_prefix(bytes: &[u8], total: u64) -> Result<()> {
    if !bytes.starts_with(&[0x83, 1, 0x58, 32])
        || bytes.len() < 37
        || wvn_core::cbor::byte_string_encoded_len(&bytes[36..])?.checked_add(36) != Some(total)
    {
        return Err(CoreError::InvalidPack("malformed SaltedBytesBlob".into()));
    }
    Ok(())
}

impl BlobRead {
    fn finish(self, bytes: Option<Vec<u8>>, size: u64) -> Result<Option<Vec<u8>>> {
        if self == Self::SaltedTrace {
            if let Some(prefix) = bytes.as_deref() {
                validate_trace_prefix(prefix, size)?;
            }
        }
        Ok(if self == Self::Collect { bytes } else { None })
    }
}

/// Verify a `WholeBlob` (`<= 256 KiB`) or `ChunkManifest` + `FastCDCChunk` (`>= 262,145 B`) closure
/// retaining chunk metadata and one payload chunk at a time in discard or trace mode. Enforces
/// pinned normalized FastCDC boundaries and whole-blob digest equality whenever all chunks
/// are unredacted (`PS-WIRE-PACK-03`).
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
    mode: impl Into<BlobRead>,
) -> Result<(PackMemberSet, Option<Vec<u8>>)> {
    let mode = mode.into();
    let _ = BoundedSqlInt::new(size_bytes)?;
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
        let used = PackMemberSet::from([(blob_id.bytes().to_vec(), MemberKind::WholeBlob)]);
        return Ok((used, mode.finish(raw, size_bytes)?));
    }

    let verified = verify_chunked_blob(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        repr_id,
        Some((blob_id, size_bytes)),
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_already_redacted,
        mode,
    )?;
    Ok((verified.used, verified.bytes))
}

struct VerifiedChunkedBlob {
    manifest: ChunkManifest,
    used: PackMemberSet,
    complete: bool,
    bytes: Option<Vec<u8>>,
}

#[allow(clippy::too_many_arguments)]
fn verify_chunked_blob(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    repr_id: &Digest,
    expected: Option<(&Digest, u64)>,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
    mode: BlobRead,
) -> Result<VerifiedChunkedBlob> {
    let mut used = PackMemberSet::new();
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

    // The CAS decoder checks every declared width, including the minimum
    // non-final cut even when a later erasure prevents re-splitting.
    let manifest = ChunkManifest::from_cbor_bytes(&cm_raw)?;
    drop(cm_raw);
    let size_bytes = manifest.total_size_bytes;
    if manifest.whole_blob_id.alg() != repo_alg
        || expected.is_some_and(|(id, size)| id != &manifest.whole_blob_id || size != size_bytes)
    {
        return Err(CoreError::InvalidPack(
            "ChunkManifest blob ID or size mismatch".into(),
        ));
    }

    let mut hasher: Option<DigestHasher> = Some(DigestHasher::new(repo_alg));
    let mut splitter: Option<FastCdcSplitter> = Some(FastCdcSplitter::new());
    let mut actual_lens = Vec::with_capacity(manifest.chunks.len());
    let mut joined = (mode != BlobRead::Discard).then(Vec::new);
    for (cid, clen) in &manifest.chunks {
        let craw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            cid,
            MemberKind::FastCdcChunk,
            ordinal,
            visible_packs,
            allow_future_redaction,
            allow_already_redacted,
        )?;
        match craw {
            Some(bytes) => {
                if bytes.len() != *clen as usize {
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
                    let take = if mode == BlobRead::SaltedTrace {
                        bytes.len().min(TRACE_PREFIX - acc.len())
                    } else {
                        bytes.len()
                    };
                    acc.extend_from_slice(&bytes[..take]);
                }
            }
            None => {
                hasher = None;
                splitter = None;
                joined = None;
            }
        }
        used.insert((cid.bytes().to_vec(), MemberKind::FastCdcChunk));
    }
    let complete = hasher.is_some();
    if let (Some(h), Some(s)) = (hasher, splitter) {
        if h.finalize() != manifest.whole_blob_id {
            return Err(CoreError::InvalidPack(
                "ChunkManifest whole_blob_id disagrees with streamed chunk bytes".into(),
            ));
        }
        s.finish(&mut actual_lens);
        if !actual_lens
            .into_iter()
            .eq(manifest.chunks.iter().map(|(_, len)| *len as usize))
        {
            return Err(CoreError::protocol(
                "ERR_NON_CANONICAL_FASTCDC_CUTS",
                "ChunkManifest cuts disagree with pinned normalized FastCDC",
            ));
        }
    }
    Ok(VerifiedChunkedBlob {
        manifest,
        used,
        complete,
        bytes: mode.finish(joined, size_bytes)?,
    })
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
    mode: impl Into<BlobRead>,
) -> Result<ResolvedBlobClosure> {
    if dig.alg() != repo_alg {
        return Err(CoreError::InvalidPack(
            "blob/manifest HashAlg mismatch".into(),
        ));
    }
    let mode = mode.into();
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
        let verified = verify_chunked_blob(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            dig,
            None,
            ordinal,
            visible_packs,
            allow_future_redaction,
            false,
            mode,
        )?;
        let whole_id = verified.manifest.whole_blob_id;
        let used = verified.used;
        let full = verified.bytes;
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
    let size = raw.as_ref().map_or(0, |bytes| bytes.len() as u64);
    if size > WHOLE_BLOB_MAX_BYTES {
        return Err(CoreError::InvalidPack("WholeBlob exceeds 256 KiB".into()));
    }
    Ok((used, blob_ids, mode.finish(raw, size)?))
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
    verify_tree_closure_with_files(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        root_tree_id,
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_already_redacted,
        None,
    )
}

/// When publishing, verify every unique tree leaf directly against the
/// proposed delta result. Equal cardinality then rules out extra paths.
/// Other callers can materialize a snapshot during the same traversal.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_tree_closure_with_files(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    root_tree_id: &Digest,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    allow_already_redacted: bool,
    expected: Option<FlatFiles>,
) -> Result<VerifiedTreeClosure> {
    let checking = expected.is_some();
    let mut flat_files = expected.unwrap_or_default();
    let mismatch = || {
        CoreError::InvalidPack(
            "ApplyFileChanges(base_tree, file_changes) disagrees with RevisionHeader.tree_id"
                .into(),
        )
    };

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
        visit_leaf: &mut dyn FnMut(String, FlatEntry) -> Result<()>,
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
                    visit_leaf(
                        full_p,
                        FlatEntry::File(FlatFileInfo {
                            blob_id: bid,
                            repr_id: rid,
                            is_chunked: is_chk,
                            executable: exe,
                            size_bytes: sz,
                        }),
                    )?;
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
                    visit_leaf(full_p, FlatEntry::Symlink(tgt.to_vec()))?;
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
                        visit_leaf,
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
                    visit_leaf(full_p, FlatEntry::Submodule(gtag, goid))?;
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
                    visit_leaf(full_p, FlatEntry::Conflict(ent[1].clone()))?;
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

    let (files, total_dirs, _, has_conflicts, _) = walk(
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
        &mut |path, value| {
            if checking {
                if flat_files.get(&path) != Some(&value) {
                    return Err(mismatch());
                }
            } else {
                flat_files.insert(path, value);
            }
            Ok(())
        },
    )?;
    if files != flat_files.len() as u64 {
        return Err(mismatch());
    }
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

/// Check the cumulative budgets before passing an entire page to the fold.
#[derive(Default)]
struct ChangeBudget {
    rows: usize,
    bytes: usize,
}

impl ChangeBudget {
    fn charge(&mut self, rows: usize, bytes: usize) -> Result<()> {
        self.rows = self.rows.saturating_add(rows);
        self.bytes = self.bytes.saturating_add(bytes);
        if self.rows > MAX_TREE_EXPANDED_PATHS as usize
            || self.bytes > MAX_FILE_CHANGE_TOTAL_CBOR_BYTES
        {
            return Err(CoreError::protocol(
                "ERR_FILE_CHANGES_BYTE_LIMIT",
                "FileChangeSet exceeds 1,048,576 entries or 256 MiB admission cap",
            ));
        }
        Ok(())
    }
}

// ChangePlanner.wire: [1, page_idx, map]. Adding a row can widen the map header.
fn change_page_header(index: usize, count: usize) -> usize {
    2 + cbor_uint_len(index as u64) + cbor_uint_len(count as u64)
}

fn change_page_room(index: usize, count: usize, pair_bytes: usize) -> usize {
    if count >= MAX_CBOR_CONTAINER_LEN {
        return 0;
    }
    MAX_SCOPE_PAGE_CBOR_BYTES.saturating_sub(change_page_header(index, count + 1) + pair_bytes)
}

/// Plan the canonical paged representation from positive encoded key/value
/// pair widths in wire order. Each result is (row count, pair bytes), without
/// the page header. An empty change set uses the inline representation.
pub fn plan_file_change_pages(
    widths: impl IntoIterator<Item = usize>,
) -> Result<Vec<(usize, usize)>> {
    let mut budget = ChangeBudget::default();
    let mut pages = Vec::new();
    let (mut count, mut bytes) = (0, 0);
    for width in widths {
        budget.charge(1, width)?;
        if count > 0 && width > change_page_room(pages.len(), count, bytes) {
            pages.push((count, bytes));
            (count, bytes) = (0, 0);
        }
        if width == 0
            || (count == 0
                && (pages.len() >= MAX_FILE_CHANGE_PAGES
                    || width > change_page_room(pages.len(), 0, 0)))
        {
            return Err(CoreError::InvalidPack(
                "FileChange row cannot start a valid page".into(),
            ));
        }
        count += 1;
        bytes += width;
    }
    if count > 0 {
        pages.push((count, bytes));
    }
    Ok(pages)
}

/// Visit one canonical page at a time. Decoding already enforces order within
/// each map. Only its first row and final encoded key are needed across pages.
#[allow(clippy::too_many_arguments)]
fn visit_file_change_pages(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    fcset: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    mut visit: impl FnMut(&[(CborValue, CborValue)]) -> Result<()>,
) -> Result<()> {
    let [tag, data] = fcset.as_array()? else {
        return Err(CoreError::InvalidPack("malformed FileChangeSet".into()));
    };
    let mut budget = ChangeBudget::default();
    match tag.as_u64()? {
        0 => {
            let items = data.as_map()?;
            if items.len() > MAX_CBOR_CONTAINER_LEN {
                return Err(CoreError::InvalidPack(
                    "inline FileChangeSet exceeds 65,536 rows".into(),
                ));
            }
            for (key, value) in items {
                budget.charge(1, cbor_encode(key)?.len() + cbor_encode(value)?.len())?;
            }
            return visit(items);
        }
        1 => {}
        _ => return Err(CoreError::InvalidPack("unknown FileChangeSet tag".into())),
    }
    let page_digs = data.as_array()?;
    if !(1..=MAX_FILE_CHANGE_PAGES).contains(&page_digs.len()) {
        return Err(CoreError::InvalidPack(
            "FileChangeSet page count outside 1..=64".into(),
        ));
    }
    let mut previous: Option<(Vec<u8>, usize)> = None;
    for (index, digest) in page_digs.iter().enumerate() {
        let raw = resolve_member_checked(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            &Digest::from_cbor(digest)?,
            MemberKind::FileChangePage,
            ordinal,
            visible_packs,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing FileChangePage".into()))?;
        let size = raw.len();
        if size > MAX_SCOPE_PAGE_CBOR_BYTES {
            return Err(CoreError::InvalidPack(
                "FileChangePage exceeds 24 MiB".into(),
            ));
        }
        let page = cbor_decode(&raw)?;
        drop(raw);
        let fields = page.as_array()?;
        if fields.len() != 3 || fields[0].as_u64()? != 1 || fields[1].as_u64()? != index as u64 {
            return Err(CoreError::InvalidPack(
                "FileChangePage header or page_idx mismatch".into(),
            ));
        }
        let rows = fields[2].as_map()?;
        let Some((first_key, first_value)) = rows.first() else {
            return Err(CoreError::InvalidPack("empty FileChangePage".into()));
        };
        let pair_bytes = size - change_page_header(index, rows.len());
        budget.charge(rows.len(), pair_bytes)?;
        if let Some((last_key, room)) = previous.take() {
            let key = cbor_encode(first_key)?;
            if key <= last_key {
                return Err(CoreError::InvalidPack(
                    "FileChangePages keys not strictly ascending across pages".into(),
                ));
            }
            if key.len() <= room && cbor_encode(first_value)?.len() <= room - key.len() {
                return Err(CoreError::InvalidPack(
                    "non-greedy FileChangePage boundary".into(),
                ));
            }
        }
        previous = Some((
            cbor_encode(&rows[rows.len() - 1].0)?,
            change_page_room(index, rows.len(), pair_bytes),
        ));
        visit(rows)?;
    }
    Ok(())
}

/// Materialize a validated FileChangeSet for callers that need all rows.
pub fn decode_file_change_set(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    fcset: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
) -> Result<Vec<(String, CborValue)>> {
    let mut pairs = Vec::new();
    visit_file_change_pages(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        fcset,
        ordinal,
        visible_packs,
        |rows| {
            for (k, v) in rows {
                pairs.push((k.as_text()?.to_owned(), v.clone()));
            }
            Ok(())
        },
    )?;
    Ok(pairs)
}

/// Apply the encoded FileChangeSet to a private snapshot. Release each
/// decoded page before resolving the next one, even across a prefix edit.
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_file_change_set(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    base_flat: &FlatFiles,
    fcset: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    has_prior_leaf: impl Fn(&Digest, &str) -> bool,
) -> Result<(FlatFiles, BTreeSet<String>)> {
    let mut expected = base_flat.clone();
    let mut touched = BTreeSet::new();
    visit_file_change_pages(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        fcset,
        ordinal,
        visible_packs,
        |rows| {
            apply_file_change_rows(
                store,
                live_redacted,
                repo_id,
                repo_alg,
                &mut expected,
                &mut touched,
                rows.iter().map(|(key, value)| Ok((key.as_text()?, value))),
                ordinal,
                visible_packs,
                &has_prior_leaf,
            )
        },
    )?;
    Ok((expected, touched))
}

/// Apply already decoded FileChange pairs to a private snapshot.
#[allow(clippy::too_many_arguments)]
pub fn apply_file_changes<F>(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    base_flat: &FlatFiles,
    fc_pairs: &[(String, CborValue)],
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    has_prior_leaf: F,
) -> Result<(FlatFiles, BTreeSet<String>)>
where
    F: Fn(&Digest, &str) -> bool,
{
    let mut expected = base_flat.clone();
    let mut touched = BTreeSet::new();

    apply_file_change_rows(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        &mut expected,
        &mut touched,
        fc_pairs
            .iter()
            .map(|(path, value)| Ok((path.as_str(), value))),
        ordinal,
        visible_packs,
        &has_prior_leaf,
    )?;
    Ok((expected, touched))
}

#[allow(clippy::too_many_arguments)]
fn apply_file_change_rows<'a>(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    expected: &mut FlatFiles,
    touched: &mut BTreeSet<String>,
    rows: impl Iterator<Item = Result<(&'a str, &'a CborValue)>>,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    has_prior_leaf: impl Fn(&Digest, &str) -> bool,
) -> Result<()> {
    for row in rows {
        let (fpath, fchg_val) = row?;
        validate_repo_path(fpath)?;
        touched.insert(fpath.to_owned());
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
            .iter_from(&dir_pref)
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
                    fpath.to_owned(),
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
                expected.insert(fpath.to_owned(), FlatEntry::Symlink(tgt.to_vec()));
            }
            2 => {
                if fbody.len() != 1 {
                    return Err(CoreError::InvalidPack(
                        "FileChange::UpsertSubmodule invalid".into(),
                    ));
                }
                let (gtag, goid) = parse_git_oid(&fbody[0])?;
                expected.insert(fpath.to_owned(), FlatEntry::Submodule(gtag, goid));
            }
            3 => {
                expected.insert(fpath.to_owned(), FlatEntry::Conflict(fchg[1].clone()));
            }
            _ => {
                return Err(CoreError::InvalidPack(format!(
                    "unknown FileChange tag {ftag}"
                )));
            }
        }
    }

    Ok(())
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
    let manifest = pack_scope_manifest(sorted_entries, sorted_dirs, alg, |_, _| Ok(()))?;
    Ok(domain_digest(alg, domains::SCOPE, &manifest))
}

fn pack_scope_manifest(
    sorted_entries: &[(String, CborValue)],
    sorted_dirs: &[(Option<String>, Vec<String>)],
    alg: HashAlg,
    mut emit_page: impl FnMut(&Digest, &[u8]) -> Result<()>,
) -> Result<Vec<u8>> {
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
        emit_page(&pdig, &page_cbor)?;
        page_digests.push(pdig.to_cbor());
    }

    cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Bool(false),
        CborValue::Array(page_digests),
        CborValue::Uint(ne as u64),
        CborValue::Uint(nd as u64),
    ]))
}

/// Compute exact `ScopeDigest` for `cand_tree` under `cspec_obj` (`PS-WIRE-CHK-02`).
pub fn compute_scope_digest_for_tree(
    repo_alg: HashAlg,
    cand_tree: &Digest,
    flat_files: &FlatFiles,
    total_dirs: u64,
    cspec_obj: &CborValue,
) -> Result<Digest> {
    let cs = cspec_obj.as_array()?;
    if cs.len() != 11 {
        return Err(CoreError::InvalidPack("malformed CheckSpec".into()));
    }
    let raw = canonical_scope_manifest(
        repo_alg,
        cand_tree,
        flat_files,
        total_dirs,
        cs[3].as_bool()?,
        cs[8].as_array()?,
        |_, _| Ok(()),
    )?;
    Ok(domain_digest(repo_alg, domains::SCOPE, &raw))
}

/// Compute the manifest and visit one canonical page at a time. At settlement
/// the lease determines whether this is a whole-tree parity probe.
pub(crate) fn canonical_scope_manifest(
    repo_alg: HashAlg,
    cand_tree: &Digest,
    flat_files: &FlatFiles,
    total_dirs: u64,
    strict_in: bool,
    rules: &[CborValue],
    emit_page: impl FnMut(&Digest, &[u8]) -> Result<()>,
) -> Result<Vec<u8>> {
    if !strict_in {
        return cbor_encode(&CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Bool(true),
            CborValue::Array(vec![cand_tree.to_cbor()]),
            CborValue::Uint(flat_files.len() as u64),
            CborValue::Uint(total_dirs),
        ]));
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

    pack_scope_manifest(&selected, &sorted_dirs, repo_alg, emit_page)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_change_budget_observes_header_growth_and_exact_limits() {
        let cap = MAX_SCOPE_PAGE_CBOR_BYTES;
        // An array header, version, page number and map header precede the pairs.
        assert_eq!(change_page_room(0, 22, cap - 20), 16);
        assert_eq!(change_page_room(0, 23, cap - 20), 15);
        assert_eq!(change_page_room(24, 23, cap - 20), 14);
        assert_eq!(change_page_room(24, 255, cap - 20), 13);
        assert_eq!(change_page_room(24, 65_535, cap - 20), 11);
        assert_eq!(change_page_room(24, 65_536, 1), 0);
        for (extra_rows, extra_bytes) in [(1, 0), (0, 1)] {
            let mut budget = ChangeBudget::default();
            budget
                .charge(
                    MAX_TREE_EXPANDED_PATHS as usize,
                    MAX_FILE_CHANGE_TOTAL_CBOR_BYTES,
                )
                .unwrap();
            assert_eq!(
                budget.charge(extra_rows, extra_bytes).unwrap_err().code(),
                Some("ERR_FILE_CHANGES_BYTE_LIMIT")
            );
        }
    }

    #[test]
    fn trace_prefix_enforces_canonical_payload_length_without_retaining_payload() {
        for size in [0, 23, 24, 255, 256, 65_535, 65_536, 262_144] {
            let bytes = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Bytes(vec![0; 32]),
                CborValue::Bytes(vec![7; size]),
            ]))
            .unwrap();
            let prefix = &bytes[..bytes.len().min(TRACE_PREFIX)];
            let total = bytes.len() as u64;
            validate_trace_prefix(prefix, total).unwrap();
            assert!(validate_trace_prefix(prefix, total + 1).is_err());
            assert!(validate_trace_prefix(prefix, total - 1).is_err());
            assert!(validate_trace_prefix(&prefix[..36], total).is_err());
        }
        let mut nonminimal = vec![0x83, 1, 0x58, 32];
        nonminimal.extend([0; 32]);
        nonminimal.extend([0x58, 0]);
        assert!(validate_trace_prefix(&nonminimal, 38).is_err());
    }
}
