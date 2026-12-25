//! Sans-IO historical pack member store boundary (`MemberStore`) and Ring 0 content-closure
//! verification primitives (`PS-CORE-05`, `PS-WIRE-TREE-01..02`, `PS-WIRE-PACK-03`).

use std::collections::BTreeSet;

use wvn_cas::MemberKind;
use wvn_core::error::Result;

/// Parsed `.widx` `(member_id_bytes, MemberKind)` membership set for one pack.
pub type PackMemberSet = BTreeSet<(Vec<u8>, MemberKind)>;

/// Sans-IO historical pack member resolver injected into `JournalReplayState` for the complete
/// content-aware 2050 verification pass (`PS-CORE-05`).
pub trait MemberStore {
    /// Resolve `(repo_id, member_id, kind)` strictly at journal ordinal `ordinal` against
    /// `visible_pack_keys` (active packs at `ordinal` union any packs added by the entry).
    ///
    /// - Returns `Ok(Some(bytes))` when present in the cut and unredacted in surviving packs.
    /// - Returns `Ok(None)` ONLY when present in the cut at `ordinal`, `kind` is a redactable
    ///   `DataPack` kind (`WholeBlob`, `FastCdcChunk`, `RawDict0`), the digest was erased by a
    ///   `RedactContent` at ordinal `r > ordinal` (or `allow_already_redacted == true`), and
    ///   `allow_future_redaction == true`.
    /// - Returns `Err(...)` when missing from the historical cut or lost across retirement.
    #[allow(clippy::too_many_arguments)]
    fn resolve_member(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_pack_keys: &BTreeSet<String>,
        allow_future_redaction: bool,
        allow_already_redacted: bool,
    ) -> Result<Option<Vec<u8>>>;

    /// Check whether `(repo_id, member_id, kind)` exists in `visible_pack_keys` at `ordinal`
    /// without decoding member bytes.
    fn member_in_cut(
        &self,
        repo_id: &str,
        member_id: &[u8],
        kind: MemberKind,
        ordinal: u64,
        visible_pack_keys: &BTreeSet<String>,
    ) -> bool;

    /// Ordinal at which `(repo_id, member_id)` was redacted in this history, if any.
    fn redacted_at_ordinal(&self, repo_id: &str, member_id: &[u8]) -> Option<u64>;

    /// Parsed `.widx` `(member_id, MemberKind)` set for a surviving or `RetiredWidx`-archived pack.
    fn pack_member_set(
        &self,
        repo_id: &str,
        physical_key: &str,
    ) -> Result<Option<PackMemberSet>>;
}

/// Whether `kind` is a `DataPack` member kind eligible for `RedactContent` (`{3, 4, 5}`).
#[must_use]
pub const fn is_redactable_kind(kind: MemberKind) -> bool {
    matches!(
        kind,
        MemberKind::WholeBlob | MemberKind::FastCdcChunk | MemberKind::RawDict0
    )
}
