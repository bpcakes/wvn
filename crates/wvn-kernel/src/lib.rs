//! `wvn-kernel`: Sans-IO Ring 0 Permanent Core state machines (`#![forbid(unsafe_code)]`, zero external crates).

pub mod auth;
pub mod content;
pub mod evidence;
mod flat_files;
pub mod footprint;
pub mod frame;
pub mod lease;
pub mod policy;
pub mod replay;
pub mod toml10;
pub mod trace;
pub mod train;

pub use auth::{
    IdentityState, MAX_CMD_CBOR_BYTES, MAX_PATH_RULE_SET_LEN, MAX_TOKEN_CHAIN_LINKS,
    MAX_TOKEN_CLAIMS_CBOR_BYTES, MAX_TOKEN_REPO_COMMITS, OperationKind, ROLE_PERMS_APPROVE_LOG,
    ROLE_PERMS_LAND, ROLE_PERMS_MODULE, ROLE_PERMS_QUALIFY, ROLE_PERMS_QUEUE,
    ROLE_PERMS_RELEASE_AND_SEQ, ROLE_PERMS_SUBMIT, SelfRotationSubject, VerifiedAdminCommand,
    VerifiedCallerAuth, VerifiedTokenChain, allow_paths_attenuate, compute_logged_request_hash,
    compute_tok_repo_grant_commit, deny_paths_attenuate, leaf_token_has_verb,
    logged_request_preimage, operation_permission, parse_path_rule_set, path_rule_prefix,
    verify_caller_auth, verify_signed_admin_cmd, verify_token_chain,
};
pub use content::{MemberStore, PackCut, PackMemberSet, is_redactable_kind};
pub use footprint::{
    EntryFootprint, FootprintKey, TokenChainGrantLink, assert_frame_disjoint,
    delegated_caller_grant_reads, direct_caller_grant_reads, keys_conflict,
};
pub use frame::{
    BundleSlot, ClockChainState, FrameClockClass, FrameHeader, MAX_FRAME_HEADER_BYTES,
    MAX_LOG_ENTRY_TAG, SignedJournalFrame, body_digest, compute_disclosed_entry_commitments,
    compute_entries_root, entry_leaf, frame_digest_from_header_bytes, frame_signature_preimage,
    is_singleton_entry, parse_log_entry_envelope, scope_tag_global, scope_tag_repo,
    verify_projected_bundle_frame,
};
pub use lease::{ReadFreshness, ReadLeaseState};
pub use replay::{
    ChangeAuthorSet, JobAttemptRef, JournalPosition, JournalReplayState, ModuleEventKey,
    ReplayCheckpoint, ReplayDispatchedJob, ReplayReceipt, ReplayRelease, ReplayRequest,
    ReplayRevision, ReplaySettlement, ScopeQualKey, ScopeQualRecord, scan_bundle_frame_repo_seeds,
};
pub use trace::{KernelTraceEvent, TraceKind, machines};
pub use train::{
    ChangeRecord, ChangeStatus, CoLandGroupSpec, CommitLandingItem, CredentialStatus,
    EnqueueParams, EnqueuedBy, MergeTrainState, QueueEntry, RepoCommitLanding, TreeFileVersion,
    coland_group_commit_preimage, coland_member_tag_preimage, compute_coland_group_commit,
    compute_coland_member_tag, has_evict_merge_conflict, retract_is_full_rollback,
};
