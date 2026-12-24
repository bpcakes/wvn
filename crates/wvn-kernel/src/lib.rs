//! `wvn-kernel`: Sans-IO Ring 0 Permanent Core state machines (`#![forbid(unsafe_code)]`, zero external crates).

pub mod footprint;
pub mod frame;
pub mod lease;
pub mod trace;
pub mod train;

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
pub use trace::{KernelTraceEvent, TraceKind, machines};
pub use train::{
    ChangeRecord, ChangeStatus, CoLandGroupSpec, CommitLandingItem, CredentialStatus,
    EnqueueParams, EnqueuedBy, MergeTrainState, QueueEntry, RepoCommitLanding, TreeFileVersion,
    coland_group_commit_preimage, coland_member_tag_preimage, compute_coland_group_commit,
    compute_coland_member_tag, has_evict_merge_conflict, retract_is_full_rollback,
};
