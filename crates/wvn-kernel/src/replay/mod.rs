//! Sans-IO atomic two-pass Ring 0 journal replay (`apply_frame`, tags `0..=21`) with O(frame-size)
//! transactional rollback (`PS-MUT-00`, `PS-CORE-05`).

mod admin;
mod approval;
mod footprint_eval;
mod landing;
mod publication;
mod redaction;
mod release;
mod settlement;
mod undo;

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{CatalogedPackMeta, RedactedDigestEntry, RetiredPackRef};
use wvn_core::bounds::{BoundedSqlInt, PositiveSqlInt, WRITER_READ_LEASE_MS};
use wvn_core::cbor::{CborValue, decode as cbor_decode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier, Signature, VerifyingKey, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, RoleId, validate_segment_id};

use crate::auth::{IdentityState, MAX_CMD_CBOR_BYTES, ROLE_PERMS_QUEUE};
use crate::content::{FlatFiles, MemberStore, PackCut};
use crate::footprint::{FootprintKey, assert_frame_disjoint};
use crate::frame::{
    BundleSlot, ClockChainState, FrameClockClass, FrameEnvelope, FrameHeader, SignedJournalFrame,
    frame_digest_from_header_bytes, parse_log_entry_envelope, verify_projected_slots,
};
use crate::train::{
    CredentialStatus, MergeTrainState, RepoCommitLanding, retract_is_full_rollback,
};

use self::footprint_eval::derive_entry_footprint;
use self::landing::StagedRetract;
use self::undo::{UndoLog, UndoOp};

/// Cumulative author-lineage metadata tracked per `(repo_id, change_id)` for self-approval
/// prohibition and path-restricted delegated token ownership checks (`PS-MUT-PUB-01`, `PS-MUT-LAND-01`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ChangeAuthorSet {
    pub all_actors: BTreeSet<String>,
    pub all_sponsors: BTreeSet<String>,
    pub all_threads: BTreeSet<String>,
    pub all_token_ids: BTreeSet<[u8; 16]>,
    pub all_author_keys: BTreeSet<Digest>,
}

/// Active `QualifyScope` record binding the 3-cut runners and repository taint epoch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeQualRecord {
    pub repo_taint_at_qual: u64,
    pub signers: Vec<(Digest, String)>,
}

/// PS-MUT-GC-01. Only accepted publications and landings create demand.
/// Capping at each threshold keeps the meter independent of history length.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct SeedVolume {
    pub landings: u64,
    pub l0_bytes: u64,
}

impl SeedVolume {
    pub const THRESHOLD: Self = Self {
        landings: 100,
        l0_bytes: 64 << 20,
    };

    #[must_use]
    pub fn eligible(self) -> bool {
        self.landings >= Self::THRESHOLD.landings && self.l0_bytes >= Self::THRESHOLD.l0_bytes
    }

    fn add(&mut self, traffic: Self) {
        self.landings = self
            .landings
            .saturating_add(traffic.landings)
            .min(Self::THRESHOLD.landings);
        self.l0_bytes = self
            .l0_bytes
            .saturating_add(traffic.l0_bytes)
            .min(Self::THRESHOLD.l0_bytes);
    }
}

/// Lightweight O(frame-size) pack-key overlay tracking packs added or retired within the
/// currently executing frame so every entry views the exact pre-frame active pack cut without
/// cloning `active_packs` per frame.
#[derive(Debug, Default)]
pub(super) struct FramePackOverlay {
    pub added_by_repo: BTreeMap<String, BTreeSet<String>>,
    pub retired_by_repo: BTreeMap<String, BTreeSet<String>>,
    pub multiple_rewrites: BTreeSet<String>,
    // Eligibility uses the frozen pre-frame meter. Discard these deltas
    // on any rejection, including a failure in a later sibling.
    traffic: BTreeMap<String, SeedVolume>,
    seeds: BTreeSet<String>,
}

/// Ring 0 Revision metadata indexed during journal replay.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRevision {
    pub change_id: String,
    pub revision_id: Digest,
    pub base_revision: Option<Digest>,
    pub base_tree: Option<Digest>,
    pub parent_revisions: Vec<Digest>,
    pub tree_id: Digest,
    pub flat_files: FlatFiles,
    pub intent_id: Digest,
    pub description_blob: Option<Digest>,
    pub origin: u8,
    pub has_conflicts: bool,
    pub total_dirs: u64,
    pub actor_id: String,
    pub sponsor_id: String,
    pub thread_id: String,
    pub created_at_ms: u64,
    pub published_ordinal: u64,
}

/// Ring 0 dispatched job state indexed during journal replay (`tag = 13`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayDispatchedJob {
    pub ordinal: u64,
    pub clock_ms: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub request_hash: Digest,
    pub origin_cbor: CborValue,
    pub lease_inputs_cbor: Vec<CborValue>,
    pub external_op_id: Option<Digest>,
    pub terminal_kind: Option<u8>,
}

/// Ring 0 settlement metadata indexed during journal replay (`tag = 14`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaySettlement {
    pub ordinal: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub job_kind: u8,
    pub job_key: String,
    pub terminal_kind: u8,
    pub receipt_id: Option<Digest>,
    /// Decoded `SettlementPayload` when verified with a `MemberStore`.
    pub payload_cbor: Option<CborValue>,
    /// Decoded `CheckSpec` when verified with a `MemberStore`.
    pub check_spec_cbor: Option<CborValue>,
}

/// Ring 0 receipt metadata indexed during journal replay (`tag = 14`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayReceipt {
    pub ordinal: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub job_kind: u8,
    pub job_key: String,
    pub settlement_id: Digest,
    /// Decoded 23-field `ReceiptPayload` when verified with a `MemberStore`.
    pub payload_cbor: Option<CborValue>,
    /// Decoded 11-field `CheckSpec` when verified with a `MemberStore`.
    pub check_spec_cbor: Option<CborValue>,
    /// Artifact/log blob digests referenced by this receipt (for redaction invalidation).
    pub artifact_blob_ids: BTreeSet<Vec<u8>>,
}

/// Ring 0 release state indexed during journal replay (`tag = 18`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRelease {
    pub release_id: FixedUlid,
    pub track: String,
    pub revision_id: Digest,
    pub tree_id: Digest,
    pub policy_digest: Digest,
    pub build_receipt_id: Digest,
    pub required_release_checks: Vec<String>,
    /// `0 = PendingChecks`, `1 = Verified`, `2 = FailedChecks`.
    pub status: u8,
}

/// `(job_kind, job_key, attempt_id)` reference for ExternalEffect attempt tracking.
pub type JobAttemptRef = (u8, String, u64);

/// `(repo_id, change_id, target_branch, canonical_signed_approval_cbor)` key for logged approvals.
pub type ApprovalEnvelopeKey = (String, String, String, Vec<u8>);

/// `(repo_id, check_id, check_spec_digest, platform, assurance)` scope qualification key.
pub type ScopeQualKey = (String, String, Digest, String, u8);

/// Location of a committed entry. Slot numbers include withheld bundle slots.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct JournalPosition {
    pub ordinal: u64,
    pub slot: u16,
}

/// A matching retry can recover the original result from this entry. Sequence
/// requests omit the allocated number from their request hash, so save it too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRequest {
    pub req_hash: Digest,
    pub position: JournalPosition,
    pub issued_sequence: Option<u64>,
}

/// Checkpoint metadata recorded by the journal. The checkpoint file still
/// needs to be verified against these commitments before use.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayCheckpoint {
    pub position: JournalPosition,
    pub tip_frame_digest: Digest,
    pub compressed_digest: Digest,
    pub uncompressed_digest: Digest,
    pub created_at_ms: u64,
}

/// Index key for a module's event stream (scope, namespace, event key).
pub type ModuleEventKey = (Option<String>, String, String);

/// Keys touched by a successful frame in the writer's materialized indexes.
/// Values are always read from the final verified state, including removals.
#[derive(Debug, Default)]
pub struct FrameChanges {
    pub requests: BTreeSet<(Option<String>, String, String)>,
    pub packs: BTreeSet<(String, String)>,
    pub branches: BTreeSet<(String, String)>,
    pub redacted_from: Option<usize>,
}

/// Complete Sans-IO Ring 0 transactional journal replay state supporting atomic two-pass
/// `apply_frame` across all 22 log entry tags (`0..=21`) and full or filtered `WVNBNDL1` streams.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct JournalReplayState {
    pub genesis_anchor: Option<Digest>,
    pub identity: IdentityState,
    pub train: MergeTrainState,
    pub clock: Option<ClockChainState>,
    pub cur_epoch: u64,
    pub epoch_owner: BTreeMap<u64, String>,
    pub repos: BTreeSet<String>,
    pub repo_hash_algs: BTreeMap<String, HashAlg>,
    pub repo_seeds: BTreeMap<String, [u8; 32]>,
    pub frame_digests: Vec<Digest>,
    pub idem_table: BTreeMap<(Option<String>, String, String), ReplayRequest>,
    /// Count of frames with at least one disclosed pack catalog mutation.
    pub storage_epoch: BoundedSqlInt,
    /// Latest publication per covered log length.
    pub checkpoints_catalog: BTreeMap<u64, ReplayCheckpoint>,
    /// Positions preserve event order without copying opaque payloads into RAM.
    pub module_events: BTreeMap<ModuleEventKey, Vec<JournalPosition>>,
    pub active_packs: BTreeMap<String, BTreeMap<String, CatalogedPackMeta>>,
    /// Absent means zero, including immediately after a seed.
    pub seed_volumes: BTreeMap<String, SeedVolume>,
    pub seen_pack_ulids: BTreeSet<String>,
    pub retired_refs: Vec<RetiredPackRef>,
    /// `physical_key -> ordinal` at which the pack was retired via `RedactContent` or `ConsolidatePacks`.
    pub retired_at_ordinal: BTreeMap<String, u64>,
    pub redacted_log: Vec<RedactedDigestEntry>,
    pub live_redacted_by_repo: BTreeMap<String, BTreeSet<Vec<u8>>>,
    pub repo_taint_epoch: BTreeMap<String, u64>,
    pub scope_taint_gen: BTreeMap<(String, Vec<u8>), u64>,
    pub branch_tips: BTreeMap<(String, String), Digest>,
    pub branch_policies: BTreeMap<(String, String), Digest>,
    pub repo_primary_branch: BTreeMap<String, String>,
    pub revisions: BTreeMap<(String, Digest), ReplayRevision>,
    pub dispatched_jobs: BTreeMap<(String, u8, String, u64), ReplayDispatchedJob>,
    pub external_op_attempts: BTreeMap<(String, Vec<u8>), Vec<JobAttemptRef>>,
    pub linked_external_ops_by_repo: BTreeMap<String, BTreeSet<Vec<u8>>>,
    pub settled_attempts: BTreeSet<(String, u8, String, u64)>,
    pub settlements: BTreeMap<(String, Digest), ReplaySettlement>,
    pub receipts: BTreeMap<(String, Digest), ReplayReceipt>,
    pub scope_quals: BTreeMap<ScopeQualKey, ScopeQualRecord>,
    /// Cumulative author sets per `(repo_id, change_id)` across all non-autonomous revisions.
    pub change_authors: BTreeMap<(String, String), ChangeAuthorSet>,
    /// Logged `ApproveRevision` (`tag = 12`) canonical envelopes `(repo, chg, branch, cbor) -> (ord, clock_ms)`.
    pub logged_approval_envelopes: BTreeMap<ApprovalEnvelopeKey, (u64, u64)>,
    pub releases: BTreeMap<(String, String), ReplayRelease>,
    pub sequences: BTreeMap<(String, String), u64>,
    pub irreversible_states: BTreeMap<(String, Option<String>, u8, String), Digest>,
    pub seen_landing_group_ord: BTreeMap<FixedUlid, u64>,
    pub seen_release_ids: BTreeSet<String>,
    pub all_landed_in_repo: BTreeMap<String, BTreeSet<Digest>>,
    /// `(repo_id, settlement_or_receipt_digest) -> (runner_id, runner_key_id)` for `PS-MUT-00`
    /// evidence runner dependency footprints (`JobAccess.origins`).
    pub evidence_signers: BTreeMap<(String, Digest), (String, Digest)>,
    /// Active qualification footprint dependencies (`JobAccess.qualifications`).
    pub scope_qual_footprints: BTreeMap<ScopeQualKey, (FootprintKey, Vec<FootprintKey>)>,
    /// `CallerGrantReads` saved at `Enqueue` for `(repo_id, branch, change_id)` so `WriterAutonomous`
    /// `CommitLanding` reads the exact credentials authorizing that queue entry (`QueueKeys.project`).
    pub queue_caller_reads: BTreeMap<(String, String, String), Vec<FootprintKey>>,
}

impl JournalReplayState {
    #[must_use]
    pub fn new(genesis_anchor: Option<Digest>) -> Self {
        Self {
            genesis_anchor,
            cur_epoch: 1,
            ..Self::default()
        }
    }

    /// Number of frames applied (`0` before genesis).
    #[must_use]
    pub fn journal_len(&self) -> u64 {
        self.frame_digests.len() as u64
    }

    #[must_use]
    pub fn tip_frame_digest(&self) -> Option<&Digest> {
        self.frame_digests.last()
    }

    /// Active pack metadata sorted strictly ascending by `physical_key`, optionally filtered to one repo.
    #[must_use]
    pub fn active_pack_metas(&self, filter_repo: Option<&str>) -> Vec<CatalogedPackMeta> {
        let mut out = Vec::new();
        for (repo, pmap) in &self.active_packs {
            if filter_repo.is_some_and(|r| r != repo) {
                continue;
            }
            out.extend(pmap.values().cloned());
        }
        out.sort_by(|a, b| a.physical_key.cmp(&b.physical_key));
        out
    }

    /// Redacted digest log entries in chronological append order, optionally filtered to one repo.
    #[must_use]
    pub fn redacted_entries(&self, filter_repo: Option<&str>) -> Vec<RedactedDigestEntry> {
        self.redacted_log
            .iter()
            .filter(|r| filter_repo.is_none_or(|t| r.repo_id.as_str() == t))
            .cloned()
            .collect()
    }

    /// Retired pack references in chronological append order, optionally filtered to one repo.
    #[must_use]
    pub fn retired_pack_refs(&self, filter_repo: Option<&str>) -> Vec<RetiredPackRef> {
        self.retired_refs
            .iter()
            .filter(|r| filter_repo.is_none_or(|t| r.repo_id.as_str() == t))
            .cloned()
            .collect()
    }

    /// Construct a proposed successor header using the original Merkle slots,
    /// including seeds introduced by CreateRepository in this batch. The caller
    /// must still sign and replay the whole candidate before publication.
    pub fn propose_header(
        &self,
        node: wvn_core::SegmentId,
        clock: BoundedSqlInt,
        entries: &[CborValue],
    ) -> Result<FrameHeader> {
        use crate::frame::{compute_disclosed_entry_commitments, compute_entries_root};
        use wvn_core::bounds::MAX_LOG_FRAME_ENTRIES;
        if !(1..=MAX_LOG_FRAME_ENTRIES).contains(&entries.len()) {
            return Err(CoreError::InvalidFrame(
                "invalid proposed entry count".into(),
            ));
        }
        let tip = self.tip_frame_digest().ok_or_else(|| {
            CoreError::InvalidFrame("proposal requires a verified genesis".into())
        })?;
        let epoch = PositiveSqlInt::new(self.cur_epoch)?;
        let claim = parse_log_entry_envelope(&entries[0])?.1 == 1;
        if claim {
            if entries.len() != 1 {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch must be a singleton".into(),
                ));
            }
        } else if self.epoch_owner.get(&self.cur_epoch).map(String::as_str) != Some(node.as_str()) {
            return Err(CoreError::protocol(
                "ERR_WRITER_FENCED",
                "not the active epoch owner",
            ));
        }
        let mut seeds = BTreeMap::new();
        collect_frame_seeds(entries, &mut seeds, |repo| {
            self.repo_seeds.get(repo).copied()
        })?;
        let ordinal = self.journal_len();
        let alg = tip.alg();
        let leaves = entries
            .iter()
            .enumerate()
            .map(|(i, entry)| {
                compute_disclosed_entry_commitments(alg, ordinal, i as u16, entry, &seeds)
                    .map(|p| p.2)
            })
            .collect::<Result<Vec<_>>>()?;
        let header = FrameHeader {
            ordinal: BoundedSqlInt::new(ordinal)?,
            prev_frame_digest: Some(tip.clone()),
            writer_epoch: if claim { epoch.checked_succ()? } else { epoch },
            writer_node_id: node,
            journal_clock_ms: clock,
            entry_count: entries.len() as u16,
            entries_root: compute_entries_root(alg, &leaves)?,
        };
        header.validate()?;
        Ok(header)
    }

    /// Determine the clock limits for a full local proposal. Signed authority
    /// is still validated when the frame is applied.
    pub fn proposal_clock_class(&self, entries: &[CborValue]) -> Result<FrameClockClass> {
        let claim = entries.len() == 1 && parse_log_entry_envelope(&entries[0])?.1 == 1;
        classify_frame_clock(&self.identity, entries, 0, claim)
    }

    /// Apply one raw on-disk `SignedJournalFrame` (`journal/<ordinal>.cbor`) atomically (Pass 1 structural fold).
    pub fn apply_on_disk_frame(
        &mut self,
        raw_cbor: &[u8],
        verifier: &dyn PqcVerifier,
    ) -> Result<Digest> {
        self.apply_on_disk_frame_with_store(raw_cbor, verifier, None)
    }

    /// Apply one raw on-disk `SignedJournalFrame` (`journal/<ordinal>.cbor`) atomically, running
    /// full content-aware `PS-CORE-05` verification whenever `members` is `Some(...)`.
    pub fn apply_on_disk_frame_with_store(
        &mut self,
        raw_cbor: &[u8],
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<Digest> {
        self.apply_on_disk_frame_tracking(raw_cbor, verifier, members, None)
    }

    /// As in [Self::apply_on_disk_frame_with_store], optionally collecting
    /// projection changes from the same atomic transaction on success.
    pub fn apply_on_disk_frame_tracking(
        &mut self,
        raw_cbor: &[u8],
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
        changes: Option<&mut FrameChanges>,
    ) -> Result<Digest> {
        let frame = SignedJournalFrame::decode_on_disk(raw_cbor)?;
        let mut seeds = BTreeMap::new();
        collect_frame_seeds(&frame.entries, &mut seeds, |repo| {
            self.repo_seeds.get(repo).copied()
        })?;
        frame.verify_root_and_budget(&seeds)?;
        self.apply_verified_frame(
            &frame.header_cbor,
            &frame.header,
            &frame.writer_key_id,
            &frame.writer_sig,
            &frame.entries,
            None,
            0,
            None,
            verifier,
            members,
            changes,
        )
    }

    /// Apply one streamed `WVNBNDL1` projected bundle frame atomically (Pass 1 structural fold).
    pub fn apply_bundle_frame(
        &mut self,
        raw_cbor: &[u8],
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<Digest> {
        self.apply_bundle_frame_with_store(raw_cbor, filter_repo, verifier, None)
    }

    /// Apply one streamed `WVNBNDL1` projected bundle frame atomically, running full content-aware
    /// `PS-CORE-05` verification whenever `members` is `Some(...)`.
    pub fn apply_bundle_frame_with_store(
        &mut self,
        raw_cbor: &[u8],
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<Digest> {
        self.apply_bundle_frame_with_seeds_and_store(raw_cbor, filter_repo, None, verifier, members)
    }

    /// Apply one streamed `WVNBNDL1` projected bundle frame atomically using optional pre-scanned
    /// repository seeds for withheld-slot non-omission proofs (required when a target repository is
    /// created after earlier repositories' withheld frames, `PS-WIRE-REL-01`).
    pub fn apply_bundle_frame_with_seeds_and_store(
        &mut self,
        raw_cbor: &[u8],
        filter_repo: Option<&str>,
        pre_scanned_seeds: Option<&BTreeMap<String, [u8; 32]>>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<Digest> {
        let (frame, raw_slots) = FrameEnvelope::decode(raw_cbor)?;
        // Existing seeds take precedence over a pre-scan. A withheld-only
        // frame still needs the target seed for the non-omission check.
        let lookup = |repo: &str| {
            self.repo_seeds
                .get(repo)
                .or_else(|| pre_scanned_seeds.and_then(|m| m.get(repo)))
                .copied()
        };
        let mut seeds = BTreeMap::new();
        if let Some(repo) = filter_repo {
            if let Some(seed) = lookup(repo) {
                seeds.insert(repo.to_owned(), seed);
            }
        }
        collect_frame_seeds(disclosed_entries(&raw_slots)?, &mut seeds, lookup)?;
        let slots = verify_projected_slots(&frame, raw_slots, filter_repo, &seeds)?;
        let mut disclosed = Vec::new();
        let mut withheld_count = 0usize;
        let mut positions = Vec::with_capacity(slots.len());
        for (index, slot) in slots.into_iter().enumerate() {
            match slot {
                BundleSlot::Disclosed(e) => {
                    positions.push(index as u16);
                    disclosed.push(e);
                }
                BundleSlot::Withheld { .. } => withheld_count += 1,
            }
        }
        self.apply_verified_frame(
            &frame.header_cbor,
            &frame.header,
            &frame.writer_key_id,
            &frame.writer_sig,
            &disclosed,
            Some(&positions),
            withheld_count,
            filter_repo,
            verifier,
            members,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_verified_frame(
        &mut self,
        header_cbor: &[u8],
        header: &FrameHeader,
        writer_key_id: &Digest,
        writer_sig: &Signature,
        disclosed_entries: &[CborValue],
        positions: Option<&[u16]>,
        withheld_count: usize,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
        changes: Option<&mut FrameChanges>,
    ) -> Result<Digest> {
        let ord = self.frame_digests.len() as u64;
        if header.ordinal.get() != ord {
            return Err(CoreError::InvalidFrame(format!(
                "frame ordinal {} != expected {ord}",
                header.ordinal.get()
            )));
        }
        let fdig = frame_digest_from_header_bytes(header.frame_alg(), header_cbor);

        // ====================================================================
        // Genesis Frame (ordinal == 0)
        // ====================================================================
        if ord == 0 {
            let digest = self.apply_genesis_frame(
                header_cbor,
                header,
                writer_key_id,
                writer_sig,
                disclosed_entries,
                withheld_count,
                fdig,
                verifier,
            )?;
            if let Some(changes) = changes {
                *changes = FrameChanges::default();
            }
            return Ok(digest);
        }

        // ====================================================================
        // Pass 1: Read-Only Frozen Pre-Frame Validation (ZERO State Clones!)
        // ====================================================================
        let prev_dig = self
            .frame_digests
            .last()
            .ok_or_else(|| CoreError::InvalidFrame("missing previous frame digest".into()))?;
        if header.prev_frame_digest.as_ref() != Some(prev_dig) {
            return Err(CoreError::InvalidFrame(
                "prev_frame_digest chain break".into(),
            ));
        }

        let is_claim =
            disclosed_entries.len() == 1 && parse_log_entry_envelope(&disclosed_entries[0])?.1 == 1;
        let clock_class =
            classify_frame_clock(&self.identity, disclosed_entries, withheld_count, is_claim)?;

        let mut next_clock = self
            .clock
            .ok_or_else(|| CoreError::InvalidFrame("missing ClockChainState".into()))?;
        next_clock.validate_and_advance(header.journal_clock_ms, clock_class, withheld_count)?;

        let h_ep = header.writer_epoch.get();
        let h_clock = header.journal_clock_ms.get();
        let h_node = header.writer_node_id.as_str();

        let claim_new_epoch: Option<(u64, String)> = if is_claim {
            if withheld_count != 0 || header.entry_count != 1 {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch must be a global singleton frame".into(),
                ));
            }
            let (scope, _, body_val) = parse_log_entry_envelope(&disclosed_entries[0])?;
            if scope.is_some() {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch must have scope_repo == null".into(),
                ));
            }
            let body = body_val.as_array()?;
            if body.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch expects 3 fields".into(),
                ));
            }
            let new_ep = PositiveSqlInt::new(body[0].as_u64()?)?.get();
            let new_node = body[1].as_text()?;
            validate_segment_id(new_node)?;
            let reason = body[2].as_text()?;
            if !(1..=512).contains(&reason.len()) {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch reason must be 1..=512 UTF-8 bytes".into(),
                ));
            }
            let prev_clock = self.clock.expect("ord > 0").prev_clock_ms.get();
            if new_ep != self.cur_epoch + 1
                || h_ep != new_ep
                || h_node != new_node
                || h_clock < prev_clock.saturating_add(WRITER_READ_LEASE_MS)
            {
                return Err(CoreError::InvalidFrame(
                    "ClaimWriterEpoch epoch/node/10s-lease-fence violation".into(),
                ));
            }
            Some((new_ep, new_node.to_owned()))
        } else {
            let expected_owner = self.epoch_owner.get(&self.cur_epoch).map(String::as_str);
            if h_ep != self.cur_epoch || Some(h_node) != expected_owner {
                return Err(CoreError::InvalidFrame(
                    "writer_epoch or writer_node_id disagrees with active epoch owner".into(),
                ));
            }
            None
        };

        let owner_node = match &claim_new_epoch {
            Some((_, n)) => n.as_str(),
            None => self
                .epoch_owner
                .get(&self.cur_epoch)
                .map(String::as_str)
                .ok_or_else(|| CoreError::InvalidFrame("missing epoch_owner".into()))?,
        };
        let active_keys = self.identity.active_node_keys(owner_node);
        let writer_vk = active_keys.get(writer_key_id).ok_or_else(|| {
            CoreError::InvalidSignature(format!(
                "writer_key_id {} not active on WriterNode {owner_node:?}",
                writer_key_id.to_hex()
            ))
        })?;
        verifier.verify(writer_vk, domains::JFRAME_SIG, header_cbor, writer_sig)?;

        // Derive intra-frame footprints strictly from frozen pre-frame state (`self`) and assert
        // pairwise non-interference (`PS-MUT-00`).
        let mut footprints = Vec::with_capacity(disclosed_entries.len());
        for entry in disclosed_entries {
            footprints.push(derive_entry_footprint(self, entry, h_node)?);
        }
        assert_frame_disjoint(&footprints)?;

        // ====================================================================
        // Pass 2: Transactional Execution via O(frame-size) UndoLog
        // ====================================================================
        let mut undo = UndoLog::new();
        let res = self.execute_frame_pass2(
            &mut undo,
            next_clock,
            claim_new_epoch,
            disclosed_entries,
            positions,
            ord,
            h_ep,
            h_clock,
            h_node,
            withheld_count,
            filter_repo,
            verifier,
            members,
        );
        match res {
            Ok(()) => {
                if let Some(changes) = changes {
                    *changes = undo.projection_changes();
                }
                self.frame_digests.push(fdig.clone());
                Ok(fdig)
            }
            Err(err) => {
                undo.rollback(self);
                Err(err)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_genesis_frame(
        &mut self,
        header_cbor: &[u8],
        header: &FrameHeader,
        writer_key_id: &Digest,
        writer_sig: &Signature,
        disclosed_entries: &[CborValue],
        withheld_count: usize,
        fdig: Digest,
        verifier: &dyn PqcVerifier,
    ) -> Result<Digest> {
        if let Some(ref anchor) = self.genesis_anchor {
            if &fdig != anchor {
                return Err(CoreError::InvalidFrame(
                    "genesis frame digest disagrees with trusted genesis_anchor".into(),
                ));
            }
        }
        if header.prev_frame_digest.is_some()
            || header.writer_epoch.get() != 1
            || withheld_count != 0
            || disclosed_entries.len() != 1
        {
            return Err(CoreError::InvalidFrame(
                "invalid GenesisBootstrap frame envelope".into(),
            ));
        }
        let (scope, tag, body_val) = parse_log_entry_envelope(&disclosed_entries[0])?;
        if scope.is_some() || tag != 0 {
            return Err(CoreError::InvalidFrame(
                "ordinal 0 must be global GenesisBootstrap (tag 0)".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 10 {
            return Err(CoreError::InvalidFrame(
                "GenesisBootstrap body must have 10 fields".into(),
            ));
        }
        let root_pid = body[0].as_text()?;
        validate_segment_id(root_pid)?;
        let root_kind = u8::try_from(body[1].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid root_kind".into()))?;
        if root_kind > 1 {
            return Err(CoreError::InvalidFrame(
                "GenesisBootstrap root_kind must be 0 (Human) or 1 (Fleet)".into(),
            ));
        }
        let root_kid = Digest::from_cbor(&body[2])?;
        let root_vk = VerifyingKey::from_cbor(&body[3])?;
        let iss_id = body[4].as_text()?;
        validate_segment_id(iss_id)?;
        let iss_kid = Digest::from_cbor(&body[5])?;
        let iss_vk = VerifyingKey::from_cbor(&body[6])?;
        let init_node = body[7].as_text()?;
        validate_segment_id(init_node)?;
        let init_nkid = Digest::from_cbor(&body[8])?;
        let init_nvk = VerifyingKey::from_cbor(&body[9])?;

        if header.writer_node_id.as_str() != init_node || writer_key_id != &init_nkid {
            return Err(CoreError::InvalidFrame(
                "genesis writer_node_id or writer_key_id mismatch".into(),
            ));
        }

        let mut undo = UndoLog::new();
        undo.snapshot_identity_once(self);
        undo.push(UndoOp::RestoreCurEpoch(self.cur_epoch));
        undo.push(UndoOp::EpochOwner(1, self.epoch_owner.get(&1).cloned()));
        undo.push(UndoOp::RestoreClock(self.clock));

        let res = (|| -> Result<()> {
            self.identity.register_key(&root_kid, root_vk)?;
            self.identity.register_key(&iss_kid, iss_vk)?;
            self.identity.register_key(&init_nkid, init_nvk.clone())?;
            for gid in [root_pid, iss_id, init_node] {
                if !self.identity.seen_global_ids.insert(gid.to_owned()) {
                    return Err(CoreError::InvalidFrame(format!(
                        "duplicate GenesisBootstrap global identity {gid:?}"
                    )));
                }
            }
            self.identity
                .principal_keys
                .entry(root_pid.to_owned())
                .or_default()
                .insert(root_kid);
            self.identity
                .principal_kind
                .insert(root_pid.to_owned(), root_kind);
            self.identity
                .principal_sponsor
                .insert(root_pid.to_owned(), root_pid.to_owned());
            self.identity
                .roles
                .entry((None, root_pid.to_owned()))
                .or_default()
                .insert(RoleId::GlobalAdmin as u8);
            self.identity
                .issuer_keys
                .entry(iss_id.to_owned())
                .or_default()
                .insert(iss_kid);
            self.identity
                .node_keys
                .entry(init_node.to_owned())
                .or_default()
                .insert(init_nkid);
            self.cur_epoch = 1;
            self.epoch_owner.insert(1, init_node.to_owned());

            verifier.verify(&init_nvk, domains::JFRAME_SIG, header_cbor, writer_sig)?;
            self.clock = Some(ClockChainState::from_genesis(header.journal_clock_ms));
            Ok(())
        })();

        match res {
            Ok(()) => {
                self.frame_digests.push(fdig.clone());
                Ok(fdig)
            }
            Err(err) => {
                undo.rollback(self);
                Err(err)
            }
        }
    }

    pub(super) fn pre_frame_pack_cut<'a>(
        &'a self,
        repo: &str,
        overlay: &'a FramePackOverlay,
        own_added: &'a [String],
    ) -> PackCut<'a> {
        PackCut::new(
            self.active_packs.get(repo),
            overlay.added_by_repo.get(repo),
            overlay.retired_by_repo.get(repo),
            own_added,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_frame_pass2(
        &mut self,
        undo: &mut UndoLog,
        next_clock: ClockChainState,
        claim_new_epoch: Option<(u64, String)>,
        disclosed_entries: &[CborValue],
        positions: Option<&[u16]>,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        withheld_count: usize,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<()> {
        undo.push(UndoOp::RestoreClock(self.clock));
        self.clock = Some(next_clock);
        if let Some((new_ep, new_node)) = claim_new_epoch {
            undo.push(UndoOp::RestoreCurEpoch(self.cur_epoch));
            undo.push(UndoOp::EpochOwner(
                new_ep,
                self.epoch_owner.get(&new_ep).cloned(),
            ));
            self.cur_epoch = new_ep;
            self.epoch_owner.insert(new_ep, new_node);
        }

        let mut staged_landings: BTreeMap<FixedUlid, Vec<RepoCommitLanding>> = BTreeMap::new();
        let mut staged_retracts: BTreeMap<FixedUlid, Vec<StagedRetract>> = BTreeMap::new();
        let mut frame_lg_repos: BTreeMap<FixedUlid, BTreeSet<String>> = BTreeMap::new();
        let mut frame_landed_by_lg: BTreeMap<FixedUlid, BTreeMap<(String, String), CborValue>> =
            BTreeMap::new();
        for entry in disclosed_entries {
            if let Ok((Some(sr), 17, body_v)) = parse_log_entry_envelope(entry) {
                if let Ok(ba) = body_v.as_array() {
                    if ba.len() == 7 {
                        if let (Ok(lg), Ok(wa)) =
                            (ba[0].as_text().and_then(FixedUlid::parse), ba[1].as_array())
                        {
                            if wa.len() == 12 {
                                if let Ok(br) = wa[1].as_text() {
                                    frame_landed_by_lg
                                        .entry(lg)
                                        .or_default()
                                        .insert((sr.to_owned(), br.to_owned()), ba[1].clone());
                                }
                            }
                        }
                    }
                }
            }
        }
        let retired_start = self.retired_refs.len();
        let mut frame_packs = FramePackOverlay::default();
        // Keep the revision index frozen for all readers, including parent, base
        // and CopyInfo lookups. A failed frame simply drops its pending revisions.
        let mut pending_revisions = BTreeMap::new();
        let mut checkpoints = Vec::new();
        let mut events = Vec::new();

        for (index, entry) in disclosed_entries.iter().enumerate() {
            undo.position = JournalPosition {
                ordinal: ord,
                slot: positions.map_or(index as u16, |slots| slots[index]),
            };
            let (scope_repo, tag, body_val) = parse_log_entry_envelope(entry)?;
            match tag {
                0 => {
                    return Err(CoreError::InvalidFrame(
                        "GenesisBootstrap (tag 0) forbidden after ordinal 0".into(),
                    ));
                }
                1 => { /* already applied above */ }
                2 => self.apply_create_repo(undo, scope_repo, body_val, h_ep, h_clock, verifier)?,
                3 => self
                    .apply_enroll_principal(undo, scope_repo, body_val, h_ep, h_clock, verifier)?,
                4 => self.apply_rotate_key(undo, scope_repo, body_val, h_ep, h_clock, verifier)?,
                5 => self.apply_enroll_issuer_or_node(
                    undo, scope_repo, body_val, h_ep, h_clock, verifier,
                )?,
                6 => {
                    self.apply_enroll_runner(undo, scope_repo, body_val, h_ep, h_clock, verifier)?
                }
                7 => self
                    .apply_set_access_grant(undo, scope_repo, body_val, h_ep, h_clock, verifier)?,
                8 => {
                    self.apply_revoke_identity(undo, scope_repo, body_val, h_ep, h_clock, verifier)?
                }
                9 => checkpoints.push(self.apply_publish_checkpoint(
                    undo, scope_repo, body_val, ord, h_ep, h_clock, verifier,
                )?),
                10 => {
                    if let Some(revision) = self.apply_publish_revision(
                        undo,
                        scope_repo,
                        body_val,
                        ord,
                        h_ep,
                        h_clock,
                        h_node,
                        filter_repo,
                        &mut frame_packs,
                        verifier,
                        members,
                    )? {
                        let repo = scope_repo.expect("validated PublishRevision scope");
                        let key = (repo.to_owned(), revision.revision_id.clone());
                        if pending_revisions.insert(key, revision).is_some() {
                            return Err(CoreError::InvalidFrame(
                                "duplicate PublishRevision revision_id within frame".into(),
                            ));
                        }
                    }
                }
                11 => self.apply_change_lifecycle(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    h_node,
                    filter_repo,
                    verifier,
                )?,
                12 => self.apply_approve_revision(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    filter_repo,
                    &frame_packs,
                    verifier,
                    members,
                )?,
                13 => self.apply_dispatch_job(undo, scope_repo, body_val, ord, h_ep, h_clock)?,
                14 => self.apply_record_settlement(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_ep,
                    h_clock,
                    filter_repo,
                    &mut frame_packs,
                    verifier,
                    members,
                )?,
                15 => self.apply_qualify_scope(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    h_node,
                    filter_repo,
                    &frame_packs,
                    verifier,
                    members,
                )?,
                16 => self.apply_queue_transition(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    h_node,
                    filter_repo,
                    &frame_packs,
                    verifier,
                    members,
                )?,
                17 => {
                    let (lg_id, win, ret_opt) = self.validate_and_stage_commit_landing(
                        undo,
                        scope_repo,
                        body_val,
                        ord,
                        h_ep,
                        h_clock,
                        h_node,
                        withheld_count,
                        filter_repo,
                        &frame_packs,
                        &frame_landed_by_lg,
                        verifier,
                        members,
                    )?;
                    let rset = frame_lg_repos.entry(lg_id.clone()).or_default();
                    if !rset.insert(win.repo_id.clone()) || rset.len() > 16 {
                        return Err(CoreError::InvalidFrame(
                            "duplicate repo_id or > 16 repos in one landing_group_id".into(),
                        ));
                    }
                    if let Some(sr) = ret_opt {
                        staged_retracts.entry(lg_id.clone()).or_default().push(sr);
                    }
                    frame_packs
                        .traffic
                        .entry(win.repo_id.clone())
                        .or_default()
                        .landings += 1;
                    staged_landings.entry(lg_id).or_default().push(win);
                }
                18 => self.apply_release_lifecycle(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    h_node,
                    filter_repo,
                    &frame_packs,
                    verifier,
                    members,
                )?,
                19 => self
                    .apply_sequence_event(undo, scope_repo, body_val, h_clock, h_node, verifier)?,
                20 => self.apply_redact_content(
                    undo,
                    scope_repo,
                    body_val,
                    ord,
                    h_ep,
                    h_clock,
                    filter_repo,
                    &mut frame_packs,
                    verifier,
                    members,
                )?,
                21 => {
                    let key = self.apply_module_event(
                        undo,
                        scope_repo,
                        body_val,
                        ord,
                        h_ep,
                        h_clock,
                        h_node,
                        filter_repo,
                        &mut frame_packs,
                        verifier,
                        members,
                    )?;
                    events.push((key, undo.position));
                }
                _ => {
                    return Err(CoreError::InvalidFrame(format!(
                        "unknown LogEntry tag {tag}"
                    )));
                }
            }
        }

        // Two rewrites can each rely on a copy retired by the other. Check
        // their combined result only once every addition is visible, in
        // addition to checking each entry's isolated cut above.
        if let Some(store) = members {
            let empty = BTreeSet::new();
            for rr in &self.retired_refs[retired_start..] {
                let repo = rr.repo_id.as_str();
                if !frame_packs.multiple_rewrites.contains(repo) {
                    continue;
                }
                let retired = store
                    .pack_member_set(repo, &rr.physical_key)?
                    .ok_or_else(|| {
                        CoreError::InvalidPack("missing RetiredWidx member set".into())
                    })?;
                redaction::verify_pack_rewrite_closure(
                    store,
                    repo,
                    ord,
                    std::slice::from_ref(rr),
                    &retired,
                    self.live_redacted_by_repo.get(repo).unwrap_or(&empty),
                    &PackCut::from_active_map(self.active_packs.get(repo)),
                    "ConsolidatePacks",
                )?;
            }
        }

        if !staged_landings.is_empty() {
            let creds = self.build_credential_status();
            for (lg_id, windows) in staged_landings {
                if let Some(&prev_ord) = self.seen_landing_group_ord.get(&lg_id) {
                    if prev_ord != ord {
                        return Err(CoreError::protocol(
                            "ERR_DUPLICATE_LANDING_GROUP_ID",
                            "landing_group_id reused across frames",
                        ));
                    }
                }
                for w in &windows {
                    for item in &w.items {
                        undo.snapshot_train_queue_slot(
                            self,
                            &w.repo_id,
                            &w.branch,
                            &item.change_id,
                        );
                        if let Some(qe) = self.train.queue_entries.get(&(
                            w.repo_id.clone(),
                            w.branch.clone(),
                            item.change_id.clone(),
                        )) {
                            if let Some(ref grp) = qe.co_land_group {
                                undo.push(UndoOp::TrainLandedCoLandGroup(
                                    grp.group_id.clone(),
                                    self.train.landed_co_land_groups.contains(&grp.group_id),
                                ));
                            }
                        }
                        let br_key = (w.repo_id.clone(), w.branch.clone());
                        undo.push(UndoOp::TrainLandedOnBranch(
                            br_key.clone(),
                            item.revision_id.clone(),
                            self.train
                                .landed_on_branch
                                .get(&br_key)
                                .is_some_and(|s| s.contains(&item.revision_id)),
                        ));
                        undo.push(UndoOp::TrainDepLandedOnBranch(
                            br_key.clone(),
                            item.change_id.clone(),
                            item.revision_id.clone(),
                            self.train
                                .dep_landed_on_branch
                                .get(&br_key)
                                .and_then(|m| m.get(&item.change_id))
                                .is_some_and(|s| s.contains(&item.revision_id)),
                        ));
                    }
                }
                self.train
                    .commit_landing_group(&windows, &creds, h_clock, withheld_count)?;
                if let Some(retracts) = staged_retracts.remove(&lg_id) {
                    for ret in retracts {
                        let bkey = (ret.repo_id.clone(), ret.branch.clone());
                        if let Some(landed) = self.train.landed_on_branch.get(&bkey) {
                            for r in &ret.retracted_suffix {
                                if landed.contains(r) {
                                    undo.push(UndoOp::TrainLandedOnBranch(
                                        bkey.clone(),
                                        r.clone(),
                                        true,
                                    ));
                                }
                            }
                        }
                        let full_rb = retract_is_full_rollback(ret.shape1_ok, ret.shape3_ok);
                        if let Some(dep_map) = self.train.dep_landed_on_branch.get(&bkey) {
                            let suf_set: BTreeSet<&Digest> = ret.retracted_suffix.iter().collect();
                            for (chg, revs) in dep_map {
                                for r in revs {
                                    if (full_rb && suf_set.contains(r))
                                        || (!full_rb && r == &ret.revert_rev_id)
                                    {
                                        undo.push(UndoOp::TrainDepLandedOnBranch(
                                            bkey.clone(),
                                            chg.clone(),
                                            r.clone(),
                                            true,
                                        ));
                                    }
                                }
                            }
                        }
                        self.train.apply_retract_branch_sets(
                            &ret.repo_id,
                            &ret.branch,
                            &ret.revert_rev_id,
                            &ret.retracted_suffix,
                            ret.shape1_ok,
                            ret.shape3_ok,
                        );
                    }
                }
                undo.push(UndoOp::LandingGroupOrd(
                    lg_id.clone(),
                    self.seen_landing_group_ord.insert(lg_id, ord),
                ));
                for w in &windows {
                    if let Some(last_item) = w.items.last() {
                        let bkey = (w.repo_id.clone(), w.branch.clone());
                        let prev_tip = self
                            .branch_tips
                            .insert(bkey.clone(), last_item.revision_id.clone());
                        undo.push(UndoOp::BranchTip(bkey, prev_tip));
                    }
                    if !self.repo_primary_branch.contains_key(&w.repo_id) {
                        undo.push(UndoOp::PrimaryBranch(w.repo_id.clone(), None));
                        self.repo_primary_branch
                            .insert(w.repo_id.clone(), w.branch.clone());
                    }
                    for item in &w.items {
                        let existed = !self
                            .all_landed_in_repo
                            .entry(w.repo_id.clone())
                            .or_default()
                            .insert(item.revision_id.clone());
                        undo.push(UndoOp::AllLandedInRepo(
                            w.repo_id.clone(),
                            item.revision_id.clone(),
                            existed,
                        ));
                        let qk = (w.repo_id.clone(), w.branch.clone(), item.change_id.clone());
                        let prev_qr = self.queue_caller_reads.remove(&qk);
                        if prev_qr.is_some() {
                            undo.push(UndoOp::QueueCallerReads(qk, prev_qr));
                        }
                    }
                }
            }
        }
        // CatalogEpoch.advance counts a mixed frame once. Keep all fallible
        // checks before publishing any staged effects.
        if !frame_packs.added_by_repo.is_empty() || !frame_packs.retired_by_repo.is_empty() {
            // Validate the final inventory once, including all sibling changes.
            // A capacity error still rolls back this entire frame.
            wvn_cas::verify_inventory_capacity(
                &self.active_packs,
                &self.redacted_log,
                &self.retired_refs,
                filter_repo,
            )?;
            self.storage_epoch = self.storage_epoch.checked_succ()?;
        }
        // Sibling traffic cannot pay for this frame's seed. Carry it
        // forward regardless of the ordering of the disclosed slots.
        for repo in frame_packs.seeds {
            self.seed_volumes.remove(&repo);
        }
        for (repo, delta) in frame_packs.traffic {
            self.seed_volumes.entry(repo).or_default().add(delta);
        }
        self.revisions.extend(pending_revisions);
        self.checkpoints_catalog.extend(checkpoints);
        for (key, position) in events {
            self.module_events.entry(key).or_default().push(position);
        }
        Ok(())
    }

    pub(super) fn build_credential_status(&self) -> CredentialStatus {
        let mut creds = CredentialStatus {
            revoked_principals: self.identity.revoked_principals.clone(),
            revoked_keys: self.identity.revoked_keys.clone(),
            revoked_tokens: self.identity.revoked_tokens.clone(),
            revoked_issuers: self.identity.revoked_issuers.clone(),
            queue_manage_sponsors: BTreeSet::new(),
        };
        for repo in &self.repos {
            for pid in self.identity.principal_kind.keys() {
                if self
                    .identity
                    .has_any_role(Some(repo), pid, ROLE_PERMS_QUEUE)
                {
                    creds
                        .queue_manage_sponsors
                        .insert((repo.clone(), pid.clone()));
                }
            }
        }
        creds
    }
}

pub(super) fn cbor_arr_exact<'a>(
    val: &'a CborValue,
    expected: usize,
    ctx: &str,
) -> Result<&'a [CborValue]> {
    let arr = val.as_array()?;
    if arr.len() != expected {
        return Err(CoreError::InvalidFrame(format!(
            "{ctx}: expected {expected} elements, got {}",
            arr.len()
        )));
    }
    Ok(arr)
}

pub(super) fn cbor_arr_min<'a>(
    val: &'a CborValue,
    min_len: usize,
    ctx: &str,
) -> Result<&'a [CborValue]> {
    let arr = val.as_array()?;
    if arr.len() < min_len {
        return Err(CoreError::InvalidFrame(format!(
            "{ctx}: expected at least {min_len} elements, got {}",
            arr.len()
        )));
    }
    Ok(arr)
}

/// Panic-safely scan a raw projected `WVNBNDL1` bundle frame for disclosed `CreateRepository`
/// (`tag = 2`) entries and record their `repo_scope_seed` values.
///
/// Streaming bundle verifiers call this while spooling frames before Pass 1 so withheld entries
/// from repositories that predate `filter_repo` can still be proven non-omitting (`PS-WIRE-REL-01`).
pub fn scan_bundle_frame_repo_seeds(
    raw_cbor: &[u8],
    seeds: &mut BTreeMap<String, [u8; 32]>,
) -> Result<()> {
    let (_, raw_slots) = FrameEnvelope::decode(raw_cbor)?;
    collect_frame_seeds(disclosed_entries(&raw_slots)?, seeds, |_| None)
}

fn disclosed_entries(raw_slots: &[CborValue]) -> Result<Vec<&CborValue>> {
    let mut entries = Vec::with_capacity(raw_slots.len());
    for sl in raw_slots {
        let sa = cbor_arr_exact(sl, 2, "projected bundle slot")?;
        if sa[0].as_u64()? == 0 {
            entries.push(&sa[1]);
        }
    }
    Ok(entries)
}

/// Materialize only the seeds used by these entries. During the initial
/// bundle scan there are no known scopes, so collect only creation commands.
fn collect_frame_seeds<'a>(
    entries: impl IntoIterator<Item = &'a CborValue>,
    seeds: &mut BTreeMap<String, [u8; 32]>,
    lookup: impl Fn(&str) -> Option<[u8; 32]>,
) -> Result<()> {
    for entry in entries {
        let (scope, tag, body_val) = parse_log_entry_envelope(entry)?;
        if let Some(repo) = scope {
            if let Some(seed) = lookup(repo) {
                seeds.insert(repo.to_owned(), seed);
            }
        }
        if tag == 2 {
            let body = cbor_arr_exact(body_val, 1, "CreateRepository entry")?;
            let signed_cmd =
                cbor_arr_exact(&body[0], 3, "CreateRepository SignedRootOperatorCommand")?;
            let cmd_cbor = signed_cmd[0].as_bytes()?;
            if cmd_cbor.len() > MAX_CMD_CBOR_BYTES {
                return Err(CoreError::protocol(
                    "ERR_CMD_ENVELOPE_TOO_LARGE",
                    "CreateRepository command exceeds 256 KiB",
                ));
            }
            let cmd = cbor_decode(cmd_cbor)?;
            let cmd_arr = cbor_arr_exact(&cmd, 7, "CreateRepository RootOperatorCommand")?;
            let op_pair = cbor_arr_exact(&cmd_arr[6], 2, "CreateRepository op")?;
            let cb = cbor_arr_exact(&op_pair[1], 3, "CreateRepository body")?;
            let rid = cb[0].as_text()?;
            validate_segment_id(rid)?;
            let seed: [u8; 32] = cb[2].as_bytes()?.try_into().map_err(|_| {
                CoreError::InvalidFrame("CreateRepository repo_scope_seed must be 32 B".into())
            })?;
            seeds.entry(rid.to_owned()).or_insert(seed);
        }
    }
    Ok(())
}

pub(super) fn classify_frame_clock(
    id_state: &IdentityState,
    disclosed: &[CborValue],
    withheld_count: usize,
    is_claim: bool,
) -> Result<FrameClockClass> {
    if is_claim {
        return Ok(FrameClockClass::ClaimWriterEpoch);
    }
    if disclosed.len() == 1 {
        let (_, tag, body_val) = parse_log_entry_envelope(&disclosed[0])?;
        if tag == 9 {
            let body = body_val.as_array()?;
            if body.len() == 6 && !body[5].as_array()?.is_empty() {
                return Ok(FrameClockClass::AdminAdvanceClockQuorum);
            }
        }
    }
    let mut is_autonomous_only = withheld_count == 0;
    let mut has_live_global_admin_cmd = false;
    for entry in disclosed {
        let (scope, tag, body_val) = parse_log_entry_envelope(entry)?;
        let body = body_val.as_array()?;
        let entry_auto = match tag {
            1 | 13 | 14 => true,
            9 => body.len() == 6 && body[5].as_array()?.is_empty(),
            10 => {
                body.len() == 13
                    && cbor_arr_min(&body[12], 1, "PublishRevision CallerAuth")?[0].as_u64()? == 2
            }
            16 => {
                body.len() == 6
                    && cbor_arr_min(&body[5], 1, "QueueTransition CallerAuth")?[0].as_u64()? == 2
            }
            17 => {
                body.len() == 7
                    && cbor_arr_min(&body[6], 1, "CommitLanding CallerAuth")?[0].as_u64()? == 2
            }
            18 => body.len() == 2 && body[0].as_u64()? == 1,
            21 => matches!(
                admin::module_auth(scope, body)?,
                admin::ModuleAuth::ConsolidatePacks
            ),
            _ => false,
        };
        if !entry_auto {
            is_autonomous_only = false;
        }
        let live_ga = match tag {
            9 => body.len() == 6 && !body[5].as_array()?.is_empty(),
            20 => body.len() == 5 && !body[4].as_array()?.is_empty(),
            2..=8 if !body.is_empty() => {
                let signed = cbor_arr_min(&body[0], 1, "SignedRootOperatorCommand")?;
                let cmd_cbor = signed[0].as_bytes()?;
                let cmd = cbor_decode(cmd_cbor)?;
                let sp = cbor_arr_min(&cmd, 3, "RootOperatorCommand")?[2].as_text()?;
                !id_state.revoked_principals.contains(sp)
                    && id_state
                        .roles
                        .get(&(None, sp.to_owned()))
                        .is_some_and(|r| r.contains(&(RoleId::GlobalAdmin as u8)))
            }
            _ => false,
        };
        if live_ga {
            has_live_global_admin_cmd = true;
        }
    }
    if is_autonomous_only {
        Ok(FrameClockClass::WriterAutonomousOnly)
    } else {
        Ok(FrameClockClass::ClientOrAdminSigned {
            has_live_global_admin_cmd,
        })
    }
}
