//! Atomic two-pass Ring 0 journal replay (`apply_frame`, tags `0..=21`) and bounded-memory
//! streaming `WVNBNDL1` `PortableBundle` verifier (`PS-MUT-00`, `PS-WIRE-REL-01`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};

use wvn_cas::{
    BundleStreamReader, CatalogedPackMeta, MemberKind, PackKind, RedactedDigestEntry,
    RetiredPackRef, SignedPortableBundleManifest, decode_local_nibble_segment,
    parse_pack_physical_key, parse_raw_widx_directory, partition_bundle_meta_pages,
    verify_pack_seek_streaming,
};
use wvn_core::bounds::{BoundedSqlInt, PositiveSqlInt, WRITER_READ_LEASE_MS};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{
    Digest, HashAlg, PqcVerifier, Signature, VerifyingKey, domain_digest, domains,
};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{
    CapabilityVerb, FixedUlid, QueueAdmissionId, RoleId, SegmentId, validate_scoped_id,
    validate_segment_id, validate_slash_id,
};

use crate::auth::{
    IdentityState, MAX_CMD_CBOR_BYTES, OperationKind, ROLE_PERMS_APPROVE_LOG, ROLE_PERMS_LAND,
    ROLE_PERMS_MODULE, ROLE_PERMS_QUALIFY, ROLE_PERMS_QUEUE, ROLE_PERMS_RELEASE_AND_SEQ,
    ROLE_PERMS_SUBMIT, SelfRotationSubject, VerifiedCallerAuth, compute_logged_request_hash,
    leaf_token_has_verb, operation_permission, verify_caller_auth, verify_signed_admin_cmd,
    verify_token_chain,
};
use crate::footprint::{
    EntryFootprint, FootprintKey, TokenChainGrantLink, assert_frame_disjoint,
    delegated_caller_grant_reads, direct_caller_grant_reads,
};
use crate::frame::{
    BundleSlot, ClockChainState, FrameClockClass, FrameHeader, SignedJournalFrame,
    frame_digest_from_header_bytes, parse_log_entry_envelope, verify_projected_bundle_frame,
};
use crate::train::{
    ChangeRecord, ChangeStatus, CoLandGroupSpec, CommitLandingItem, CredentialStatus,
    EnqueueParams, EnqueuedBy, MergeTrainState, RepoCommitLanding,
};

/// Minimal Ring 0 Revision metadata indexed during journal replay.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRevision {
    pub change_id: String,
    pub revision_id: Digest,
    pub tree_id: Digest,
    pub intent_id: Digest,
    pub published_ordinal: u64,
}

/// Minimal Ring 0 dispatched job state indexed during journal replay (`tag = 13`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayDispatchedJob {
    pub ordinal: u64,
    pub clock_ms: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub request_hash: Digest,
    pub external_op_id: Option<Digest>,
    pub terminal_kind: Option<u8>,
}

/// Minimal Ring 0 settlement metadata indexed during journal replay (`tag = 14`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaySettlement {
    pub ordinal: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub job_kind: u8,
    pub job_key: String,
    pub terminal_kind: u8,
    pub receipt_id: Option<Digest>,
}

/// Minimal Ring 0 receipt metadata indexed during journal replay (`tag = 14`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayReceipt {
    pub ordinal: u64,
    pub runner_id: String,
    pub runner_key_id: Digest,
    pub job_kind: u8,
    pub job_key: String,
    pub settlement_id: Digest,
}

/// Minimal Ring 0 release state indexed during journal replay (`tag = 18`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayRelease {
    pub release_id: FixedUlid,
    pub track: String,
    pub revision_id: Digest,
    pub tree_id: Digest,
    pub build_receipt_id: Digest,
    pub required_release_checks: Vec<String>,
    /// `0 = PendingChecks`, `1 = Verified`, `2 = FailedChecks`.
    pub status: u8,
}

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

/// `(job_kind, job_key, attempt_id)` reference for ExternalEffect attempt tracking.
pub type JobAttemptRef = (u8, String, u64);

/// `(repo_id, check_id, check_spec_digest, platform, assurance)` scope qualification key.
pub type ScopeQualKey = (String, String, Digest, String, u8);

/// Complete Ring 0 transactional journal replay state supporting atomic two-pass `apply_frame`
/// across all 22 log entry tags (`0..=21`) and full or filtered `WVNBNDL1` streams.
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
    pub idem_table: BTreeMap<(Option<String>, String, String), Digest>,
    pub active_packs: BTreeMap<String, BTreeMap<String, CatalogedPackMeta>>,
    pub seen_pack_ulids: BTreeSet<String>,
    pub retired_refs: Vec<RetiredPackRef>,
    pub redacted_log: Vec<RedactedDigestEntry>,
    pub live_redacted_by_repo: BTreeMap<String, BTreeSet<Vec<u8>>>,
    pub repo_taint_epoch: BTreeMap<String, u64>,
    pub branch_tips: BTreeMap<(String, String), Digest>,
    pub repo_primary_branch: BTreeMap<String, String>,
    pub revisions: BTreeMap<(String, Digest), ReplayRevision>,
    pub dispatched_jobs: BTreeMap<(String, u8, String, u64), ReplayDispatchedJob>,
    pub external_op_attempts: BTreeMap<(String, Vec<u8>), Vec<JobAttemptRef>>,
    pub settled_attempts: BTreeSet<(String, u8, String, u64)>,
    pub settlements: BTreeMap<(String, Digest), ReplaySettlement>,
    pub receipts: BTreeMap<(String, Digest), ReplayReceipt>,
    pub scope_quals: BTreeMap<ScopeQualKey, u64>,
    pub releases: BTreeMap<(String, String), ReplayRelease>,
    pub sequences: BTreeMap<(String, String), u64>,
    pub irreversible_states: BTreeMap<(String, Option<String>, u8, String), Digest>,
    pub seen_landing_group_ord: BTreeMap<FixedUlid, u64>,
    pub seen_release_ids: BTreeSet<String>,
    pub all_landed_in_repo: BTreeMap<String, BTreeSet<Digest>>,
    /// `(repo_id, settlement_or_receipt_digest) -> (runner_id, runner_key_id)` for `PS-MUT-00`
    /// evidence runner dependency footprints (`JobAccess.origins`).
    pub evidence_signers: BTreeMap<(String, Digest), (String, Digest)>,
    /// Active qualification footprint dependencies per `(repo_id, check_id, check_spec_digest, platform, assurance)`
    /// (`JobAccess.qualifications`).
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

    /// Apply one raw on-disk `SignedJournalFrame` (`journal/<ordinal>.cbor`) atomically.
    ///
    /// On any error, `self` is left completely unchanged.
    pub fn apply_on_disk_frame(
        &mut self,
        raw_cbor: &[u8],
        verifier: &dyn PqcVerifier,
    ) -> Result<Digest> {
        let frame = SignedJournalFrame::decode_on_disk(raw_cbor)?;
        let mut seeds = self.repo_seeds.clone();
        collect_frame_create_repo_seeds(&frame.entries, &mut seeds)?;
        frame.verify_entries_root(&seeds)?;
        frame.verify_projection_size_budget(&seeds)?;
        self.apply_verified_frame(
            &frame.header_cbor,
            &frame.header,
            &frame.writer_key_id,
            &frame.writer_sig,
            &frame.entries,
            0,
            None,
            verifier,
        )
    }

    /// Apply one streamed `WVNBNDL1` projected bundle frame atomically.
    ///
    /// Enforces `ScopeTag` non-omission, exact `entries_root`, writer PQC signature, clock bounds,
    /// intra-frame footprint disjointness, and transactional state transitions. On any error, `self`
    /// is left completely unchanged.
    pub fn apply_bundle_frame(
        &mut self,
        raw_cbor: &[u8],
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<Digest> {
        // Pre-scan any disclosed CreateRepository (tag 2) inside this same frame so `ScopeTag`
        // verification works even when a withheld foreign slot precedes `filter_repo`'s own tag 2
        // within ordinal 1.
        let mut seeds = self.repo_seeds.clone();
        let outer = cbor_decode(raw_cbor)?;
        let outer_arr = outer.as_array()?;
        if outer_arr.len() != 4 {
            return Err(CoreError::InvalidFrame(
                "projected bundle frame expects 4 elements".into(),
            ));
        }
        let header_cbor = outer_arr[0].as_bytes()?;
        let raw_slots = outer_arr[3].as_array()?;
        let mut disclosed_pre = Vec::new();
        for sl in raw_slots {
            let sa = sl.as_array()?;
            if sa.len() == 2 && sa[0].as_u64()? == 0 {
                disclosed_pre.push(sa[1].clone());
            }
        }
        collect_frame_create_repo_seeds(&disclosed_pre, &mut seeds)?;

        let (header, writer_key_id, writer_sig, slots) =
            verify_projected_bundle_frame(raw_cbor, filter_repo, &seeds)?;
        let mut disclosed = Vec::new();
        let mut withheld_count = 0usize;
        for slot in slots {
            match slot {
                BundleSlot::Disclosed(e) => disclosed.push(e),
                BundleSlot::Withheld { .. } => withheld_count += 1,
            }
        }
        self.apply_verified_frame(
            header_cbor,
            &header,
            &writer_key_id,
            &writer_sig,
            &disclosed,
            withheld_count,
            filter_repo,
            verifier,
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
        withheld_count: usize,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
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

            let mut next = self.clone();
            next.identity.register_key(&root_kid, root_vk)?;
            next.identity.register_key(&iss_kid, iss_vk)?;
            next.identity.register_key(&init_nkid, init_nvk.clone())?;
            for gid in [root_pid, iss_id, init_node] {
                if !next.identity.seen_global_ids.insert(gid.to_owned()) {
                    return Err(CoreError::InvalidFrame(format!(
                        "duplicate GenesisBootstrap global identity {gid:?}"
                    )));
                }
            }
            next.identity
                .principal_keys
                .entry(root_pid.to_owned())
                .or_default()
                .insert(root_kid);
            next.identity
                .principal_kind
                .insert(root_pid.to_owned(), root_kind);
            next.identity
                .principal_sponsor
                .insert(root_pid.to_owned(), root_pid.to_owned());
            next.identity
                .roles
                .entry((None, root_pid.to_owned()))
                .or_default()
                .insert(RoleId::GlobalAdmin as u8);
            next.identity
                .issuer_keys
                .entry(iss_id.to_owned())
                .or_default()
                .insert(iss_kid);
            next.identity
                .node_keys
                .entry(init_node.to_owned())
                .or_default()
                .insert(init_nkid);
            next.cur_epoch = 1;
            next.epoch_owner.insert(1, init_node.to_owned());

            verifier.verify(&init_nvk, domains::JFRAME_SIG, header_cbor, writer_sig)?;
            next.frame_digests.push(fdig.clone());
            next.clock = Some(ClockChainState::from_genesis(header.journal_clock_ms));
            *self = next;
            return Ok(fdig);
        }

        // ====================================================================
        // Pass 1: Frozen Pre-Frame Validation, Clock, Writer Sig, & Footprints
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

        let mut next = self.clone();
        let mut next_clock = next
            .clock
            .ok_or_else(|| CoreError::InvalidFrame("missing ClockChainState".into()))?;
        next_clock.validate_and_advance(header.journal_clock_ms, clock_class, withheld_count)?;
        next.clock = Some(next_clock);

        let h_ep = header.writer_epoch.get();
        let h_clock = header.journal_clock_ms.get();
        let h_node = header.writer_node_id.as_str();

        if is_claim {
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
            next.cur_epoch = new_ep;
            next.epoch_owner.insert(new_ep, new_node.to_owned());
        } else {
            let expected_owner = self.epoch_owner.get(&self.cur_epoch).map(String::as_str);
            if h_ep != self.cur_epoch || Some(h_node) != expected_owner {
                return Err(CoreError::InvalidFrame(
                    "writer_epoch or writer_node_id disagrees with active epoch owner".into(),
                ));
            }
        }

        let owner_node = next
            .epoch_owner
            .get(&next.cur_epoch)
            .ok_or_else(|| CoreError::InvalidFrame("missing epoch_owner".into()))?
            .clone();
        let active_keys = next.identity.active_node_keys(&owner_node);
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
        // Pass 2: Atomic Execution of All Disclosed Entries (Tags 1..=21)
        // ====================================================================
        // Group CommitLanding windows by `landing_group_id` so multi-repo co-landings commit
        // atomically through `MergeTrainState::commit_landing_group`!
        let mut staged_landings: BTreeMap<FixedUlid, Vec<RepoCommitLanding>> = BTreeMap::new();

        for entry in disclosed_entries {
            let (scope_repo, tag, body_val) = parse_log_entry_envelope(entry)?;
            match tag {
                0 => {
                    return Err(CoreError::InvalidFrame(
                        "GenesisBootstrap (tag 0) forbidden after ordinal 0".into(),
                    ));
                }
                1 => { /* already validated & applied above */ }
                2 => next.apply_create_repo(scope_repo, body_val, h_ep, h_clock, verifier)?,
                3 => next.apply_enroll_principal(scope_repo, body_val, h_ep, h_clock, verifier)?,
                4 => next.apply_rotate_key(scope_repo, body_val, h_ep, h_clock, verifier)?,
                5 => {
                    next.apply_enroll_issuer_or_node(scope_repo, body_val, h_ep, h_clock, verifier)?
                }
                6 => next.apply_enroll_runner(scope_repo, body_val, h_ep, h_clock, verifier)?,
                7 => next.apply_set_access_grant(scope_repo, body_val, h_ep, h_clock, verifier)?,
                8 => next.apply_revoke_identity(scope_repo, body_val, h_ep, h_clock, verifier)?,
                9 => next
                    .apply_publish_checkpoint(scope_repo, body_val, ord, h_ep, h_clock, verifier)?,
                10 => next.apply_publish_revision(
                    scope_repo, body_val, ord, h_ep, h_clock, h_node, verifier,
                )?,
                11 => next
                    .apply_change_lifecycle(scope_repo, body_val, ord, h_clock, h_node, verifier)?,
                12 => next.apply_approve_revision(scope_repo, body_val, ord, h_clock, verifier)?,
                13 => next.apply_dispatch_job(scope_repo, body_val, ord, h_ep, h_clock)?,
                14 => next.apply_record_settlement(scope_repo, body_val, ord, h_ep)?,
                15 => next.apply_qualify_scope(
                    scope_repo,
                    body_val,
                    ord,
                    h_clock,
                    h_node,
                    filter_repo,
                    verifier,
                )?,
                16 => {
                    next.apply_queue_transition(scope_repo, body_val, h_clock, h_node, verifier)?
                }
                17 => {
                    let (lg_id, win) = next.validate_and_stage_commit_landing(
                        scope_repo,
                        body_val,
                        ord,
                        h_clock,
                        h_node,
                        filter_repo,
                        verifier,
                    )?;
                    staged_landings.entry(lg_id).or_default().push(win);
                }
                18 => next.apply_release_lifecycle(
                    scope_repo,
                    body_val,
                    h_clock,
                    h_node,
                    filter_repo,
                    verifier,
                )?,
                19 => next.apply_sequence_event(scope_repo, body_val, h_clock, h_node, verifier)?,
                20 => {
                    next.apply_redact_content(scope_repo, body_val, ord, h_ep, h_clock, verifier)?
                }
                21 => {
                    next.apply_module_event(scope_repo, body_val, h_ep, h_clock, h_node, verifier)?
                }
                _ => {
                    return Err(CoreError::InvalidFrame(format!(
                        "unknown LogEntry tag {tag}"
                    )));
                }
            }
        }

        // Commit any staged CommitLanding groups atomically via MergeTrainState.
        if !staged_landings.is_empty() {
            let creds = next.build_credential_status();
            for (lg_id, windows) in staged_landings {
                if let Some(&prev_ord) = next.seen_landing_group_ord.get(&lg_id) {
                    if prev_ord != ord {
                        return Err(CoreError::protocol(
                            "ERR_DUPLICATE_LANDING_GROUP_ID",
                            "landing_group_id reused across frames",
                        ));
                    }
                }
                next.train
                    .commit_landing_group(&windows, &creds, h_clock, withheld_count)?;
                next.seen_landing_group_ord.insert(lg_id, ord);
                for w in &windows {
                    if let Some(last_item) = w.items.last() {
                        next.branch_tips.insert(
                            (w.repo_id.clone(), w.branch.clone()),
                            last_item.revision_id.clone(),
                        );
                    }
                    // Primary branch defaults to the first branch ever landed in `repo_id` (`PS-WIRE-LOG-05`).
                    next.repo_primary_branch
                        .entry(w.repo_id.clone())
                        .or_insert_with(|| w.branch.clone());
                    let landed_set = next
                        .all_landed_in_repo
                        .entry(w.repo_id.clone())
                        .or_default();
                    for item in &w.items {
                        landed_set.insert(item.revision_id.clone());
                        next.queue_caller_reads.remove(&(
                            w.repo_id.clone(),
                            w.branch.clone(),
                            item.change_id.clone(),
                        ));
                    }
                }
            }
        }

        next.frame_digests.push(fdig.clone());
        *self = next;
        Ok(fdig)
    }

    fn build_credential_status(&self) -> CredentialStatus {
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

    fn record_idem(
        &mut self,
        scope_repo: Option<&str>,
        actor: &str,
        idem_key: &str,
        req_hash: Digest,
    ) -> Result<()> {
        let key = (
            scope_repo.map(str::to_owned),
            actor.to_owned(),
            idem_key.to_owned(),
        );
        if self.idem_table.contains_key(&key) {
            return Err(CoreError::protocol(
                "ERR_DUPLICATE_IDEM_KEY",
                format!("duplicate idempotency key {key:?}"),
            ));
        }
        self.idem_table.insert(key, req_hash);
        Ok(())
    }

    fn check_idem_and_req_hash(
        &mut self,
        scope_repo: Option<&str>,
        tag: u8,
        body: &[CborValue],
        actor: &str,
        idem_key: &str,
        rhash_val: &CborValue,
    ) -> Result<Digest> {
        let rhash = Digest::from_cbor(rhash_val)?;
        let want_alg = match scope_repo {
            Some(r) => *self
                .repo_hash_algs
                .get(r)
                .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {r:?}")))?,
            None => rhash.alg(),
        };
        if rhash.alg() != want_alg {
            return Err(CoreError::InvalidFrame(
                "req_hash HashAlg disagrees with repository default_hash_alg".into(),
            ));
        }
        let expected = compute_logged_request_hash(want_alg, scope_repo, tag, body)?;
        if rhash != expected {
            return Err(CoreError::InvalidFrame(format!(
                "LoggedRequestPreimage req_hash mismatch on tag {tag}"
            )));
        }
        self.record_idem(scope_repo, actor, idem_key, rhash.clone())?;
        Ok(rhash)
    }

    fn register_added_pack(
        &mut self,
        repo_id: &str,
        raw_pm: &CborValue,
        frame_epoch: u64,
    ) -> Result<CatalogedPackMeta> {
        let pm = CatalogedPackMeta::from_cbor(raw_pm)?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo_id)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo_id:?}")))?;
        if pm.repo_id.as_str() != repo_id || pm.hash_alg != repo_alg {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta repo_id or hash_alg mismatch".into(),
            ));
        }
        let mut p_b3 = [0u8; 32];
        p_b3.copy_from_slice(pm.pack_digest.bytes());
        let (ulid, u_ep, _) =
            parse_pack_physical_key(&pm.physical_key, repo_id, pm.pack_kind, &p_b3)?;
        if u_ep != frame_epoch {
            return Err(CoreError::InvalidPack(format!(
                "pack incarnation_ulid epoch {u_ep} != frame writer_epoch {frame_epoch}"
            )));
        }
        if !self.seen_pack_ulids.insert(ulid) {
            return Err(CoreError::InvalidPack(
                "duplicate pack incarnation_ulid".into(),
            ));
        }
        self.active_packs
            .entry(repo_id.to_owned())
            .or_default()
            .insert(pm.physical_key.clone(), pm.clone());
        Ok(pm)
    }

    fn verify_pinned_packs(
        &self,
        repo_id: &str,
        pinned_val: &CborValue,
        max_count: usize,
        filter_repo: Option<&str>,
    ) -> Result<()> {
        let pinned = pinned_val.as_array()?;
        if pinned.is_empty() || pinned.len() > max_count {
            return Err(CoreError::InvalidPack(format!(
                "pinned_pack_keys count {} outside 1..={max_count}",
                pinned.len()
            )));
        }
        if filter_repo.is_some_and(|r| r != repo_id) {
            return Ok(());
        }
        let ap_map = self.active_packs.get(repo_id);
        let mut seen = BTreeSet::new();
        for item in pinned {
            let pm = CatalogedPackMeta::from_cbor(item)?;
            if !seen.insert(pm.physical_key.clone()) {
                return Err(CoreError::InvalidPack(
                    "duplicate pack key in pinned_pack_keys".into(),
                ));
            }
            if ap_map.and_then(|m| m.get(&pm.physical_key)) != Some(&pm) {
                return Err(CoreError::InvalidPack(format!(
                    "pinned_pack_keys entry {:?} not present in active_packs",
                    pm.physical_key
                )));
            }
        }
        Ok(())
    }

    fn record_presented_tokens(&mut self, auth: &VerifiedCallerAuth) {
        if let VerifiedCallerAuth::DelegatedToken(tok) = auth {
            for (tid, bytes) in &tok.presented_tokens {
                self.identity
                    .seen_presented_tokens
                    .insert(*tid, bytes.clone());
            }
        }
    }

    fn apply_create_repo(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "CreateRepository expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            2,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "CreateRepository command body expects 3 fields".into(),
            ));
        }
        let rid = cb[0].as_text()?;
        validate_segment_id(rid)?;
        let halg = HashAlg::from_u8(
            u8::try_from(cb[1].as_u64()?)
                .map_err(|_| CoreError::InvalidFrame("invalid HashAlg".into()))?,
        )?;
        let seed: [u8; 32] = cb[2]
            .as_bytes()?
            .try_into()
            .map_err(|_| CoreError::InvalidFrame("repo_scope_seed must be 32 bytes".into()))?;
        if scope_repo != Some(rid)
            || self.repos.contains(rid)
            || !self.identity.seen_global_ids.insert(rid.to_owned())
        {
            return Err(CoreError::InvalidFrame(
                "CreateRepository scope mismatch or duplicate global id".into(),
            ));
        }
        self.repos.insert(rid.to_owned());
        self.repo_hash_algs.insert(rid.to_owned(), halg);
        self.repo_seeds.insert(rid.to_owned(), seed);
        self.active_packs.entry(rid.to_owned()).or_default();
        self.repo_taint_epoch.insert(rid.to_owned(), 0);
        self.train.next_qadm_id.insert(rid.to_owned(), 1);
        Ok(())
    }

    fn apply_enroll_principal(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            3,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 4 {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal command body expects 4 fields".into(),
            ));
        }
        let pid = cb[0].as_text()?;
        validate_segment_id(pid)?;
        let akind = u8::try_from(cb[1].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid principal kind".into()))?;
        if akind > 2 {
            return Err(CoreError::InvalidFrame(
                "principal kind outside 0..=2".into(),
            ));
        }
        let root_sp = cb[2].as_text()?;
        validate_segment_id(root_sp)?;
        if self.identity.principal_kind.contains_key(pid)
            || !self.identity.seen_global_ids.insert(pid.to_owned())
        {
            return Err(CoreError::InvalidFrame(
                "duplicate Principal global ID".into(),
            ));
        }
        if akind <= 1 {
            if root_sp != pid || cb[3].is_null() {
                return Err(CoreError::InvalidFrame(
                    "Human/Fleet principal must self-sponsor with initial_key".into(),
                ));
            }
            let kp = cb[3].as_array()?;
            if kp.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "initial_key must be [KeyId, VerifyingKey]".into(),
                ));
            }
            let kid = Digest::from_cbor(&kp[0])?;
            let vk = VerifyingKey::from_cbor(&kp[1])?;
            self.identity.register_key(&kid, vk)?;
            self.identity
                .principal_keys
                .entry(pid.to_owned())
                .or_default()
                .insert(kid);
        } else {
            if !matches!(self.identity.principal_kind.get(root_sp), Some(0 | 1))
                || self.identity.revoked_principals.contains(root_sp)
                || !cb[3].is_null()
            {
                return Err(CoreError::InvalidFrame(
                    "AgentActor must name live Human|Fleet sponsor and null initial_key".into(),
                ));
            }
            self.identity
                .principal_keys
                .entry(pid.to_owned())
                .or_default();
        }
        self.identity.principal_kind.insert(pid.to_owned(), akind);
        self.identity
            .principal_sponsor
            .insert(pid.to_owned(), root_sp.to_owned());
        Ok(())
    }

    fn apply_rotate_key(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "RotateKey must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "RotateKey expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let outer = body[0].as_array()?;
        if outer.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "malformed RotateKey command".into(),
            ));
        }
        let inner_val = cbor_decode(outer[0].as_bytes()?)?;
        let inner_arr = inner_val.as_array()?;
        if inner_arr.len() != 7 {
            return Err(CoreError::InvalidFrame("malformed RotateKey inner".into()));
        }
        let sub_pair = inner_arr[6].as_array()?[1].as_array()?[0].as_array()?;
        if sub_pair.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "malformed RotateKey subject".into(),
            ));
        }
        let sub_kind = u8::try_from(sub_pair[0].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid RotateKey subject_kind".into()))?;
        let sub_id = sub_pair[1].as_text()?;
        validate_segment_id(sub_id)?;
        if sub_kind > 3 {
            return Err(CoreError::InvalidFrame(
                "RotateKey subject_kind outside 0..=3".into(),
            ));
        }

        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            4,
            h_ep,
            h_clock,
            None,
            Some(SelfRotationSubject {
                owner_kind: sub_kind,
                owner_id: sub_id,
            }),
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "RotateKey body expects 3 fields".into(),
            ));
        }
        let add_pair = if cb[1].is_null() {
            None
        } else {
            let p = cb[1].as_array()?;
            if p.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "RotateKey add_key must be [KeyId, VerifyingKey]".into(),
                ));
            }
            Some((Digest::from_cbor(&p[0])?, VerifyingKey::from_cbor(&p[1])?))
        };
        let rev_kid = if cb[2].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&cb[2])?)
        };

        if let Some((ref kid, ref vk)) = add_pair {
            self.identity.register_key(kid, vk.clone())?;
        }
        let target_set = match sub_kind {
            0 => self.identity.principal_keys.get_mut(sub_id),
            1 => self.identity.issuer_keys.get_mut(sub_id),
            2 => self.identity.runner_keys.get_mut(sub_id),
            3 => self.identity.node_keys.get_mut(sub_id),
            _ => unreachable!(),
        }
        .ok_or_else(|| CoreError::InvalidFrame("RotateKey unknown subject".into()))?;

        if let Some((kid, _)) = add_pair {
            target_set.insert(kid);
        }
        if let Some(rk) = rev_kid {
            if !target_set.contains(&rk) {
                return Err(CoreError::InvalidFrame(
                    "RotateKey revoking key not owned by subject".into(),
                ));
            }
            self.identity.revoked_keys.insert(rk);
        }
        let live_cnt = match sub_kind {
            0 => &self.identity.principal_keys[sub_id],
            1 => &self.identity.issuer_keys[sub_id],
            2 => &self.identity.runner_keys[sub_id],
            3 => &self.identity.node_keys[sub_id],
            _ => unreachable!(),
        }
        .iter()
        .filter(|k| !self.identity.revoked_keys.contains(*k))
        .count();
        if !(1..=8).contains(&live_cnt) {
            return Err(CoreError::InvalidFrame(
                "RotateKey must preserve 1..=8 active keys".into(),
            ));
        }
        Ok(())
    }

    fn apply_enroll_issuer_or_node(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            5,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode body expects [kind, [id, kid, vk]]".into(),
            ));
        }
        let sk = cb[0].as_u64()?;
        let sb = cb[1].as_array()?;
        if sb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode inner expects 3 fields".into(),
            ));
        }
        let eid = sb[0].as_text()?;
        validate_segment_id(eid)?;
        let kid = Digest::from_cbor(&sb[1])?;
        let vk = VerifyingKey::from_cbor(&sb[2])?;
        if !self.identity.seen_global_ids.insert(eid.to_owned()) {
            return Err(CoreError::InvalidFrame(
                "duplicate EnrollIssuerOrNode global ID".into(),
            ));
        }
        self.identity.register_key(&kid, vk)?;
        match sk {
            0 => {
                self.identity
                    .issuer_keys
                    .entry(eid.to_owned())
                    .or_default()
                    .insert(kid);
            }
            1 => {
                self.identity
                    .node_keys
                    .entry(eid.to_owned())
                    .or_default()
                    .insert(kid);
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown EnrollIssuerOrNode kind {sk}"
                )));
            }
        }
        Ok(())
    }

    fn apply_enroll_runner(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            6,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 5 {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner body expects 5 fields".into(),
            ));
        }
        let run_id = cb[0].as_text()?;
        validate_segment_id(run_id)?;
        let rkid = Digest::from_cbor(&cb[1])?;
        let rvk = VerifyingKey::from_cbor(&cb[2])?;
        let plat = cb[3].as_text()?;
        validate_segment_id(plat)?;
        let assur = u8::try_from(cb[4].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid assurance tier".into()))?;
        if assur > 1 || !self.identity.seen_global_ids.insert(run_id.to_owned()) {
            return Err(CoreError::InvalidFrame(
                "invalid or duplicate EnrollRunnerSigner".into(),
            ));
        }
        self.identity.register_key(&rkid, rvk)?;
        self.identity
            .runner_keys
            .entry(run_id.to_owned())
            .or_default()
            .insert(rkid);
        self.identity
            .runner_info
            .insert(run_id.to_owned(), (plat.to_owned(), assur));
        self.identity
            .runner_repos
            .entry(run_id.to_owned())
            .or_default();
        Ok(())
    }

    fn apply_set_access_grant(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "SetAccessGrant expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let outer = body[0].as_array()?;
        if outer.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "malformed SetAccessGrant command".into(),
            ));
        }
        let inner_val = cbor_decode(outer[0].as_bytes()?)?;
        let grant_pair = inner_val.as_array()?[6].as_array()?[1].as_array()?;
        if grant_pair.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "SetAccessGrant payload must be [grant_kind, grant_body]".into(),
            ));
        }
        let gk = grant_pair[0].as_u64()?;
        let gb = grant_pair[1].as_array()?;

        match gk {
            0 => {
                if gb.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetRole expects 4 fields".into(),
                    ));
                }
                let grant = gb[0].as_bool()?;
                let target_repo = if gb[1].is_null() {
                    None
                } else {
                    let r = gb[1].as_text()?;
                    validate_segment_id(r)?;
                    Some(r)
                };
                let pid = gb[2].as_text()?;
                validate_segment_id(pid)?;
                let role = RoleId::from_u8(
                    u8::try_from(gb[3].as_u64()?)
                        .map_err(|_| CoreError::InvalidFrame("RoleId out of range".into()))?,
                )?;
                if scope_repo != target_repo {
                    return Err(CoreError::InvalidFrame(
                        "SetRole scope_repo mismatch".into(),
                    ));
                }
                let allow_ra = if (role as u8) >= 2 { target_repo } else { None };
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    allow_ra,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.identity.principal_kind.contains_key(pid) {
                    return Err(CoreError::InvalidFrame("SetRole unknown principal".into()));
                }
                if let Some(r) = target_repo {
                    if !self.repos.contains(r) {
                        return Err(CoreError::InvalidFrame("SetRole unknown repo".into()));
                    }
                }
                let set = self
                    .identity
                    .roles
                    .entry((target_repo.map(str::to_owned), pid.to_owned()))
                    .or_default();
                if grant {
                    set.insert(role as u8);
                } else {
                    set.remove(&(role as u8));
                }
            }
            1 => {
                if gb.len() != 3 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetRunnerRepo expects 3 fields".into(),
                    ));
                }
                let allow = gb[0].as_bool()?;
                let rrepo = gb[1].as_text()?;
                validate_segment_id(rrepo)?;
                let run_id = gb[2].as_text()?;
                validate_segment_id(run_id)?;
                if scope_repo != Some(rrepo) {
                    return Err(CoreError::InvalidFrame(
                        "SetRunnerRepo scope_repo mismatch".into(),
                    ));
                }
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    Some(rrepo),
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.repos.contains(rrepo) || !self.identity.runner_keys.contains_key(run_id) {
                    return Err(CoreError::InvalidFrame(
                        "SetRunnerRepo unknown repo or runner".into(),
                    ));
                }
                let set = self
                    .identity
                    .runner_repos
                    .entry(run_id.to_owned())
                    .or_default();
                if allow {
                    set.insert(rrepo.to_owned());
                } else {
                    set.remove(rrepo);
                }
            }
            2 => {
                if gb.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetPrimaryBranch expects 2 fields".into(),
                    ));
                }
                let p_repo = gb[0].as_text()?;
                validate_segment_id(p_repo)?;
                let p_br = gb[1].as_text()?;
                validate_slash_id(p_br)?;
                if scope_repo != Some(p_repo) {
                    return Err(CoreError::InvalidFrame(
                        "SetPrimaryBranch scope_repo mismatch".into(),
                    ));
                }
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    None,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.repos.contains(p_repo)
                    || !self
                        .branch_tips
                        .contains_key(&(p_repo.to_owned(), p_br.to_owned()))
                {
                    return Err(CoreError::InvalidFrame(
                        "SetPrimaryBranch requires an existing landed branch".into(),
                    ));
                }
                self.repo_primary_branch
                    .insert(p_repo.to_owned(), p_br.to_owned());
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown SetAccessGrant kind {gk}"
                )));
            }
        }
        Ok(())
    }

    fn apply_revoke_identity(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            8,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity body expects [subject, reason]".into(),
            ));
        }
        let reason = cb[1].as_text()?;
        if !(1..=1024).contains(&reason.len()) {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity reason must be 1..=1024 UTF-8 bytes".into(),
            ));
        }
        let subj = cb[0].as_array()?;
        if subj.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "RevokeSubject expects [kind, target]".into(),
            ));
        }
        match subj[0].as_u64()? {
            0 => {
                self.identity
                    .revoked_keys
                    .insert(Digest::from_cbor(&subj[1])?);
            }
            1 => {
                let p = subj[1].as_text()?;
                validate_segment_id(p)?;
                self.identity.revoked_principals.insert(p.to_owned());
            }
            2 => {
                let pair = subj[1].as_array()?;
                if pair.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "RevokeIdentity Runner subject must be [runner_id, confirm_terminated]"
                            .into(),
                    ));
                }
                let r = pair[0].as_text()?;
                validate_segment_id(r)?;
                let _ = pair[1].as_bool()?;
                self.identity.revoked_runners.insert(r.to_owned());
            }
            3 => {
                let tid: [u8; 16] = subj[1].as_bytes()?.try_into().map_err(|_| {
                    CoreError::InvalidFrame("RevokeIdentity token_id must be 16 bytes".into())
                })?;
                self.identity.revoked_tokens.insert(tid);
            }
            4 => {
                let iss = subj[1].as_text()?;
                validate_segment_id(iss)?;
                self.identity.revoked_issuers.insert(iss.to_owned());
            }
            5 => {
                let node = subj[1].as_text()?;
                validate_segment_id(node)?;
                self.identity.revoked_nodes.insert(node.to_owned());
            }
            k => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown RevokeSubject kind {k}"
                )));
            }
        }
        Ok(())
    }

    fn apply_publish_checkpoint(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 6 {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint expects 6 fields".into(),
            ));
        }
        let cov_len = body[0].as_u64()?;
        if !(1..=ord).contains(&cov_len) {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint covered_log_len out of bounds".into(),
            ));
        }
        let tip_dig = Digest::from_cbor(&body[1])?;
        let _comp_dig = Digest::from_cbor(&body[2])?;
        let _uncomp_dig = Digest::from_cbor(&body[3])?;
        let cat_ms = body[4].as_u64()?;
        if cat_ms > h_clock {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint created_at_ms > frame journal_clock_ms".into(),
            ));
        }
        if self.frame_digests[(cov_len - 1) as usize] != tip_dig {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint tip_frame_digest mismatch".into(),
            ));
        }
        let adv_votes = body[5].as_array()?;
        if adv_votes.len() > 64 {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint advance_votes exceeds 64".into(),
            ));
        }
        if !adv_votes.is_empty() {
            let need = self.identity.live_global_admins().len().clamp(1, 2);
            let mut voters = BTreeSet::new();
            for vcmd in adv_votes {
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    vcmd,
                    9,
                    h_ep,
                    h_clock,
                    None,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                let vc = cmd.cmd_body.as_array()?;
                if vc.len() != 2 || vc[0].as_u64()? != h_clock {
                    return Err(CoreError::InvalidFrame(
                        "AdvanceClock target_clock_ms mismatch".into(),
                    ));
                }
                let reason = vc[1].as_text()?;
                if !(1..=1024).contains(&reason.len()) {
                    return Err(CoreError::InvalidFrame(
                        "AdvanceClock reason must be 1..=1024 UTF-8 bytes".into(),
                    ));
                }
                voters.insert(cmd.sponsor_id);
            }
            if voters.len() < need {
                return Err(CoreError::InvalidSignature(
                    "AdvanceClock GlobalAdmin quorum not met".into(),
                ));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_publish_revision(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("PublishRevision requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 13 {
            return Err(CoreError::InvalidFrame(
                "PublishRevision expects 13 fields".into(),
            ));
        }
        let chg = body[0].as_text()?;
        validate_segment_id(chg)?;
        let rev_id = Digest::from_cbor(&body[1])?;
        let tree_id = Digest::from_cbor(&body[2])?;
        let intent_id = Digest::from_cbor(&body[3])?;
        if rev_id.alg() != repo_alg || tree_id.alg() != repo_alg || intent_id.alg() != repo_alg {
            return Err(CoreError::InvalidFrame(
                "PublishRevision digest HashAlg disagrees with repository".into(),
            ));
        }
        let mut exp_heads = Vec::new();
        for h in body[4].as_array()? {
            exp_heads.push(Digest::from_cbor(h)?);
        }
        let mut new_heads = Vec::new();
        for h in body[5].as_array()? {
            new_heads.push(Digest::from_cbor(h)?);
        }
        let new_st = parse_change_status(body[6].as_u64()?)?;
        let added = body[7].as_array()?;
        if !(1..=256).contains(&added.len()) {
            return Err(CoreError::InvalidPack(
                "PublishRevision added_packs must contain 1..=256 packs".into(),
            ));
        }
        let actor = body[8].as_text()?;
        let sponsor = body[9].as_text()?;
        let idem_k = body[10].as_text()?;
        let rhash = self.check_idem_and_req_hash(Some(repo), 10, body, actor, idem_k, &body[11])?;
        let is_reconcile = exp_heads.len() >= 2 && new_heads.len() == 1;
        let (req_verb, req_roles) =
            operation_permission(OperationKind::PublishRevision { is_reconcile });
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            10,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[12],
            h_clock,
            req_verb,
            req_roles,
            true,
            h_node,
            verifier,
        )?;
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        self.record_presented_tokens(&auth);

        for pm in added {
            self.register_added_pack(repo, pm, h_ep)?;
        }
        self.train
            .on_publish_revision(repo, chg, &exp_heads, new_heads, new_st, is_writer_auto)?;
        if !is_writer_auto {
            self.queue_caller_reads
                .retain(|(r, _, c), _| !(r == repo && c == chg));
        }
        self.revisions.insert(
            (repo.to_owned(), rev_id.clone()),
            ReplayRevision {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                tree_id,
                intent_id,
                published_ordinal: ord,
            },
        );
        Ok(())
    }

    fn apply_change_lifecycle(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("ChangeLifecycle requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 7 {
            return Err(CoreError::InvalidFrame(
                "ChangeLifecycle expects 7 fields".into(),
            ));
        }
        let chg = body[0].as_text()?;
        validate_segment_id(chg)?;
        let action = body[1].as_u64()?;
        let actor = body[2].as_text()?;
        let sponsor = body[3].as_text()?;
        let idem_k = body[4].as_text()?;
        let rhash = self.check_idem_and_req_hash(Some(repo), 11, body, actor, idem_k, &body[5])?;
        let (req_verb, req_roles) = match action {
            0 => operation_permission(OperationKind::CreateWip),
            1 => operation_permission(OperationKind::AbandonChange),
            2 => {
                let is_delegated = body[6]
                    .as_array()
                    .is_ok_and(|a| a.len() == 2 && a[0].as_u64() == Ok(1));
                let delegated_has_approve_verb = if is_delegated {
                    leaf_token_has_verb(&body[6], CapabilityVerb::Approve)?
                } else {
                    true
                };
                operation_permission(OperationKind::WithdrawApprovals {
                    delegated_has_approve_verb,
                })
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown ChangeLifecycle action {action}"
                )));
            }
        };
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            11,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[6],
            h_clock,
            req_verb,
            req_roles,
            false,
            h_node,
            verifier,
        )?;
        self.record_presented_tokens(&auth);

        match action {
            0 => {
                // `ChangeLifecycle::CreateWip` creates an empty WIP Change when absent (`PS-WIRE-LOG-03`).
                self.train
                    .changes
                    .entry((repo.to_owned(), chg.to_owned()))
                    .or_insert_with(ChangeRecord::new_empty_wip);
            }
            1 => {
                self.train.on_abandon(repo, chg)?;
                self.queue_caller_reads
                    .retain(|(r, _, c), _| !(r == repo && c == chg));
            }
            2 => {
                self.train.on_withdraw_approvals(repo, chg, ord, h_clock)?;
                self.queue_caller_reads
                    .retain(|(r, _, c), _| !(r == repo && c == chg));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn verify_signed_approval(
        &mut self,
        s_app: &CborValue,
        expected_repo: &str,
        expected_chg: &str,
        expected_branch: Option<&str>,
        frame_clock_ms: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<(String, String, String, Digest)> {
        let arr = s_app.as_array()?;
        if arr.len() != 3 {
            return Err(CoreError::InvalidSignature(
                "SignedApproval must have 3 fields".into(),
            ));
        }
        let app_cbor = arr[0].as_bytes()?;
        let auth = arr[1].as_array()?;
        let sig = Signature::from_cbor(&arr[2])?;
        let app_val = cbor_decode(app_cbor)?;
        let app = app_val.as_array()?;
        if app.len() != 12 || app[0].as_u64()? != 1 {
            return Err(CoreError::InvalidFrame(
                "ApprovalRecord must be 12-field v1 array".into(),
            ));
        }
        let arepo = app[1].as_text()?;
        let achg = app[2].as_text()?;
        let abranch = app[3].as_text()?;
        validate_segment_id(arepo)?;
        validate_segment_id(achg)?;
        validate_slash_id(abranch)?;
        let arev = Digest::from_cbor(&app[4])?;
        let _atree = Digest::from_cbor(&app[5])?;
        if !app[6].is_null() {
            let _ = Digest::from_cbor(&app[6])?;
        }
        let aactor = app[7].as_text()?;
        let asponsor = app[8].as_text()?;
        validate_segment_id(aactor)?;
        validate_segment_id(asponsor)?;
        let asp_kind = u8::try_from(app[9].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid approver_sponsor_kind".into()))?;
        if asp_kind > 1 {
            return Err(CoreError::InvalidFrame(
                "approver_sponsor_kind must be 0 or 1".into(),
            ));
        }
        validate_segment_id(app[10].as_text()?)?;
        let aat_ms = app[11].as_u64()?;
        if arepo != expected_repo
            || achg != expected_chg
            || expected_branch.is_some_and(|b| b != abranch)
            || self.identity.revoked_principals.contains(asponsor)
            || !(1..=frame_clock_ms).contains(&aat_ms)
            || self.identity.principal_kind.get(asponsor).copied() != Some(asp_kind)
        {
            return Err(CoreError::InvalidSignature(
                "ApprovalRecord repo/change/branch/sponsor/timestamp violation".into(),
            ));
        }
        if auth.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "ApprovalAuth must have 2 fields".into(),
            ));
        }
        match auth[0].as_u64()? {
            0 => {
                if aactor != asponsor {
                    return Err(CoreError::InvalidSignature(
                        "direct SignedApproval requires approver_actor == approver_sponsor".into(),
                    ));
                }
                let kid = Digest::from_cbor(&auth[1])?;
                if self.identity.revoked_keys.contains(&kid)
                    || !self
                        .identity
                        .principal_keys
                        .get(asponsor)
                        .is_some_and(|ks| ks.contains(&kid))
                {
                    return Err(CoreError::InvalidSignature(
                        "SignedApproval key revoked or not owned by sponsor".into(),
                    ));
                }
                let vk =
                    self.identity.keys.get(&kid).ok_or_else(|| {
                        CoreError::InvalidSignature("missing approval key".into())
                    })?;
                verifier.verify(vk, domains::APPROVAL, app_cbor, &sig)?;
            }
            1 => {
                let pair = auth[1].as_array()?;
                if pair.len() != 2 {
                    return Err(CoreError::InvalidSignature(
                        "ApprovalAuth::Delegated expects [token_chain, opened_rules]".into(),
                    ));
                }
                let repo_alg = self.repo_hash_algs[arepo];
                let repo_seed = self.repo_seeds[arepo];
                let verified = verify_token_chain(
                    &self.identity,
                    pair[0].as_array()?,
                    pair[1].as_array()?,
                    arepo,
                    &repo_seed,
                    repo_alg,
                    aat_ms,
                    Some(CapabilityVerb::Approve),
                    verifier,
                )?;
                let (_, holder_vk) = verified.leaf_holder.as_ref().ok_or_else(|| {
                    CoreError::InvalidSignature(
                        "delegated SignedApproval leaf token missing holder_key".into(),
                    )
                })?;
                if verified.actor_id != aactor || verified.sponsor_id != asponsor {
                    return Err(CoreError::InvalidSignature(
                        "delegated SignedApproval actor/sponsor mismatch".into(),
                    ));
                }
                verifier.verify(holder_vk, domains::APPROVAL, app_cbor, &sig)?;
                for (tid, bytes) in verified.presented_tokens {
                    self.identity.seen_presented_tokens.insert(tid, bytes);
                }
            }
            v => {
                return Err(CoreError::InvalidSignature(format!(
                    "unknown ApprovalAuth variant {v}"
                )));
            }
        }
        Ok((
            aactor.to_owned(),
            asponsor.to_owned(),
            abranch.to_owned(),
            arev,
        ))
    }

    fn apply_approve_revision(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("ApproveRevision requires scope_repo".into()))?;
        if !self.repos.contains(repo) {
            return Err(CoreError::InvalidFrame(format!("unknown repo {repo:?}")));
        }
        let body = body_val.as_array()?;
        if body.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "ApproveRevision expects 3 fields".into(),
            ));
        }
        let idem_k = body[1].as_text()?;
        if !(1..=256).contains(&idem_k.len()) {
            return Err(CoreError::InvalidFrame(
                "ApproveRevision idem_key length out of bounds".into(),
            ));
        }
        let app_outer = body[0].as_array()?;
        if app_outer.len() != 3 {
            return Err(CoreError::InvalidFrame("malformed SignedApproval".into()));
        }
        let dec = cbor_decode(app_outer[0].as_bytes()?)?;
        let dec_arr = dec.as_array()?;
        if dec_arr.len() != 12 {
            return Err(CoreError::InvalidFrame(
                "ApprovalRecord must have 12 fields".into(),
            ));
        }
        let chg = dec_arr[2].as_text()?.to_owned();
        let branch = dec_arr[3].as_text()?.to_owned();
        let (actor, sponsor, _, arev) =
            self.verify_signed_approval(&body[0], repo, &chg, Some(&branch), h_clock, verifier)?;
        self.check_idem_and_req_hash(Some(repo), 12, body, &actor, idem_k, &body[2])?;
        if !self
            .identity
            .has_any_role(Some(repo), &sponsor, ROLE_PERMS_APPROVE_LOG)
        {
            return Err(CoreError::InvalidSignature(
                "approver sponsor lacks approver role".into(),
            ));
        }
        if !self
            .revisions
            .contains_key(&(repo.to_owned(), arev.clone()))
        {
            return Err(CoreError::InvalidFrame(
                "ApproveRevision references unknown RevisionId".into(),
            ));
        }
        if let Some(ch) = self.train.changes.get_mut(&(repo.to_owned(), chg)) {
            ch.logged_approvals.insert(arev, ord);
            if ch.status == ChangeStatus::Ready && ch.has_live_approval_for_sole_head() {
                ch.status = ChangeStatus::Approved;
            }
        }
        Ok(())
    }

    fn apply_dispatch_job(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
    ) -> Result<()> {
        let repo = scope_repo.ok_or_else(|| {
            CoreError::InvalidFrame("DispatchStatefulJob requires scope_repo".into())
        })?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let body = body_val.as_array()?;
        if body.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "DispatchStatefulJob expects 2 fields".into(),
            ));
        }
        let origin = parse_job_origin_key(&body[0])?;
        let lease_inputs = body[1].as_array()?;
        let ext_op_id = validate_job_lease_inputs(lease_inputs, repo, repo_alg)?;
        if origin.repo_id != repo || origin.writer_epoch != h_ep {
            return Err(CoreError::InvalidFrame(
                "DispatchStatefulJob repo/epoch mismatch".into(),
            ));
        }
        if self.identity.revoked_runners.contains(&origin.runner_id)
            || self.identity.revoked_keys.contains(&origin.runner_key_id)
            || !self
                .identity
                .runner_keys
                .get(&origin.runner_id)
                .is_some_and(|ks| ks.contains(&origin.runner_key_id))
            || !self
                .identity
                .runner_repos
                .get(&origin.runner_id)
                .is_some_and(|rs| rs.contains(repo))
        {
            return Err(CoreError::InvalidSignature(
                "DispatchStatefulJob runner unknown, revoked, or unauthorized".into(),
            ));
        }
        if origin.request_hash.alg() != repo_alg {
            return Err(CoreError::InvalidFrame(
                "DispatchStatefulJob request_hash HashAlg mismatch".into(),
            ));
        }
        if origin.job_kind == 3 && ext_op_id.is_none() {
            return Err(CoreError::InvalidFrame(
                "ExternalEffect DispatchStatefulJob requires non-null external_op_id".into(),
            ));
        }
        if origin.job_kind == 3 {
            let ext_bytes = ext_op_id.as_ref().expect("checked").bytes().to_vec();
            if let Some(prev_list) = self
                .external_op_attempts
                .get(&(repo.to_owned(), ext_bytes.clone()))
            {
                for &(pk, ref pjk, patt) in prev_list {
                    let prev_d =
                        self.dispatched_jobs
                            .get(&(repo.to_owned(), pk, pjk.clone(), patt));
                    if prev_d.and_then(|d| d.terminal_kind) != Some(3) {
                        return Err(CoreError::InvalidFrame(
                            "ExternalEffect external_op_id already dispatched without NeverStarted"
                                .into(),
                        ));
                    }
                }
            }
        }
        let mut pre_vec = Vec::with_capacity(4 + lease_inputs.len());
        pre_vec.push(CborValue::Uint(1));
        pre_vec.push(CborValue::Text(repo.to_owned()));
        pre_vec.push(CborValue::Uint(u64::from(origin.job_kind)));
        pre_vec.push(CborValue::Text(origin.job_key.clone()));
        pre_vec.extend(lease_inputs.iter().cloned());
        let want_jreq = domain_digest(
            repo_alg,
            domains::JOB_REQ,
            &cbor_encode(&CborValue::Array(pre_vec))?,
        );
        if want_jreq != origin.request_hash {
            return Err(CoreError::InvalidFrame(
                "DispatchStatefulJob request_hash disagrees with lease_inputs".into(),
            ));
        }
        let jkey = (
            repo.to_owned(),
            origin.job_kind,
            origin.job_key.clone(),
            origin.attempt_id,
        );
        if self.dispatched_jobs.contains_key(&jkey) || self.settled_attempts.contains(&jkey) {
            return Err(CoreError::InvalidFrame(
                "duplicate DispatchStatefulJob attempt".into(),
            ));
        }
        if origin.job_kind == 3 {
            let ext_bytes = ext_op_id.as_ref().expect("checked").bytes().to_vec();
            self.external_op_attempts
                .entry((repo.to_owned(), ext_bytes))
                .or_default()
                .push((origin.job_kind, origin.job_key, origin.attempt_id));
        }
        self.dispatched_jobs.insert(
            jkey,
            ReplayDispatchedJob {
                ordinal: ord,
                clock_ms: h_clock,
                runner_id: origin.runner_id,
                runner_key_id: origin.runner_key_id,
                request_hash: origin.request_hash,
                external_op_id: ext_op_id,
                terminal_kind: None,
            },
        );
        Ok(())
    }

    fn apply_record_settlement(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
    ) -> Result<()> {
        let repo = scope_repo.ok_or_else(|| {
            CoreError::InvalidFrame("RecordSettlement requires scope_repo".into())
        })?;
        if !self.repos.contains(repo) {
            return Err(CoreError::InvalidFrame(format!("unknown repo {repo:?}")));
        }
        let body = body_val.as_array()?;
        if body.len() != 6 {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement expects 6 fields".into(),
            ));
        }
        let sid = Digest::from_cbor(&body[0])?;
        let origin = parse_job_origin_key(&body[1])?;
        let tkind = u8::try_from(body[2].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid terminal_kind".into()))?;
        if tkind > 3 {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement terminal_kind outside 0..=3".into(),
            ));
        }
        let rid = if body[3].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&body[3])?)
        };
        if !body[4].is_null() {
            validate_queue_target(&body[4], repo)?;
        }
        let added = body[5].as_array()?;
        if added.len() > 256 {
            return Err(CoreError::InvalidPack(
                "RecordSettlement added_packs exceeds 256".into(),
            ));
        }
        if origin.repo_id != repo
            || origin.writer_epoch > h_ep
            || self.identity.revoked_runners.contains(&origin.runner_id)
            || self.identity.revoked_keys.contains(&origin.runner_key_id)
            || !self
                .identity
                .runner_keys
                .get(&origin.runner_id)
                .is_some_and(|ks| ks.contains(&origin.runner_key_id))
            || !self
                .identity
                .runner_repos
                .get(&origin.runner_id)
                .is_some_and(|rs| rs.contains(repo))
        {
            return Err(CoreError::InvalidSignature(
                "RecordSettlement runner/epoch/key revoked or unauthorized".into(),
            ));
        }
        if rid.is_some() != (tkind == 0) {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement receipt_id must be present iff terminal_kind == 0".into(),
            ));
        }
        let jkey = (
            repo.to_owned(),
            origin.job_kind,
            origin.job_key.clone(),
            origin.attempt_id,
        );
        if !self.settled_attempts.insert(jkey.clone()) {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement attempt already settled".into(),
            ));
        }
        if let Some(dj) = self.dispatched_jobs.get_mut(&jkey) {
            dj.terminal_kind = Some(tkind);
        }
        for pm in added {
            self.register_added_pack(repo, pm, h_ep)?;
        }
        if let Some(ref receipt_id) = rid {
            self.evidence_signers.insert(
                (repo.to_owned(), receipt_id.clone()),
                (origin.runner_id.clone(), origin.runner_key_id.clone()),
            );
            self.receipts.insert(
                (repo.to_owned(), receipt_id.clone()),
                ReplayReceipt {
                    ordinal: ord,
                    runner_id: origin.runner_id.clone(),
                    runner_key_id: origin.runner_key_id.clone(),
                    job_kind: origin.job_kind,
                    job_key: origin.job_key.clone(),
                    settlement_id: sid.clone(),
                },
            );
        }
        self.evidence_signers.insert(
            (repo.to_owned(), sid.clone()),
            (origin.runner_id.clone(), origin.runner_key_id.clone()),
        );
        self.settlements.insert(
            (repo.to_owned(), sid),
            ReplaySettlement {
                ordinal: ord,
                runner_id: origin.runner_id,
                runner_key_id: origin.runner_key_id,
                job_kind: origin.job_kind,
                job_key: origin.job_key,
                terminal_kind: tkind,
                receipt_id: rid,
            },
        );
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_qualify_scope(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("QualifyScope requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 17 {
            return Err(CoreError::InvalidFrame(
                "QualifyScope expects 17 fields".into(),
            ));
        }
        let chk = body[0].as_text()?;
        validate_scoped_id(chk)?;
        let cspec = Digest::from_cbor(&body[1])?;
        let plat = body[2].as_text()?;
        validate_segment_id(plat)?;
        let assur = u8::try_from(body[3].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid assurance".into()))?;
        if assur > 1 {
            return Err(CoreError::InvalidFrame(
                "QualifyScope assurance outside 0..=1".into(),
            ));
        }
        let trev = Digest::from_cbor(&body[4])?;
        let ttree = Digest::from_cbor(&body[5])?;
        let sr = Digest::from_cbor(&body[6])?;
        let wr = Digest::from_cbor(&body[7])?;
        let ns = Digest::from_cbor(&body[8])?;
        let neg_tree = Digest::from_cbor(&body[9])?;
        let sub_str = body[10].as_text()?;
        if !(1..=1024).contains(&sub_str.len()) || neg_tree == ttree {
            return Err(CoreError::InvalidFrame(
                "QualifyScope diagnostic substring or negative tree invalid".into(),
            ));
        }
        let actor = body[12].as_text()?;
        let sponsor = body[13].as_text()?;
        let idem_k = body[14].as_text()?;
        let rhash = self.check_idem_and_req_hash(Some(repo), 15, body, actor, idem_k, &body[15])?;
        let (req_verb, req_roles) = operation_permission(OperationKind::QualifyScope);
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            15,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[16],
            h_clock,
            req_verb,
            req_roles,
            false,
            h_node,
            verifier,
        )?;
        self.record_presented_tokens(&auth);
        self.verify_pinned_packs(repo, &body[11], 256, filter_repo)?;

        if filter_repo.is_none_or(|f| f == repo) {
            let trev_rec = self
                .revisions
                .get(&(repo.to_owned(), trev))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("QualifyScope unknown transition_rev".into())
                })?;
            if trev_rec.tree_id != ttree {
                return Err(CoreError::InvalidFrame(
                    "QualifyScope transition_rev tree_id mismatch".into(),
                ));
            }
            let r_strict = self
                .receipts
                .get(&(repo.to_owned(), sr.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("QualifyScope missing strict receipt".into())
                })?;
            let r_whole = self
                .receipts
                .get(&(repo.to_owned(), wr.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("QualifyScope missing whole receipt".into())
                })?;
            let s_neg = self
                .settlements
                .get(&(repo.to_owned(), ns.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("QualifyScope missing negative settlement".into())
                })?;
            if r_strict.ordinal >= ord
                || r_whole.ordinal >= ord
                || s_neg.ordinal >= ord
                || r_strict.job_key != chk
                || r_whole.job_key != chk
                || s_neg.job_key != chk
                || s_neg.terminal_kind != 1
            {
                return Err(CoreError::InvalidFrame(
                    "QualifyScope evidence ordering, check_id, or negative terminal_kind mismatch"
                        .into(),
                ));
            }
            for (sk, rn) in [
                (&r_strict.runner_key_id, &r_strict.runner_id),
                (&r_whole.runner_key_id, &r_whole.runner_id),
                (&s_neg.runner_key_id, &s_neg.runner_id),
            ] {
                if self.identity.revoked_keys.contains(sk)
                    || self.identity.revoked_runners.contains(rn)
                    || !self
                        .identity
                        .runner_repos
                        .get(rn)
                        .is_some_and(|rs| rs.contains(repo))
                    || self.identity.runner_info.get(rn) != Some(&(plat.to_owned(), assur))
                {
                    return Err(CoreError::InvalidSignature(
                        "QualifyScope control runner revoked, unauthorized, or platform/assurance mismatch"
                            .into(),
                    ));
                }
            }
            let mut qual_deps = Vec::new();
            for (dig, is_fail) in [(&sr, false), (&wr, false), (&ns, true)] {
                qual_deps.push(FootprintKey::RepoTaint(repo.to_owned(), None));
                qual_deps.push(if is_fail {
                    FootprintKey::RepoSettlement(repo.to_owned(), dig.clone())
                } else {
                    FootprintKey::RepoReceipt(repo.to_owned(), Some(dig.clone()))
                });
                if let Some((rn, rk)) = self.evidence_signers.get(&(repo.to_owned(), dig.clone())) {
                    qual_deps.extend(runner_evidence_reads(repo, rn, rk));
                }
            }
            let qkey = (
                repo.to_owned(),
                chk.to_owned(),
                cspec.clone(),
                plat.to_owned(),
                assur,
            );
            self.scope_qual_footprints.insert(
                qkey.clone(),
                (
                    FootprintKey::RepoScopeQual(
                        repo.to_owned(),
                        chk.to_owned(),
                        cspec,
                        plat.to_owned(),
                        assur,
                    ),
                    qual_deps,
                ),
            );
            self.scope_quals
                .insert(qkey, self.repo_taint_epoch.get(repo).copied().unwrap_or(0));
        }
        Ok(())
    }

    fn apply_queue_transition(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("QueueTransition requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 6 {
            return Err(CoreError::InvalidFrame(
                "QueueTransition expects 6 fields".into(),
            ));
        }
        let op = body[0].as_array()?;
        if op.len() != 2 {
            return Err(CoreError::InvalidFrame("QueueOp expects 2 elements".into()));
        }
        let op_kind = op[0].as_u64()?;
        let op_args = op[1].as_array()?;
        let actor = body[1].as_text()?;
        let sponsor = body[2].as_text()?;
        let idem_k = body[3].as_text()?;
        let rhash = self.check_idem_and_req_hash(Some(repo), 16, body, actor, idem_k, &body[4])?;
        let allow_auto = op_kind != 1;
        let (req_verb, req_roles) = operation_permission(OperationKind::QueueTransition);
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            16,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[5],
            h_clock,
            req_verb,
            req_roles,
            allow_auto,
            h_node,
            verifier,
        )?;
        let saved_caller_reads = if matches!(auth, VerifiedCallerAuth::WriterAutonomous) {
            Vec::new()
        } else {
            caller_auth_reads(self, &body[5], actor, sponsor, repo, req_roles)?
        };
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        let enqueued_by = match &auth {
            VerifiedCallerAuth::DirectPrincipal { signer_key_id } => Some(EnqueuedBy {
                sponsor_id: sponsor.to_owned(),
                actors: vec![actor.to_owned()],
                key_ids: vec![signer_key_id.clone()],
                token_ids: Vec::new(),
                issuer_ids: Vec::new(),
            }),
            VerifiedCallerAuth::DelegatedToken(tok) => {
                let mut key_ids = vec![tok.root_issuer_key_id.clone()];
                key_ids.extend(tok.chain_holder_keys.iter().cloned());
                Some(EnqueuedBy {
                    sponsor_id: tok.sponsor_id.clone(),
                    actors: tok.chain_actors.clone(),
                    key_ids,
                    token_ids: tok.chain_token_ids.clone(),
                    issuer_ids: vec![tok.root_issuer_id.clone()],
                })
            }
            VerifiedCallerAuth::WriterAutonomous => None,
        };
        self.record_presented_tokens(&auth);

        match op_kind {
            0 => {
                if op_args.len() != 6 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::Enqueue expects 6 args".into(),
                    ));
                }
                let qadm_id = QueueAdmissionId::new(PositiveSqlInt::new(op_args[0].as_u64()?)?);
                let branch = op_args[1].as_text()?.to_owned();
                let change_id = op_args[2].as_text()?.to_owned();
                let expected_rev = Digest::from_cbor(&op_args[3])?;
                let depends_on_change = if op_args[4].is_null() {
                    None
                } else {
                    Some(op_args[4].as_text()?.to_owned())
                };
                let co_land_group = if op_args[5].is_null() {
                    None
                } else {
                    let g = op_args[5].as_array()?;
                    if g.len() != 4 {
                        return Err(CoreError::InvalidFrame(
                            "CoLandGroupSpec expects 4 fields".into(),
                        ));
                    }
                    let nonce: [u8; 32] = g[1].as_bytes()?.try_into().map_err(|_| {
                        CoreError::InvalidFrame("CoLandGroupSpec nonce must be 32 B".into())
                    })?;
                    let expected_repos = u8::try_from(g[2].as_u64()?).map_err(|_| {
                        CoreError::InvalidFrame("expected_repos out of range".into())
                    })?;
                    Some(CoLandGroupSpec {
                        group_id: FixedUlid::parse(g[0].as_text()?)?,
                        member_nonce: nonce,
                        expected_repos,
                        group_commit: Digest::from_cbor(&g[3])?,
                    })
                };
                self.train.enqueue(EnqueueParams {
                    repo_id: repo.to_owned(),
                    branch: branch.clone(),
                    change_id: change_id.clone(),
                    qadm_id,
                    expected_rev,
                    depends_on_change,
                    co_land_group,
                    is_writer_autonomous: is_writer_auto,
                    auto_enqueue_enabled: true,
                    auto_base_chain_landed: true,
                    enqueued_by,
                })?;
                if !saved_caller_reads.is_empty() {
                    self.queue_caller_reads
                        .insert((repo.to_owned(), branch, change_id), saved_caller_reads);
                }
            }
            1 => {
                if op_args.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::Withdraw expects 2 args".into(),
                    ));
                }
                let br = op_args[0].as_text()?;
                let chg = op_args[1].as_text()?;
                self.train.withdraw(repo, br, chg, is_writer_auto)?;
                self.queue_caller_reads
                    .remove(&(repo.to_owned(), br.to_owned(), chg.to_owned()));
            }
            2 => {
                if op_args.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::EvictToNeedsRepair expects 4 args".into(),
                    ));
                }
                let br = op_args[0].as_text()?;
                let chg = op_args[1].as_text()?;
                let qadm_id = QueueAdmissionId::new(PositiveSqlInt::new(op_args[2].as_u64()?)?);
                self.train.evict_to_needs_repair(repo, br, chg, qadm_id)?;
                self.queue_caller_reads
                    .remove(&(repo.to_owned(), br.to_owned(), chg.to_owned()));
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown QueueOp variant {op_kind}"
                )));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_and_stage_commit_landing(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<(FixedUlid, RepoCommitLanding)> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("CommitLanding requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 7 {
            return Err(CoreError::InvalidFrame(
                "CommitLanding expects 7 fields".into(),
            ));
        }
        let lg_id = FixedUlid::parse(body[0].as_text()?)?;
        let win = body[1].as_array()?;
        if win.len() != 12 {
            return Err(CoreError::InvalidFrame(
                "CommitLanding window expects 12 fields".into(),
            ));
        }
        let w_repo = win[0].as_text()?;
        if w_repo != repo {
            return Err(CoreError::InvalidFrame(
                "CommitLanding window repo_id != scope_repo".into(),
            ));
        }
        let branch = win[1].as_text()?;
        validate_slash_id(branch)?;
        let exp_tip = if win[2].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&win[2])?)
        };
        let cur_tip = self.branch_tips.get(&(repo.to_owned(), branch.to_owned()));
        if cur_tip != exp_tip.as_ref() {
            return Err(CoreError::protocol(
                "ERR_BRANCH_TIP_MISMATCH",
                "CommitLanding expected_tip disagrees with BranchTip",
            ));
        }
        let actor = body[2].as_text()?;
        let sponsor = body[3].as_text()?;
        let idem_k = body[4].as_text()?;
        let rhash = self.check_idem_and_req_hash(Some(repo), 17, body, actor, idem_k, &body[5])?;
        let (req_verb, req_roles) = operation_permission(OperationKind::CommitLanding {
            is_revert: !win[11].is_null(),
        });
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            17,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[6],
            h_clock,
            req_verb,
            req_roles,
            true,
            h_node,
            verifier,
        )?;
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        self.record_presented_tokens(&auth);
        self.verify_pinned_packs(repo, &win[9], 512, filter_repo)?;

        // Verify all evidence receipts exist prior to landing.
        for er in win[6].as_array()? {
            let rid = Digest::from_cbor(er)?;
            let rec = self.receipts.get(&(repo.to_owned(), rid)).ok_or_else(|| {
                CoreError::InvalidFrame("CommitLanding references unknown evidence receipt".into())
            })?;
            if rec.ordinal >= ord {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding evidence receipt not committed prior to landing".into(),
                ));
            }
        }

        // Verify every landed item's SignedApproval PQC signature and revision binding.
        let raw_items = win[5].as_array()?;
        let mut items = Vec::with_capacity(raw_items.len());
        for raw_it in raw_items {
            let it = raw_it.as_array()?;
            if it.len() != 9 {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding item expects 9 fields".into(),
                ));
            }
            let chg = it[0].as_text()?;
            validate_segment_id(chg)?;
            let rev_id = Digest::from_cbor(&it[2])?;
            let landed_at_ms = it[7].as_u64()?;
            let (_, _, _, _) =
                self.verify_signed_approval(&it[1], repo, chg, Some(branch), h_clock, verifier)?;
            items.push(CommitLandingItem {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                landed_at_ms,
            });
        }

        // Bump repo_taint_epoch if a RetractRecord is attached.
        if !win[11].is_null() {
            let rr = win[11].as_array()?;
            if rr.len() != 4 {
                return Err(CoreError::InvalidFrame(
                    "RetractRecord expects 4 fields".into(),
                ));
            }
            let cur = self.repo_taint_epoch.get(repo).copied().unwrap_or(0);
            self.repo_taint_epoch.insert(repo.to_owned(), cur + 1);
        }

        Ok((
            lg_id,
            RepoCommitLanding {
                repo_id: repo.to_owned(),
                repo_alg,
                branch: branch.to_owned(),
                is_writer_autonomous: is_writer_auto,
                auto_land_enabled: true,
                items,
            },
        ))
    }

    fn apply_release_lifecycle(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo.ok_or_else(|| {
            CoreError::InvalidFrame("ReleaseLifecycle requires scope_repo".into())
        })?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "ReleaseLifecycle expects [variant, payload]".into(),
            ));
        }
        let sub = body[1].as_array()?;
        match body[0].as_u64()? {
            0 => {
                if sub.len() != 7 {
                    return Err(CoreError::InvalidFrame(
                        "PublishRelease expects 7 fields".into(),
                    ));
                }
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem_k = sub[4].as_text()?;
                let rhash =
                    self.check_idem_and_req_hash(Some(repo), 18, body, actor, idem_k, &sub[5])?;
                let (req_verb, req_roles) = operation_permission(OperationKind::PublishRelease);
                let auth = verify_caller_auth(
                    &self.identity,
                    repo,
                    &repo_seed,
                    repo_alg,
                    18,
                    actor,
                    sponsor,
                    idem_k,
                    &rhash,
                    &sub[6],
                    h_clock,
                    req_verb,
                    req_roles,
                    false,
                    h_node,
                    verifier,
                )?;
                self.record_presented_tokens(&auth);
                self.verify_pinned_packs(repo, &sub[1], 512, filter_repo)?;

                let b = sub[0].as_array()?;
                if b.len() != 13 || b[0].as_u64()? != 1 {
                    return Err(CoreError::InvalidFrame(
                        "ReleaseBundle must be 13-field v1 array".into(),
                    ));
                }
                if b[1].as_text()? != repo {
                    return Err(CoreError::InvalidFrame(
                        "ReleaseBundle repo_id != scope_repo".into(),
                    ));
                }
                let rel_id = FixedUlid::parse(b[2].as_text()?)?;
                if !self.seen_release_ids.insert(rel_id.as_str().to_owned()) {
                    return Err(CoreError::InvalidFrame("duplicate release_id".into()));
                }
                let track = b[3].as_text()?;
                validate_segment_id(track)?;
                let rev_id = Digest::from_cbor(&b[4])?;
                let tree_id = Digest::from_cbor(&b[5])?;
                let build_rid = Digest::from_cbor(&b[7])?;
                if !self
                    .all_landed_in_repo
                    .get(repo)
                    .is_some_and(|s| s.contains(&rev_id))
                {
                    return Err(CoreError::InvalidFrame(
                        "PublishRelease revision is not landed in repository".into(),
                    ));
                }
                if !self
                    .receipts
                    .contains_key(&(repo.to_owned(), build_rid.clone()))
                {
                    return Err(CoreError::InvalidFrame(
                        "PublishRelease build_receipt_id unknown".into(),
                    ));
                }
                let raw_checks = b[12].as_array()?;
                if raw_checks.len() > 128 {
                    return Err(CoreError::InvalidFrame(
                        "required_release_checks exceeds 128".into(),
                    ));
                }
                let mut required_release_checks = Vec::with_capacity(raw_checks.len());
                for c in raw_checks {
                    let s = c.as_text()?;
                    validate_scoped_id(s)?;
                    required_release_checks.push(s.to_owned());
                }
                self.releases.insert(
                    (repo.to_owned(), rel_id.as_str().to_owned()),
                    ReplayRelease {
                        release_id: rel_id,
                        track: track.to_owned(),
                        revision_id: rev_id,
                        tree_id,
                        build_receipt_id: build_rid,
                        required_release_checks,
                        status: 0,
                    },
                );
            }
            1 => {
                if sub.len() != 3 {
                    return Err(CoreError::InvalidFrame(
                        "PromoteOrFailRelease expects 3 fields".into(),
                    ));
                }
                let rel_id_str = sub[0].as_text()?;
                FixedUlid::parse(rel_id_str)?;
                let new_status = u8::try_from(sub[1].as_u64()?)
                    .map_err(|_| CoreError::InvalidFrame("invalid release status".into()))?;
                if !(1..=2).contains(&new_status) {
                    return Err(CoreError::InvalidFrame(
                        "PromoteOrFailRelease new_status must be 1 (Verified) or 2 (FailedChecks)"
                            .into(),
                    ));
                }
                let ev_ids = sub[2].as_array()?;
                let rkey = (repo.to_owned(), rel_id_str.to_owned());
                let rel = self
                    .releases
                    .get(&rkey)
                    .ok_or_else(|| {
                        CoreError::InvalidFrame("PromoteOrFailRelease unknown release_id".into())
                    })?
                    .clone();
                if rel.status != 0 {
                    return Err(CoreError::InvalidFrame(
                        "PromoteOrFailRelease requires PendingChecks status".into(),
                    ));
                }
                if new_status == 1 {
                    if ev_ids.len() != rel.required_release_checks.len() {
                        return Err(CoreError::InvalidFrame(
                            "PromoteOrFailRelease(Verified) evidence count != required_release_checks"
                                .into(),
                        ));
                    }
                    for (raw_ev, req_chk) in ev_ids.iter().zip(rel.required_release_checks.iter()) {
                        let ev_dig = Digest::from_cbor(raw_ev)?;
                        let rec =
                            self.receipts
                                .get(&(repo.to_owned(), ev_dig))
                                .ok_or_else(|| {
                                    CoreError::InvalidFrame(
                                        "PromoteOrFailRelease(Verified) missing receipt".into(),
                                    )
                                })?;
                        if rec.job_key != *req_chk {
                            return Err(CoreError::InvalidFrame(
                                "PromoteOrFailRelease(Verified) receipt check_id mismatch".into(),
                            ));
                        }
                    }
                } else {
                    if !(1..=128).contains(&ev_ids.len()) {
                        return Err(CoreError::InvalidFrame(
                            "PromoteOrFailRelease(FailedChecks) requires 1..=128 failing settlements"
                                .into(),
                        ));
                    }
                    for raw_ev in ev_ids {
                        let sid = Digest::from_cbor(raw_ev)?;
                        let st =
                            self.settlements
                                .get(&(repo.to_owned(), sid))
                                .ok_or_else(|| {
                                    CoreError::InvalidFrame(
                                        "PromoteOrFailRelease(FailedChecks) missing settlement"
                                            .into(),
                                    )
                                })?;
                        if st.terminal_kind != 1 {
                            return Err(CoreError::InvalidFrame(
                                "PromoteOrFailRelease(FailedChecks) requires failing settlement"
                                    .into(),
                            ));
                        }
                    }
                }
                self.releases.get_mut(&rkey).expect("exists").status = new_status;
            }
            v => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown ReleaseLifecycle variant {v}"
                )));
            }
        }
        Ok(())
    }

    fn apply_sequence_event(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("SequenceEvent requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "SequenceEvent expects [variant, payload]".into(),
            ));
        }
        let sub = body[1].as_array()?;
        match body[0].as_u64()? {
            0 => {
                if sub.len() != 7 {
                    return Err(CoreError::InvalidFrame(
                        "IssueSequence expects 7 fields".into(),
                    ));
                }
                let sname = sub[0].as_text()?;
                validate_slash_id(sname)?;
                let val = PositiveSqlInt::new(sub[1].as_u64()?)?.get();
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem_k = sub[4].as_text()?;
                let rhash =
                    self.check_idem_and_req_hash(Some(repo), 19, body, actor, idem_k, &sub[5])?;
                let (req_verb, req_roles) = operation_permission(OperationKind::IssueSequence);
                let auth = verify_caller_auth(
                    &self.identity,
                    repo,
                    &repo_seed,
                    repo_alg,
                    19,
                    actor,
                    sponsor,
                    idem_k,
                    &rhash,
                    &sub[6],
                    h_clock,
                    req_verb,
                    req_roles,
                    false,
                    h_node,
                    verifier,
                )?;
                self.record_presented_tokens(&auth);
                let prev = self
                    .sequences
                    .get(&(repo.to_owned(), sname.to_owned()))
                    .copied()
                    .unwrap_or(0);
                if val != prev + 1 {
                    return Err(CoreError::InvalidFrame(format!(
                        "IssueSequence non-consecutive {val} after {prev}"
                    )));
                }
                self.sequences
                    .insert((repo.to_owned(), sname.to_owned()), val);
            }
            1 => {
                if sub.len() != 9 {
                    return Err(CoreError::InvalidFrame(
                        "RecordIrreversibleEffect expects 9 fields".into(),
                    ));
                }
                let ikey_arr = sub[0].as_array()?;
                if ikey_arr.len() != 4 || ikey_arr[0].as_text()? != repo {
                    return Err(CoreError::InvalidFrame(
                        "IrreversibleStateKey malformed or repo mismatch".into(),
                    ));
                }
                let scope_target = if ikey_arr[1].is_null() {
                    None
                } else {
                    let t = ikey_arr[1].as_text()?;
                    validate_segment_id(t)?;
                    Some(t.to_owned())
                };
                let domain = u8::try_from(ikey_arr[2].as_u64()?)
                    .map_err(|_| CoreError::InvalidFrame("invalid effect domain".into()))?;
                if domain > 4 {
                    return Err(CoreError::InvalidFrame(
                        "IrreversibleStateKey domain outside 0..=4".into(),
                    ));
                }
                let skey = ikey_arr[3].as_text()?;
                validate_slash_id(skey)?;
                let edig = Digest::from_cbor(&sub[1])?;
                if !sub[2].is_null() {
                    let rel_id = sub[2].as_text()?;
                    FixedUlid::parse(rel_id)?;
                    if !self
                        .releases
                        .contains_key(&(repo.to_owned(), rel_id.to_owned()))
                    {
                        return Err(CoreError::InvalidFrame(
                            "RecordIrreversibleEffect references unknown release_id".into(),
                        ));
                    }
                }
                if !sub[3].is_null() {
                    let ext = Digest::from_cbor(&sub[3])?;
                    if ext.alg() != repo_alg {
                        return Err(CoreError::InvalidFrame(
                            "RecordIrreversibleEffect external_op_id HashAlg mismatch".into(),
                        ));
                    }
                }
                let actor = sub[4].as_text()?;
                let sponsor = sub[5].as_text()?;
                let idem_k = sub[6].as_text()?;
                let rhash =
                    self.check_idem_and_req_hash(Some(repo), 19, body, actor, idem_k, &sub[7])?;
                let (req_verb, req_roles) =
                    operation_permission(OperationKind::RecordIrreversibleEffect);
                let auth = verify_caller_auth(
                    &self.identity,
                    repo,
                    &repo_seed,
                    repo_alg,
                    19,
                    actor,
                    sponsor,
                    idem_k,
                    &rhash,
                    &sub[8],
                    h_clock,
                    req_verb,
                    req_roles,
                    false,
                    h_node,
                    verifier,
                )?;
                self.record_presented_tokens(&auth);
                let ikey = (repo.to_owned(), scope_target, domain, skey.to_owned());
                if self.irreversible_states.contains_key(&ikey) {
                    return Err(CoreError::InvalidFrame(
                        "duplicate IrreversibleStateKey".into(),
                    ));
                }
                self.irreversible_states.insert(ikey, edig);
            }
            v => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown SequenceEvent variant {v}"
                )));
            }
        }
        Ok(())
    }

    fn apply_redact_content(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("RedactContent requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let body = body_val.as_array()?;
        if body.len() != 5 {
            return Err(CoreError::InvalidFrame(
                "RedactContent expects 5 fields".into(),
            ));
        }
        let t_mids = body[0].as_array()?;
        let rep_packs = body[1].as_array()?;
        let ret_refs = body[2].as_array()?;
        let rcode = body[3].as_u64()?;
        let votes = body[4].as_array()?;
        if rcode > 3
            || !(1..=256).contains(&t_mids.len())
            || !(1..=64).contains(&rep_packs.len())
            || !(1..=256).contains(&ret_refs.len())
            || !(1..=64).contains(&votes.len())
        {
            return Err(CoreError::InvalidFrame(
                "RedactContent bounds violation".into(),
            ));
        }
        let expected_vote_body = cbor_encode(&CborValue::Array(vec![
            CborValue::Text(repo.to_owned()),
            body[0].clone(),
            body[1].clone(),
            body[2].clone(),
            body[3].clone(),
        ]))?;
        let need = self.identity.live_global_admins().len().clamp(1, 2);
        let mut voters = BTreeSet::new();
        for vcmd in votes {
            let cmd = verify_signed_admin_cmd(
                &self.identity,
                vcmd,
                20,
                h_ep,
                h_clock,
                None,
                None,
                verifier,
            )?;
            if cbor_encode(&cmd.cmd_body)? != expected_vote_body {
                return Err(CoreError::InvalidSignature(
                    "RedactContent vote payload mismatch".into(),
                ));
            }
            let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
            self.record_idem(Some(repo), &cmd.sponsor_id, &cmd.idem_key, req_h)?;
            voters.insert(cmd.sponsor_id);
        }
        if voters.len() < need {
            return Err(CoreError::InvalidSignature(
                "RedactContent GlobalAdmin quorum not met".into(),
            ));
        }

        let mut parsed_rrefs = Vec::with_capacity(ret_refs.len());
        for rr_val in ret_refs {
            let rr = RetiredPackRef::from_cbor(rr_val)?;
            if rr.repo_id.as_str() != repo {
                return Err(CoreError::InvalidPack(
                    "RedactContent RetiredPackRef cross-repo mismatch".into(),
                ));
            }
            let apm = self
                .active_packs
                .get(repo)
                .and_then(|m| m.get(&rr.physical_key))
                .ok_or_else(|| {
                    CoreError::InvalidPack(format!(
                        "RedactContent retiring non-active pack {:?}",
                        rr.physical_key
                    ))
                })?;
            if (rr.pack_kind, rr.hash_alg, &rr.widx_digest)
                != (apm.pack_kind, apm.hash_alg, &apm.widx_digest)
            {
                return Err(CoreError::InvalidPack(
                    "RedactContent RetiredPackRef widx_digest disagrees with CatalogedPackMeta"
                        .into(),
                ));
            }
            parsed_rrefs.push(rr);
        }

        for pm_val in rep_packs {
            self.register_added_pack(repo, pm_val, h_ep)?;
        }
        for rr in parsed_rrefs {
            if let Some(m) = self.active_packs.get_mut(repo) {
                m.remove(&rr.physical_key);
            }
            self.retired_refs.push(rr);
        }

        let repo_seg = SegmentId::parse(repo)?;
        let ord_sql = BoundedSqlInt::new(ord)?;
        let rset = self
            .live_redacted_by_repo
            .entry(repo.to_owned())
            .or_default();
        for tm_val in t_mids {
            let tm = Digest::from_cbor(tm_val)?;
            if tm.alg() != repo_alg {
                return Err(CoreError::InvalidPack(
                    "RedactContent target HashAlg mismatch".into(),
                ));
            }
            if self.revisions.contains_key(&(repo.to_owned(), tm.clone()))
                || self
                    .settlements
                    .contains_key(&(repo.to_owned(), tm.clone()))
                || self.receipts.contains_key(&(repo.to_owned(), tm.clone()))
            {
                return Err(CoreError::InvalidPack(
                    "RedactContent forbidden on RevisionHeader, Settlement, or Receipt".into(),
                ));
            }
            rset.insert(tm.bytes().to_vec());
            self.redacted_log.push(RedactedDigestEntry {
                repo_id: repo_seg.clone(),
                digest: tm,
                redacted_at_ordinal: ord_sql,
            });
        }
        let cur_taint = self.repo_taint_epoch.get(repo).copied().unwrap_or(0);
        self.repo_taint_epoch.insert(repo.to_owned(), cur_taint + 1);
        Ok(())
    }

    fn apply_module_event(
        &mut self,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let body = body_val.as_array()?;
        if body.len() != 8 {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent expects 8 fields".into(),
            ));
        }
        let m_ns = body[0].as_text()?;
        validate_segment_id(m_ns)?;
        let m_ver = body[1].as_u64()?;
        if m_ver > 65_535 {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent schema_ver exceeds u16".into(),
            ));
        }
        let m_key = body[2].as_text()?;
        validate_slash_id(m_key)?;
        let m_pay = body[3].as_bytes()?;
        if m_pay.len() > 65_536 {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent payload exceeds 64 KiB".into(),
            ));
        }
        if !m_pay.is_empty() {
            let _ = cbor_decode(m_pay)?;
        }
        let m_added = body[4].as_array()?;
        let m_retired = body[5].as_array()?;
        if m_added.len() > 128 || m_retired.len() > 256 {
            return Err(CoreError::InvalidPack(
                "ModuleEvent pack/retirement bounds violation".into(),
            ));
        }
        let m_idem = body[6].as_text()?;
        if !(1..=256).contains(&m_idem.len()) {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent idem_key length out of bounds".into(),
            ));
        }
        if scope_repo.is_none()
            && (!m_added.is_empty() || !m_retired.is_empty() || !body[7].is_null())
        {
            return Err(CoreError::InvalidFrame(
                "global ModuleEvent cannot attach/retire packs or carry repo token auth".into(),
            ));
        }
        if !body[7].is_null() {
            let repo = scope_repo.expect("checked above");
            let repo_alg = *self
                .repo_hash_algs
                .get(repo)
                .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
            let repo_seed = self.repo_seeds[repo];
            let m_auth = body[7].as_array()?;
            if m_auth.len() != 3 {
                return Err(CoreError::InvalidSignature(
                    "ModuleEvent auth expects [token_chain, opened_rules, sig]".into(),
                ));
            }
            let sig = Signature::from_cbor(&m_auth[2])?;
            let (req_verb, req_roles) = operation_permission(OperationKind::ModuleEvent);
            let verified = verify_token_chain(
                &self.identity,
                m_auth[0].as_array()?,
                m_auth[1].as_array()?,
                repo,
                &repo_seed,
                repo_alg,
                h_clock,
                Some(req_verb),
                verifier,
            )?;
            if !self
                .identity
                .has_any_role(Some(repo), &verified.sponsor_id, req_roles)
            {
                return Err(CoreError::InvalidSignature(
                    "ModuleEvent token sponsor lacks module role".into(),
                ));
            }
            let (_, holder_vk) = verified.leaf_holder.as_ref().ok_or_else(|| {
                CoreError::InvalidSignature("ModuleEvent leaf token missing holder_key".into())
            })?;
            let preimage = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Text(repo.to_owned()),
                body[0].clone(),
                body[1].clone(),
                body[2].clone(),
                body[3].clone(),
                body[4].clone(),
                body[5].clone(),
                body[6].clone(),
            ]))?;
            verifier.verify(holder_vk, domains::MOD_AUTH, &preimage, &sig)?;
            let req_h = domain_digest(repo_alg, domains::REQ, &preimage);
            self.record_idem(Some(repo), &verified.actor_id, m_idem, req_h)?;
            for (tid, bytes) in verified.presented_tokens {
                self.identity.seen_presented_tokens.insert(tid, bytes);
            }
        } else if m_ns == "sys.packs" {
            if m_ver != 1 || !m_pay.is_empty() {
                return Err(CoreError::InvalidFrame(
                    "sys.packs ConsolidatePacks requires schema_ver == 1 and empty payload".into(),
                ));
            }
            let pre = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                scope_repo.map_or(CborValue::Null, |r| CborValue::Text(r.to_owned())),
                body[0].clone(),
                body[2].clone(),
                body[6].clone(),
            ]))?;
            let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &pre);
            self.record_idem(scope_repo, h_node, m_idem, req_h)?;
        } else {
            return Err(CoreError::InvalidSignature(
                "non-sys.packs ModuleEvent requires authenticated token signature".into(),
            ));
        }

        if let Some(repo) = scope_repo {
            if !self.repos.contains(repo) {
                return Err(CoreError::InvalidFrame(format!("unknown repo {repo:?}")));
            }
            for pm in m_added {
                self.register_added_pack(repo, pm, h_ep)?;
            }
            if !m_retired.is_empty() {
                if m_ns != "sys.packs" {
                    return Err(CoreError::InvalidFrame(
                        "only sys.packs ModuleEvent may retire packs".into(),
                    ));
                }
                for rr_val in m_retired {
                    let rr = RetiredPackRef::from_cbor(rr_val)?;
                    if rr.repo_id.as_str() != repo {
                        return Err(CoreError::InvalidPack(
                            "ConsolidatePacks cross-repo RetiredPackRef".into(),
                        ));
                    }
                    let apm = self
                        .active_packs
                        .get(repo)
                        .and_then(|m| m.get(&rr.physical_key))
                        .ok_or_else(|| {
                            CoreError::InvalidPack(
                                "ConsolidatePacks retiring non-active pack".into(),
                            )
                        })?;
                    if (rr.pack_kind, rr.hash_alg, &rr.widx_digest)
                        != (apm.pack_kind, apm.hash_alg, &apm.widx_digest)
                    {
                        return Err(CoreError::InvalidPack(
                            "ConsolidatePacks RetiredPackRef widx_digest mismatch".into(),
                        ));
                    }
                    self.active_packs
                        .get_mut(repo)
                        .expect("exists")
                        .remove(&rr.physical_key);
                    self.retired_refs.push(rr);
                }
            }
        }
        Ok(())
    }
}

/// Stream and cryptographically verify an entire `WVNBNDL1` `PortableBundle` from any
/// `std::io::Read` source in bounded memory (`PS-WIRE-REL-01`, `PS-MUT-REL-01`).
///
/// Never buffers the whole bundle or pack payloads in RAM:
/// - Streams `BundleMetaPage`s one by one (verifying page digests, ascending keys, zero disclosure,
///   exact totals, and canonical greedy partition layout).
/// - Streams `SignedJournalFrame`s one by one into atomic two-pass `JournalReplayState::apply_bundle_frame`.
/// - Verifies `tip_frame_digest`, exact inventory equality, and `SignedPortableBundleManifest` PQC
///   signature + `GlobalAdmin` / `RepoAdmin(filter_repo)` role.
/// - Streams every pack incrementally in 64 KiB chunks via `Blake3Hasher`, verifying checksums,
///   `PackFooter`s, `widx_digest`s, `.widx` directories, and `RetiredWidx` (`kind = 16`) coverage.
/// - Verifies strict EOF (zero trailing bytes).
pub fn verify_portable_bundle_reader<R: Read>(
    reader: R,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
) -> Result<BundleVerificationReport> {
    let mut stream = BundleStreamReader::open(reader)?;
    let signed_manifest = stream.signed_manifest().clone();
    let filter_repo = signed_manifest
        .manifest
        .filter_repo
        .as_ref()
        .map(SegmentId::as_str)
        .map(str::to_owned);

    // 1. Stream & validate every BundleMetaPage, verifying exact canonical greedy partition layout.
    let mut expected_packs = Vec::new();
    let mut expected_reds = Vec::new();
    let mut expected_rrefs = Vec::new();
    let mut raw_pages = Vec::new();
    while let Some((page, raw)) = stream.next_meta_page()? {
        expected_packs.extend(page.packs);
        expected_reds.extend(page.redacted_digests);
        expected_rrefs.extend(page.retired_refs);
        raw_pages.push(raw);
    }

    let page_alg = signed_manifest.manifest.meta_page_digests[0].alg();
    let p_cbor: Vec<CborValue> = expected_packs
        .iter()
        .map(CatalogedPackMeta::to_cbor)
        .collect();
    let r_cbor: Vec<CborValue> = expected_reds
        .iter()
        .map(RedactedDigestEntry::to_cbor)
        .collect();
    let t_cbor: Vec<CborValue> = expected_rrefs.iter().map(RetiredPackRef::to_cbor).collect();
    let canonical_pages = partition_bundle_meta_pages(&p_cbor, &r_cbor, &t_cbor, page_alg)?;
    let canonical_raw: Vec<Vec<u8>> = canonical_pages.into_iter().map(|(b, _)| b).collect();
    if raw_pages != canonical_raw {
        return Err(CoreError::InvalidBundle(
            "BundleMetaPage layout violates canonical greedy column-order partition".into(),
        ));
    }

    // 2. Stream & atomically replay every SignedJournalFrame.
    let mut state = JournalReplayState::new(Some(genesis_anchor.clone()));
    while let Some(frame_raw) = stream.next_frame()? {
        state.apply_bundle_frame(&frame_raw, filter_repo.as_deref(), verifier)?;
    }

    let tip = state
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
        if !state.repos.contains(f_repo) {
            return Err(CoreError::InvalidBundle(format!(
                "filtered bundle for {f_repo:?} omitted its CreateRepository entry"
            )));
        }
    }

    // 3. Reconcile replayed active packs, redactions, and retired_refs with BundleMetaPages.
    if state.active_pack_metas(filter_repo.as_deref()) != expected_packs
        || state.redacted_entries(filter_repo.as_deref()) != expected_reds
        || state.retired_pack_refs(filter_repo.as_deref()) != expected_rrefs
    {
        return Err(CoreError::InvalidBundle(
            "PortableBundle active packs, redactions, or retired_refs disagree with replayed log"
                .into(),
        ));
    }

    // 4. Verify SignedPortableBundleManifest PQC signature and GlobalAdmin / RepoAdmin role.
    let manifest_signer = state.identity.verify_bundle_manifest_signer(
        filter_repo.as_deref(),
        &signed_manifest.manifest_cbor,
        &signed_manifest.signer_key_id,
        &signed_manifest.sig,
        verifier,
    )?;

    // 5. Stream & verify every pack incrementally in O(64 KiB + .widx) memory.
    let mut retired_widx_present: BTreeSet<(String, Vec<u8>)> = BTreeSet::new();
    let mut verified_packs = 0usize;
    for expected_meta in &expected_packs {
        let Some((_pkey, footer, widx_bytes)) = stream.stream_verify_next_pack(expected_meta)?
        else {
            return Err(CoreError::InvalidBundle(
                "bundle ended before all declared packs were streamed".into(),
            ));
        };
        if footer.pack_kind == PackKind::TreePack {
            let entries = parse_raw_widx_directory(
                &widx_bytes,
                footer.pack_kind,
                footer.hash_alg,
                Some(footer.entry_count),
            )?;
            for e in entries {
                if e.kind == MemberKind::RetiredWidx {
                    retired_widx_present
                        .insert((expected_meta.repo_id.as_str().to_owned(), e.member_id));
                }
            }
        }
        verified_packs += 1;
    }
    stream.finish()?;

    // 6. Verify every RetiredPackRef has a surviving RetiredWidx (`kind = 16`) entry indexed in a TreePack.
    for rr in &expected_rrefs {
        if !retired_widx_present.contains(&(
            rr.repo_id.as_str().to_owned(),
            rr.widx_digest.bytes().to_vec(),
        )) {
            return Err(CoreError::InvalidPack(format!(
                "missing RetiredWidx (kind=16) entry for retired pack {:?}",
                rr.physical_key
            )));
        }
    }

    Ok(BundleVerificationReport {
        manifest: signed_manifest,
        manifest_signer,
        journal_len: state.journal_len(),
        tip_frame_digest: tip,
        verified_packs,
        verified_retired_widx: expected_rrefs.len(),
        state,
    })
}

/// Offline 2050 verification of a raw on-disk `PackStore` directory (`journal/0..N.cbor` + `packs/`).
///
/// Supports both logical `packs/<repo>/{trees,data}/<file>` paths and `LocalPackStore` `a-p` nibble
/// directory paths (`packs/<hi>/<lo>/{trees,data}/<file>`). Streams every pack in **O(64 KiB + `.widx`)
/// memory**, verifies all active packs against replayed `CatalogedPackMeta`s, enforces zero redacted
/// digests in any unreferenced/draining pack on disk (`ERR_UNPURGED_REDACTED_PACK`), and verifies
/// `RetiredWidx` (`kind = 16`) coverage for every `RetiredPackRef`.
pub fn verify_store_directory(
    store_dir: &Path,
    genesis_anchor: &Digest,
    expected_tip: Option<&Digest>,
    verifier: &dyn PqcVerifier,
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

    let mut state = JournalReplayState::new(Some(genesis_anchor.clone()));
    for ord in ordinals {
        let frame_path = jdir.join(format!("{ord}.cbor"));
        let raw = std::fs::read(&frame_path)
            .map_err(|e| CoreError::InvalidFrame(format!("failed reading {frame_path:?}: {e}")))?;
        state.apply_on_disk_frame(&raw, verifier)?;
    }

    let tip = state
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

    let active_metas = state.active_pack_metas(None);
    let active_by_key: BTreeMap<&str, &CatalogedPackMeta> = active_metas
        .iter()
        .map(|m| (m.physical_key.as_str(), m))
        .collect();

    let mut retired_widx_present: BTreeSet<(String, Vec<u8>)> = BTreeSet::new();
    let mut verified_active_packs = 0usize;
    let mut verified_unreferenced_packs = 0usize;

    // Verify every active pack exists on disk and passes O(64 KiB + .widx) streaming check.
    for meta in &active_metas {
        let path = disk_packs.get(&meta.physical_key).ok_or_else(|| {
            CoreError::InvalidPack(format!(
                "missing active pack on disk: {:?}",
                meta.physical_key
            ))
        })?;
        let file = File::open(path)
            .map_err(|e| CoreError::InvalidPack(format!("open pack {path:?} failed: {e}")))?;
        let (footer, widx_dig, entries) = verify_pack_seek_streaming(file)?;
        if footer.pack_kind != meta.pack_kind
            || footer.hash_alg != meta.hash_alg
            || footer.entry_count != meta.entry_count
            || footer.index_offset != meta.index_offset
            || footer.index_len != meta.index_len
            || footer.pack_blake3_32.as_slice() != meta.pack_digest.bytes()
            || widx_dig != meta.widx_digest
        {
            return Err(CoreError::InvalidPack(format!(
                "on-disk pack {:?} disagrees with CatalogedPackMeta",
                meta.physical_key
            )));
        }
        let redacted = state.live_redacted_by_repo.get(meta.repo_id.as_str());
        for e in &entries {
            if redacted.is_some_and(|rs| rs.contains(&e.member_id)) {
                return Err(CoreError::protocol(
                    "ERR_UNPURGED_REDACTED_PACK",
                    format!(
                        "active pack {:?} on disk still contains redacted digest",
                        meta.physical_key
                    ),
                ));
            }
            if footer.pack_kind == PackKind::TreePack && e.kind == MemberKind::RetiredWidx {
                retired_widx_present
                    .insert((meta.repo_id.as_str().to_owned(), e.member_id.clone()));
            }
        }
        verified_active_packs += 1;
    }

    // Audit any unreferenced/draining packs on disk: valid structure and ZERO redacted digests.
    for (pkey, path) in &disk_packs {
        if active_by_key.contains_key(pkey.as_str()) {
            continue;
        }
        let file = File::open(path)
            .map_err(|e| CoreError::InvalidPack(format!("open extra pack {path:?} failed: {e}")))?;
        let (_footer, _widx_dig, entries) = verify_pack_seek_streaming(file)?;
        let parts: Vec<&str> = pkey.split('/').collect();
        let repo_name = if parts.len() >= 4 { parts[1] } else { "" };
        if let Some(redacted) = state.live_redacted_by_repo.get(repo_name) {
            if entries.iter().any(|e| redacted.contains(&e.member_id)) {
                return Err(CoreError::protocol(
                    "ERR_UNPURGED_REDACTED_PACK",
                    format!("unreferenced/retired pack {pkey:?} on disk contains redacted digest"),
                ));
            }
        }
        verified_unreferenced_packs += 1;
    }

    for rr in &state.retired_refs {
        if !retired_widx_present.contains(&(
            rr.repo_id.as_str().to_owned(),
            rr.widx_digest.bytes().to_vec(),
        )) {
            return Err(CoreError::InvalidPack(format!(
                "missing RetiredWidx (kind=16) entry for retired pack {:?}",
                rr.physical_key
            )));
        }
    }

    let verified_retired_widx = state.retired_refs.len();
    Ok(StoreVerificationReport {
        journal_len: state.journal_len(),
        tip_frame_digest: tip,
        verified_active_packs,
        verified_unreferenced_packs,
        verified_retired_widx,
        state,
    })
}

// ============================================================================
// Internal Helpers: Frame Pre-Scan, Clock Classification, Footprints, Parsers
// ============================================================================

struct ParsedJobOrigin {
    repo_id: String,
    job_kind: u8,
    job_key: String,
    attempt_id: u64,
    runner_id: String,
    runner_key_id: Digest,
    request_hash: Digest,
    writer_epoch: u64,
}

fn parse_job_origin_key(v: &CborValue) -> Result<ParsedJobOrigin> {
    let arr = v.as_array()?;
    if arr.len() != 8 {
        return Err(CoreError::InvalidFrame(
            "JobOriginKey expects 8 fields".into(),
        ));
    }
    let repo_id = arr[0].as_text()?;
    validate_segment_id(repo_id)?;
    let job_kind = u8::try_from(arr[1].as_u64()?)
        .map_err(|_| CoreError::InvalidFrame("invalid job_kind".into()))?;
    if job_kind > 3 {
        return Err(CoreError::InvalidFrame(
            "JobOriginKey job_kind outside 0..=3".into(),
        ));
    }
    let job_key = arr[2].as_text()?;
    validate_scoped_id(job_key)?;
    let attempt_id = PositiveSqlInt::new(arr[3].as_u64()?)?.get();
    let runner_id = arr[4].as_text()?;
    validate_segment_id(runner_id)?;
    let runner_key_id = Digest::from_cbor(&arr[5])?;
    let request_hash = Digest::from_cbor(&arr[6])?;
    let writer_epoch = PositiveSqlInt::new(arr[7].as_u64()?)?.get();
    Ok(ParsedJobOrigin {
        repo_id: repo_id.to_owned(),
        job_kind,
        job_key: job_key.to_owned(),
        attempt_id,
        runner_id: runner_id.to_owned(),
        runner_key_id,
        request_hash,
        writer_epoch,
    })
}

fn validate_queue_target(v: &CborValue, expected_repo: &str) -> Result<()> {
    let arr = v.as_array()?;
    if arr.len() != 11 {
        return Err(CoreError::InvalidFrame(
            "QueueTarget expects 11 fields".into(),
        ));
    }
    let r = arr[0].as_text()?;
    validate_segment_id(r)?;
    if r != expected_repo {
        return Err(CoreError::InvalidFrame(
            "QueueTarget.repo_id disagrees with scope_repo".into(),
        ));
    }
    validate_slash_id(arr[1].as_text()?)?;
    validate_segment_id(arr[2].as_text()?)?;
    let _ = PositiveSqlInt::new(arr[3].as_u64()?)?;
    let _ = Digest::from_cbor(&arr[4])?;
    let _ = Digest::from_cbor(&arr[5])?;
    validate_scoped_id(arr[6].as_text()?)?;
    let _ = Digest::from_cbor(&arr[7])?;
    let _ = Digest::from_cbor(&arr[8])?;
    if !arr[9].is_null() {
        let _ = Digest::from_cbor(&arr[9])?;
    }
    let _ = PositiveSqlInt::new(arr[10].as_u64()?)?;
    Ok(())
}

fn validate_job_lease_inputs(
    li: &[CborValue],
    repo: &str,
    repo_alg: HashAlg,
) -> Result<Option<Digest>> {
    if li.len() != 10 {
        return Err(CoreError::InvalidFrame(
            "JobLeaseInputs expects 10 fields".into(),
        ));
    }
    let _ = Digest::from_cbor(&li[0])?;
    if !li[1].is_null() {
        let _ = Digest::from_cbor(&li[1])?;
    }
    let _ = Digest::from_cbor(&li[2])?;
    let _ = Digest::from_cbor(&li[3])?;
    let _ = Digest::from_cbor(&li[4])?;
    let _ = li[5].as_bool()?;
    let _ = BoundedSqlInt::new(li[6].as_u64()?)?;
    if !li[7].is_null() {
        validate_queue_target(&li[7], repo)?;
    }
    let ext_op = if li[8].is_null() {
        None
    } else {
        Some(Digest::from_cbor(&li[8])?)
    };
    if !li[9].is_null() {
        let up = Digest::from_cbor(&li[9])?;
        if up.alg() != repo_alg {
            return Err(CoreError::InvalidFrame(
                "JobLeaseInputs upstream_binding HashAlg mismatch".into(),
            ));
        }
    }
    Ok(ext_op)
}

fn parse_change_status(v: u64) -> Result<ChangeStatus> {
    match v {
        0 => Ok(ChangeStatus::Wip),
        1 => Ok(ChangeStatus::Ready),
        2 => Ok(ChangeStatus::Divergent),
        3 => Ok(ChangeStatus::Approved),
        4 => Ok(ChangeStatus::Queued),
        5 => Ok(ChangeStatus::Landed),
        6 => Ok(ChangeStatus::NeedsRepair),
        7 => Ok(ChangeStatus::Abandoned),
        _ => Err(CoreError::InvalidFrame(format!("unknown ChangeStatus {v}"))),
    }
}

fn collect_frame_create_repo_seeds(
    entries: &[CborValue],
    seeds: &mut BTreeMap<String, [u8; 32]>,
) -> Result<()> {
    for entry in entries {
        let (_scope, tag, body_val) = parse_log_entry_envelope(entry)?;
        if tag == 2 {
            let body = body_val.as_array()?;
            if body.len() != 1 {
                return Err(CoreError::InvalidFrame(
                    "CreateRepository expects 1 command".into(),
                ));
            }
            let signed_cmd = body[0].as_array()?;
            if signed_cmd.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "malformed CreateRepository SignedRootOperatorCommand".into(),
                ));
            }
            let cmd_cbor = signed_cmd[0].as_bytes()?;
            if cmd_cbor.len() > MAX_CMD_CBOR_BYTES {
                return Err(CoreError::protocol(
                    "ERR_CMD_ENVELOPE_TOO_LARGE",
                    "CreateRepository command exceeds 1 MiB",
                ));
            }
            let cmd = cbor_decode(cmd_cbor)?;
            let cb = cmd.as_array()?[6].as_array()?[1].as_array()?;
            if cb.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "CreateRepository body expects 3 fields".into(),
                ));
            }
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

fn classify_frame_clock(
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
        let (_, tag, body_val) = parse_log_entry_envelope(entry)?;
        let body = body_val.as_array()?;
        let entry_auto = match tag {
            1 | 13 | 14 => true,
            9 => body.len() == 6 && body[5].as_array()?.is_empty(),
            10 => body.len() == 13 && body[12].as_array()?[0].as_u64()? == 2,
            16 => body.len() == 6 && body[5].as_array()?[0].as_u64()? == 2,
            17 => body.len() == 7 && body[6].as_array()?[0].as_u64()? == 2,
            18 => body.len() == 2 && body[0].as_u64()? == 1,
            21 => body.len() == 8 && body[7].is_null(),
            _ => false,
        };
        if !entry_auto {
            is_autonomous_only = false;
        }
        let live_ga = match tag {
            9 => body.len() == 6 && !body[5].as_array()?.is_empty(),
            20 => body.len() == 5 && !body[4].as_array()?.is_empty(),
            2..=8 if !body.is_empty() => {
                let cmd_cbor = body[0].as_array()?[0].as_bytes()?;
                let cmd = cbor_decode(cmd_cbor)?;
                let sp = cmd.as_array()?[2].as_text()?;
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

fn caller_auth_reads(
    state: &JournalReplayState,
    cauth: &CborValue,
    actor: &str,
    sponsor: &str,
    scope_repo: &str,
    req_roles: &[RoleId],
) -> Result<Vec<FootprintKey>> {
    let arr = cauth.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidFrame("malformed CallerAuth".into()));
    }
    match arr[0].as_u64()? {
        0 => {
            let pair = arr[1].as_array()?;
            if pair.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "malformed DirectPrincipal CallerAuth".into(),
                ));
            }
            let kid = Digest::from_cbor(&pair[0])?;
            Ok(direct_caller_grant_reads(
                Some(scope_repo),
                actor,
                &kid,
                req_roles,
            ))
        }
        1 => {
            let triple = arr[1].as_array()?;
            if triple.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "malformed DelegatedToken CallerAuth".into(),
                ));
            }
            let links = extract_token_grant_links(&state.identity, triple[0].as_array()?)?;
            delegated_caller_grant_reads(Some(scope_repo), sponsor, req_roles, &links)
        }
        2 => Ok(Vec::new()),
        _ => Err(CoreError::InvalidFrame("unknown CallerAuth variant".into())),
    }
}

fn extract_token_grant_links(
    id_state: &IdentityState,
    tchain: &[CborValue],
) -> Result<Vec<TokenChainGrantLink>> {
    let mut links = Vec::with_capacity(tchain.len());
    for st in tchain {
        let claims_val = cbor_decode(st.as_array()?[0].as_bytes()?)?;
        let claims = claims_val.as_array()?;
        if claims.len() != 14 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims must have 14 fields".into(),
            ));
        }
        let token_id: [u8; 16] = claims[1]
            .as_bytes()?
            .try_into()
            .map_err(|_| CoreError::InvalidSignature("token_id must be 16 bytes".into()))?;
        let mut ancestor_token_ids = Vec::new();
        for a in claims[2].as_array()? {
            let aid: [u8; 16] = a.as_bytes()?.try_into().map_err(|_| {
                CoreError::InvalidSignature("ancestor_token_id must be 16 bytes".into())
            })?;
            ancestor_token_ids.push(aid);
        }
        let issuer_key_id = Digest::from_cbor(&claims[3])?;
        let enrolled_issuer_id = id_state
            .issuer_owner_of_key(&issuer_key_id)
            .map(str::to_owned);
        let holder_key_id = if claims[4].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&claims[4].as_array()?[0])?)
        };
        let actor_id = claims[5].as_text()?.to_owned();
        links.push(TokenChainGrantLink {
            token_id,
            ancestor_token_ids,
            actor_id,
            issuer_key_id,
            enrolled_issuer_id,
            holder_key_id,
        });
    }
    Ok(links)
}

fn runner_evidence_reads(repo: &str, runner_id: &str, runner_key_id: &Digest) -> [FootprintKey; 4] {
    [
        FootprintKey::Runner(runner_id.to_owned()),
        FootprintKey::KeyOwner(2, runner_id.to_owned()),
        FootprintKey::RunnerRepo(repo.to_owned(), runner_id.to_owned()),
        FootprintKey::GlobalKey(runner_key_id.clone()),
    ]
}

fn add_evidence_reads(
    state: &JournalReplayState,
    fp: &mut EntryFootprint,
    repo: &str,
    dig: &Digest,
    is_failure: bool,
) {
    fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
    fp.read(if is_failure {
        FootprintKey::RepoSettlement(repo.to_owned(), dig.clone())
    } else {
        FootprintKey::RepoReceipt(repo.to_owned(), Some(dig.clone()))
    });
    if let Some((rn, rk)) = state.evidence_signers.get(&(repo.to_owned(), dig.clone())) {
        for k in runner_evidence_reads(repo, rn, rk) {
            fp.read(k);
        }
    }
}

fn add_active_qual_reads(state: &JournalReplayState, fp: &mut EntryFootprint, repo: &str) {
    for ((r, _, _, _, _), (qkey, deps)) in &state.scope_qual_footprints {
        if r == repo {
            fp.read(qkey.clone());
            for k in deps {
                fp.read(k.clone());
            }
        }
    }
}

fn add_all_receipt_scan_reads(state: &JournalReplayState, fp: &mut EntryFootprint, repo: &str) {
    fp.read(FootprintKey::RepoReceipt(repo.to_owned(), None));
    for ((r, rid), rec) in &state.receipts {
        if r == repo {
            fp.read(FootprintKey::RepoReceipt(repo.to_owned(), Some(rid.clone())));
            for k in runner_evidence_reads(repo, &rec.runner_id, &rec.runner_key_id) {
                fp.read(k);
            }
        }
    }
}

const ALL_ROLE_IDS: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::HumanReviewer,
    RoleId::PolicyOwner,
    RoleId::ReleaseOwner,
];

fn add_role_reads(fp: &mut EntryFootprint, scope_repo: Option<&str>, principal: &str, roles: &[RoleId]) {
    fp.read(FootprintKey::Role(
        None,
        principal.to_owned(),
        RoleId::GlobalAdmin as u8,
    ));
    for &r in roles {
        fp.read(FootprintKey::Role(
            scope_repo.map(str::to_owned),
            principal.to_owned(),
            r as u8,
        ));
    }
}

fn derive_entry_footprint(
    state: &JournalReplayState,
    entry: &CborValue,
    frame_node: &str,
) -> Result<EntryFootprint> {
    let (scope_repo, tag, body_val) = parse_log_entry_envelope(entry)?;
    let mut fp = EntryFootprint::new();
    let body = body_val.as_array()?;

    if matches!(tag, 0 | 1 | 20) {
        fp.read(FootprintKey::EpochFenceAll);
        fp.write(FootprintKey::EpochFenceAll);
        return Ok(fp);
    }

    // Every non-singleton-fence entry reads `GlobalAdminSet` (`FrameSelectors.core`).
    fp.read(FootprintKey::GlobalAdminSet);

    if (2..=8).contains(&tag) {
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "control entry expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let signed_cmd = body[0].as_array()?;
        let cmd_val = cbor_decode(signed_cmd[0].as_bytes()?)?;
        let cmd = cmd_val.as_array()?;
        let sponsor = cmd[2].as_text()?;
        let idem = cmd[3].as_text()?;
        let kid = Digest::from_cbor(&signed_cmd[1])?;
        let ctag = cmd[6].as_array()?[0].as_u64()?;
        let cbody = cmd[6].as_array()?[1].as_array()?;

        fp.read(FootprintKey::Principal(sponsor.to_owned()));
        fp.read(FootprintKey::KeyOwner(0, sponsor.to_owned()));
        fp.read(FootprintKey::GlobalKey(kid));
        fp.read(FootprintKey::Role(
            None,
            sponsor.to_owned(),
            RoleId::GlobalAdmin as u8,
        ));
        if let Some(sr) = scope_repo {
            fp.read(FootprintKey::Role(
                Some(sr.to_owned()),
                sponsor.to_owned(),
                RoleId::RepoAdmin as u8,
            ));
        }
        fp.write(FootprintKey::Idem(
            scope_repo.map(str::to_owned),
            sponsor.to_owned(),
            idem.to_owned(),
        ));

        match ctag {
            2 => {
                let rid = cbody[0].as_text()?;
                fp.write(FootprintKey::GlobalId(rid.to_owned()));
                fp.write(FootprintKey::RepoRoster(rid.to_owned()));
            }
            3 => {
                let pid = cbody[0].as_text()?;
                let sp = cbody[2].as_text()?;
                fp.read(FootprintKey::Principal(sp.to_owned()));
                fp.write(FootprintKey::GlobalId(pid.to_owned()));
                fp.write(FootprintKey::Principal(pid.to_owned()));
                fp.write(FootprintKey::KeyOwner(0, pid.to_owned()));
                if !cbody[3].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(
                        &cbody[3].as_array()?[0],
                    )?));
                }
            }
            4 => {
                let subj = cbody[0].as_array()?;
                let sk = u8::try_from(subj[0].as_u64()?)
                    .map_err(|_| CoreError::InvalidFrame("invalid subject_kind".into()))?;
                let sid = subj[1].as_text()?;
                fp.read(FootprintKey::KeyOwner(sk, sid.to_owned()));
                fp.write(FootprintKey::KeyOwner(sk, sid.to_owned()));
                if !cbody[1].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(
                        &cbody[1].as_array()?[0],
                    )?));
                }
                if !cbody[2].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&cbody[2])?));
                }
            }
            5 => {
                let sk = cbody[0].as_u64()?;
                let sb = cbody[1].as_array()?;
                let eid = sb[0].as_text()?;
                let okind = if sk == 0 { 1 } else { 3 };
                fp.write(FootprintKey::GlobalId(eid.to_owned()));
                fp.write(FootprintKey::KeyOwner(okind, eid.to_owned()));
                fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&sb[1])?));
            }
            6 => {
                let run_id = cbody[0].as_text()?;
                fp.write(FootprintKey::GlobalId(run_id.to_owned()));
                fp.write(FootprintKey::Runner(run_id.to_owned()));
                fp.write(FootprintKey::KeyOwner(2, run_id.to_owned()));
                fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&cbody[1])?));
            }
            7 => {
                let gk = cbody[0].as_u64()?;
                let gb = cbody[1].as_array()?;
                match gk {
                    0 => {
                        let target_repo = if gb[1].is_null() {
                            None
                        } else {
                            Some(gb[1].as_text()?.to_owned())
                        };
                        let pid = gb[2].as_text()?.to_owned();
                        let role = u8::try_from(gb[3].as_u64()?)
                            .map_err(|_| CoreError::InvalidFrame("RoleId invalid".into()))?;
                        if let Some(ref r) = target_repo {
                            fp.read(FootprintKey::RepoRoster(r.clone()));
                        }
                        fp.read(FootprintKey::Principal(pid.clone()));
                        fp.write(FootprintKey::Role(target_repo.clone(), pid, role));
                        if target_repo.is_none() && role == 0 {
                            fp.write(FootprintKey::GlobalAdminSet);
                        }
                    }
                    1 => {
                        let rrepo = gb[1].as_text()?.to_owned();
                        let run_id = gb[2].as_text()?.to_owned();
                        fp.read(FootprintKey::RepoRoster(rrepo.clone()));
                        fp.read(FootprintKey::Runner(run_id.clone()));
                        fp.write(FootprintKey::RunnerRepo(rrepo, run_id));
                    }
                    2 => {
                        let rrepo = gb[0].as_text()?.to_owned();
                        let pbr = gb[1].as_text()?.to_owned();
                        fp.read(FootprintKey::RepoRoster(rrepo.clone()));
                        fp.read(FootprintKey::RepoBranchTip(rrepo.clone(), Some(pbr)));
                        fp.write(FootprintKey::RepoBranchTip(rrepo, None));
                    }
                    _ => {}
                }
            }
            8 => {
                let subj = cbody[0].as_array()?;
                match subj[0].as_u64()? {
                    0 => {
                        fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&subj[1])?));
                    }
                    1 => {
                        fp.write(FootprintKey::Principal(subj[1].as_text()?.to_owned()));
                        fp.write(FootprintKey::GlobalAdminSet);
                    }
                    2 => {
                        let r = subj[1].as_array()?[0].as_text()?.to_owned();
                        fp.write(FootprintKey::Runner(r.clone()));
                        fp.write(FootprintKey::KeyOwner(2, r));
                    }
                    3 => {
                        let tid: [u8; 16] = subj[1].as_bytes()?.try_into().map_err(|_| {
                            CoreError::InvalidFrame("token_id must be 16 bytes".into())
                        })?;
                        fp.write(FootprintKey::TokenChain(tid));
                    }
                    4 => {
                        fp.write(FootprintKey::KeyOwner(1, subj[1].as_text()?.to_owned()));
                    }
                    5 => {
                        fp.write(FootprintKey::KeyOwner(3, subj[1].as_text()?.to_owned()));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        return Ok(fp);
    }

    match tag {
        9 => {
            if body.len() == 6 && !body[5].as_array()?.is_empty() {
                fp.read(FootprintKey::EpochFenceAll);
                fp.write(FootprintKey::EpochFenceAll);
            } else {
                fp.write(FootprintKey::Checkpoint(body[0].as_u64()?));
            }
        }
        10 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("PublishRevision missing scope_repo".into())
            })?;
            let chg = body[0].as_text()?;
            let actor = body[8].as_text()?;
            let sponsor = body[9].as_text()?;
            let idem = body[10].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            for k in caller_auth_reads(state, &body[12], actor, sponsor, repo, ROLE_PERMS_SUBMIT)? {
                fp.read(k);
            }
            fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
            for pm in body[7].as_array()? {
                fp.write(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
        }
        11 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ChangeLifecycle missing scope_repo".into())
            })?;
            let chg = body[0].as_text()?;
            let act = body[1].as_u64()?;
            let actor = body[2].as_text()?;
            let sponsor = body[3].as_text()?;
            let idem = body[4].as_text()?;
            let req_roles = if act == 2 {
                ROLE_PERMS_APPROVE_LOG
            } else {
                ROLE_PERMS_SUBMIT
            };
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            if act == 1 || act == 2 {
                fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            }
            for k in caller_auth_reads(state, &body[6], actor, sponsor, repo, req_roles)? {
                fp.read(k);
            }
            fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            if act == 2 {
                fp.write(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
            }
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        12 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ApproveRevision missing scope_repo".into())
            })?;
            let s_app = body[0].as_array()?;
            let app = cbor_decode(s_app[0].as_bytes()?)?;
            let app_arr = app.as_array()?;
            let chg = app_arr[2].as_text()?;
            let actor = app_arr[7].as_text()?;
            let sponsor = app_arr[8].as_text()?;
            let idem = body[1].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::KeyOwner(0, sponsor.to_owned()));
            add_role_reads(&mut fp, Some(repo), sponsor, ROLE_PERMS_APPROVE_LOG);
            let auth = s_app[1].as_array()?;
            if auth[0].as_u64()? == 0 {
                fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&auth[1])?));
            } else if auth[0].as_u64()? == 1 {
                let links =
                    extract_token_grant_links(&state.identity, auth[1].as_array()?[0].as_array()?)?;
                for k in delegated_caller_grant_reads(
                    Some(repo),
                    sponsor,
                    ROLE_PERMS_APPROVE_LOG,
                    &links,
                )? {
                    fp.read(k);
                }
            }
            fp.write(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        13 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("DispatchStatefulJob missing scope_repo".into())
            })?;
            let origin = parse_job_origin_key(&body[0])?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Runner(origin.runner_id.clone()));
            fp.read(FootprintKey::KeyOwner(2, origin.runner_id.clone()));
            fp.read(FootprintKey::RunnerRepo(
                repo.to_owned(),
                origin.runner_id.clone(),
            ));
            fp.read(FootprintKey::GlobalKey(origin.runner_key_id));
            fp.write(FootprintKey::RepoJob(
                repo.to_owned(),
                origin.job_kind,
                origin.job_key,
                origin.attempt_id,
            ));
            let li = body[1].as_array()?;
            if origin.job_kind == 3 || (li.len() >= 9 && !li[8].is_null()) {
                let ext = if li.len() >= 9 && !li[8].is_null() {
                    Some(Digest::from_cbor(&li[8])?)
                } else {
                    None
                };
                fp.write(FootprintKey::RepoExternalOp(repo.to_owned(), ext));
            }
        }
        14 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("RecordSettlement missing scope_repo".into())
            })?;
            let sid = Digest::from_cbor(&body[0])?;
            let origin = parse_job_origin_key(&body[1])?;
            let tkind = body[2].as_u64()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Runner(origin.runner_id.clone()));
            fp.read(FootprintKey::KeyOwner(2, origin.runner_id.clone()));
            fp.read(FootprintKey::RunnerRepo(
                repo.to_owned(),
                origin.runner_id.clone(),
            ));
            fp.read(FootprintKey::GlobalKey(origin.runner_key_id));
            fp.write(FootprintKey::RepoJob(
                repo.to_owned(),
                origin.job_kind,
                origin.job_key.clone(),
                origin.attempt_id,
            ));
            fp.write(FootprintKey::RepoSettlement(repo.to_owned(), sid));
            if origin.job_kind == 3 {
                let ext = state
                    .dispatched_jobs
                    .get(&(repo.to_owned(), 3, origin.job_key, origin.attempt_id))
                    .and_then(|d| d.external_op_id.clone());
                fp.write(FootprintKey::RepoExternalOp(repo.to_owned(), ext));
            }
            if tkind == 0 || !body[3].is_null() {
                let rid = if body[3].is_null() {
                    None
                } else {
                    Some(Digest::from_cbor(&body[3])?)
                };
                fp.write(FootprintKey::RepoReceipt(repo.to_owned(), rid));
            }
            for pm in body[5].as_array()? {
                fp.write(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
        }
        15 => {
            let repo = scope_repo
                .ok_or_else(|| CoreError::InvalidFrame("QualifyScope missing scope_repo".into()))?;
            let chk = body[0].as_text()?;
            let cspec = Digest::from_cbor(&body[1])?;
            let plat = body[2].as_text()?;
            let assur = u8::try_from(body[3].as_u64()?)
                .map_err(|_| CoreError::InvalidFrame("assurance invalid".into()))?;
            let sr = Digest::from_cbor(&body[6])?;
            let wr = Digest::from_cbor(&body[7])?;
            let ns = Digest::from_cbor(&body[8])?;
            let actor = body[12].as_text()?;
            let sponsor = body[13].as_text()?;
            let idem = body[14].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            add_active_qual_reads(state, &mut fp, repo);
            add_evidence_reads(state, &mut fp, repo, &sr, false);
            add_evidence_reads(state, &mut fp, repo, &wr, false);
            add_evidence_reads(state, &mut fp, repo, &ns, true);
            for k in caller_auth_reads(state, &body[16], actor, sponsor, repo, ROLE_PERMS_QUALIFY)?
            {
                fp.read(k);
            }
            for pm in body[11].as_array()? {
                fp.read(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
            fp.write(FootprintKey::RepoScopeQual(
                repo.to_owned(),
                chk.to_owned(),
                cspec,
                plat.to_owned(),
                assur,
            ));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        16 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("QueueTransition missing scope_repo".into())
            })?;
            let op = body[0].as_array()?;
            let op_kind = op[0].as_u64()?;
            let op_args = op[1].as_array()?;
            let actor = body[1].as_text()?;
            let sponsor = body[2].as_text()?;
            let idem = body[3].as_text()?;
            let branch = if op_kind == 0 {
                op_args[1].as_text()?
            } else {
                op_args[0].as_text()?
            };
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            for k in caller_auth_reads(state, &body[5], actor, sponsor, repo, ROLE_PERMS_QUEUE)? {
                fp.read(k);
            }
            match op_kind {
                0 => {
                    let chg = op_args[2].as_text()?;
                    fp.read(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
                    if !op_args[4].is_null() {
                        fp.read(FootprintKey::RepoChange(
                            repo.to_owned(),
                            op_args[4].as_text()?.to_owned(),
                        ));
                    }
                    if !op_args[5].is_null() {
                        let gid = FixedUlid::parse(op_args[5].as_array()?[0].as_text()?)?;
                        fp.enqueued_coland_groups.push(gid);
                    }
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                    fp.write(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                }
                1 => {
                    let chg = op_args[1].as_text()?;
                    fp.read(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                    fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                }
                2 => {
                    if op_args.len() != 4 {
                        return Err(CoreError::InvalidFrame(
                            "QueueOp::EvictToNeedsRepair expects 4 args".into(),
                        ));
                    }
                    let chg = op_args[1].as_text()?;
                    fp.read(FootprintKey::RepoBranchTip(
                        repo.to_owned(),
                        Some(branch.to_owned()),
                    ));
                    fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
                    fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    add_active_qual_reads(state, &mut fp, repo);
                    let why = op_args[3].as_array()?;
                    if why.len() == 2 && why[0].as_u64()? == 1 {
                        let details = why[1].as_array()?;
                        if details.len() != 5 {
                            return Err(CoreError::InvalidFrame(
                                "EvictReason::CheckFailed expects 5 fields".into(),
                            ));
                        }
                        add_all_receipt_scan_reads(state, &mut fp, repo);
                        for sid_ev in details[4].as_array()? {
                            let sid = Digest::from_cbor(sid_ev)?;
                            add_evidence_reads(state, &mut fp, repo, &sid, true);
                        }
                    }
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                    fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                }
                _ => {}
            }
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        17 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("CommitLanding missing scope_repo".into())
            })?;
            let win = body[1].as_array()?;
            let branch = win[1].as_text()?;
            let actor = body[2].as_text()?;
            let sponsor = body[3].as_text()?;
            let idem = body[4].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
            fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            add_active_qual_reads(state, &mut fp, repo);
            for k in caller_auth_reads(state, &body[6], actor, sponsor, repo, ROLE_PERMS_LAND)? {
                fp.read(k);
            }
            for er in win[6].as_array()? {
                let d = Digest::from_cbor(er)?;
                add_evidence_reads(state, &mut fp, repo, &d, false);
            }
            let mut co_cons_set = BTreeSet::new();
            for cc in win[8].as_array()? {
                let ca = cc.as_array()?;
                if ca.len() == 2 {
                    co_cons_set.insert((ca[0].as_text()?.to_owned(), ca[1].as_text()?.to_owned()));
                }
            }
            for cr_item in win[7].as_array()? {
                let ca = cr_item.as_array()?;
                if ca.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "consumer_receipt_ids entry must be 4-tuple".into(),
                    ));
                }
                let cr_repo = ca[0].as_text()?;
                let cr_br = ca[1].as_text()?;
                let cr_rid = Digest::from_cbor(&ca[2])?;
                if !co_cons_set.contains(&(cr_repo.to_owned(), cr_br.to_owned())) {
                    fp.read(FootprintKey::RepoBranchTip(
                        cr_repo.to_owned(),
                        Some(cr_br.to_owned()),
                    ));
                }
                add_evidence_reads(state, &mut fp, cr_repo, &cr_rid, false);
                add_active_qual_reads(state, &mut fp, cr_repo);
            }
            if win[2].is_null() {
                fp.read(FootprintKey::RepoBranchTip(repo.to_owned(), None));
            }
            for pm in win[9].as_array()? {
                fp.read(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
            fp.write(FootprintKey::RepoBranchTip(
                repo.to_owned(),
                Some(branch.to_owned()),
            ));
            fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
            if !win[10].is_null() {
                let po = win[10].as_array()?;
                if po.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "PolicyOverrideRecord must have 4 fields".into(),
                    ));
                }
                for vcmd in po[2].as_array()? {
                    let va = vcmd.as_array()?;
                    let vobj = cbor_decode(va[0].as_bytes()?)?;
                    let vfields = vobj.as_array()?;
                    let vsp = vfields[2].as_text()?;
                    let videm = vfields[3].as_text()?;
                    fp.read(FootprintKey::Principal(vsp.to_owned()));
                    fp.read(FootprintKey::KeyOwner(0, vsp.to_owned()));
                    fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&va[1])?));
                    add_role_reads(&mut fp, Some(repo), vsp, ALL_ROLE_IDS);
                    fp.write(FootprintKey::Idem(
                        Some(repo.to_owned()),
                        vsp.to_owned(),
                        videm.to_owned(),
                    ));
                }
            }
            if !win[11].is_null() {
                fp.write(FootprintKey::RepoTaint(repo.to_owned(), None));
                for aff in win[11].as_array()?[2].as_array()? {
                    fp.write(FootprintKey::RepoTaint(
                        repo.to_owned(),
                        Some(Digest::from_cbor(aff)?),
                    ));
                }
            }
            let is_auto_land = body[6]
                .as_array()
                .is_ok_and(|a| a.len() == 2 && a[0].as_u64() == Ok(2));
            for raw_it in win[5].as_array()? {
                let it = raw_it.as_array()?;
                if it.len() != 9 {
                    return Err(CoreError::InvalidFrame(
                        "CommitLanding item expects 9 fields".into(),
                    ));
                }
                let chg = it[0].as_text()?;
                fp.read(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
                fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                if is_auto_land {
                    if let Some(qreads) = state.queue_caller_reads.get(&(
                        repo.to_owned(),
                        branch.to_owned(),
                        chg.to_owned(),
                    )) {
                        for k in qreads {
                            fp.read(k.clone());
                        }
                    }
                }
                if !it[5].is_null() {
                    fp.read(FootprintKey::RepoTier3Wildcard(repo.to_owned()));
                }
                let s_app = it[1].as_array()?;
                let app_val = cbor_decode(s_app[0].as_bytes()?)?;
                let app_arr = app_val.as_array()?;
                let it_sp = app_arr[8].as_text()?;
                fp.read(FootprintKey::Principal(it_sp.to_owned()));
                fp.read(FootprintKey::KeyOwner(0, it_sp.to_owned()));
                add_role_reads(&mut fp, Some(repo), it_sp, ALL_ROLE_IDS);
                let aauth = s_app[1].as_array()?;
                if aauth[0].as_u64()? == 0 {
                    fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&aauth[1])?));
                } else if aauth[0].as_u64()? == 1 {
                    let links = extract_token_grant_links(
                        &state.identity,
                        aauth[1].as_array()?[0].as_array()?,
                    )?;
                    for k in
                        delegated_caller_grant_reads(Some(repo), it_sp, ALL_ROLE_IDS, &links)?
                    {
                        fp.read(k);
                    }
                }
                if let Some(qe) = state.train.queue_entries.get(&(
                    repo.to_owned(),
                    branch.to_owned(),
                    chg.to_owned(),
                )) {
                    if let Some(ref grp) = qe.co_land_group {
                        fp.consumed_coland_groups.push(grp.group_id.clone());
                    }
                }
            }
        }
        18 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ReleaseLifecycle missing scope_repo".into())
            })?;
            let sub = body[1].as_array()?;
            if body[0].as_u64()? == 0 {
                let b = sub[0].as_array()?;
                let rel_id = b[2].as_text()?;
                let build_rid = Digest::from_cbor(&b[7])?;
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem = sub[4].as_text()?;
                fp.read(FootprintKey::RepoRoster(repo.to_owned()));
                fp.read(FootprintKey::Principal(sponsor.to_owned()));
                add_evidence_reads(state, &mut fp, repo, &build_rid, false);
                add_active_qual_reads(state, &mut fp, repo);
                for k in caller_auth_reads(
                    state,
                    &sub[6],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                for pm in sub[1].as_array()? {
                    fp.read(FootprintKey::RepoPack(
                        repo.to_owned(),
                        pm.as_array()?[0].as_text()?.to_owned(),
                    ));
                }
                fp.write(FootprintKey::RepoRelease(
                    repo.to_owned(),
                    rel_id.to_owned(),
                ));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            } else {
                let rel_id = sub[0].as_text()?;
                let new_status = sub[1].as_u64()?;
                fp.read(FootprintKey::RepoRoster(repo.to_owned()));
                fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
                add_active_qual_reads(state, &mut fp, repo);
                for ev in sub[2].as_array()? {
                    let d = Digest::from_cbor(ev)?;
                    add_evidence_reads(state, &mut fp, repo, &d, new_status == 2);
                }
                fp.write(FootprintKey::RepoRelease(
                    repo.to_owned(),
                    rel_id.to_owned(),
                ));
                if new_status == 1 {
                    if let Some(rel) = state.releases.get(&(repo.to_owned(), rel_id.to_owned())) {
                        fp.write(FootprintKey::RepoTrackVerified(
                            repo.to_owned(),
                            rel.track.clone(),
                        ));
                    }
                }
            }
        }
        19 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("SequenceEvent missing scope_repo".into())
            })?;
            let sub = body[1].as_array()?;
            if body[0].as_u64()? == 0 {
                let sname = sub[0].as_text()?;
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem = sub[4].as_text()?;
                for k in caller_auth_reads(
                    state,
                    &sub[6],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                fp.write(FootprintKey::RepoSeq(repo.to_owned(), sname.to_owned()));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            } else {
                let ikey_enc = cbor_encode(&sub[0])?;
                let actor = sub[4].as_text()?;
                let sponsor = sub[5].as_text()?;
                let idem = sub[6].as_text()?;
                for k in caller_auth_reads(
                    state,
                    &sub[8],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                if !sub[2].is_null() {
                    fp.read(FootprintKey::RepoRelease(
                        repo.to_owned(),
                        sub[2].as_text()?.to_owned(),
                    ));
                }
                fp.write(FootprintKey::RepoIrreversible(
                    repo.to_owned(),
                    Some(ikey_enc),
                ));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            }
        }
        21 => {
            let ns = body[0].as_text()?;
            let ek = body[2].as_text()?;
            let idem = body[6].as_text()?;
            let mut actor_idem = frame_node.to_owned();
            if !body[7].is_null() {
                let tchain = body[7].as_array()?[0].as_array()?;
                let links = extract_token_grant_links(&state.identity, tchain)?;
                let leaf_claims = cbor_decode(tchain[tchain.len() - 1].as_array()?[0].as_bytes()?)?;
                let lc = leaf_claims.as_array()?;
                actor_idem = lc[5].as_text()?.to_owned();
                let sp = lc[7].as_text()?;
                for k in delegated_caller_grant_reads(scope_repo, sp, ROLE_PERMS_MODULE, &links)? {
                    fp.read(k);
                }
            }
            fp.write(FootprintKey::RepoModule(
                scope_repo.map(str::to_owned),
                ns.to_owned(),
                ek.to_owned(),
            ));
            fp.write(FootprintKey::Idem(
                scope_repo.map(str::to_owned),
                actor_idem,
                idem.to_owned(),
            ));
            if let Some(r) = scope_repo {
                for pm in body[4].as_array()? {
                    fp.write(FootprintKey::RepoPack(
                        r.to_owned(),
                        pm.as_array()?[0].as_text()?.to_owned(),
                    ));
                }
                for rr in body[5].as_array()? {
                    fp.write(FootprintKey::RepoPack(
                        r.to_owned(),
                        rr.as_array()?[1].as_text()?.to_owned(),
                    ));
                }
            }
        }
        _ => {}
    }

    Ok(fp)
}
