//! Minimal durable Ring 0 `MergeTrain` admission/revocation/landing state machine (`A03`, `v0.33`).
//!
//! Covers:
//! - Hash-agile `CoLandGroupSpec` `MemberTag` and sorted `group_commit` (`PS-WIRE-LOG-05`).
//! - Repository-local zero-cascade `Enqueue`, caller-only `Withdraw`, and evidence-backed `EvictToNeedsRepair`.
//! - `v0.33` `constrained_auto_enq_blocked` protecting both `co_land_group != None` AND `depends_on_change != None`
//!   (cleared solely by caller-authenticated unconstrained solo `Enqueue` or `CommitLanding`, never `PublishRevision`).
//! - `v0.32` Merkle-only `retract_is_full_rollback = shape1_ok && !shape3_ok` precedence across `landed_on_branch` vs
//!   `dep_landed_on_branch`.
//! - `v0.32` erasure- and chunk-safe `EvictReason::MergeConflict` detection (`has_evict_merge_conflict`).
//! - `is_head_landed` multi-head protection and live `enqueued_by` credential verification on `WriterAutonomous` landing.

use std::collections::{BTreeMap, BTreeSet};

use wvn_core::bounds::{MAX_QUEUE_DEPENDENCY_DEPTH, PositiveSqlInt};
use wvn_core::cbor::{CborValue, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, domain_digest_parts, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, QueueAdmissionId, validate_segment_id, validate_slash_id};
use wvn_core::merge::clean_auto_restack_3way;

/// Maximum live heads of one Change (`PS-WIRE-LOG-03`).
const MAX_CHANGE_HEADS: usize = 16;

/// Maximum items in each repository's CommitLanding window (`PS-WIRE-LOG-05`).
const MAX_LANDING_WINDOW_ITEMS: usize = 64;

/// `ChangeStatus` wire discriminants (`PS-WIRE-LOG-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ChangeStatus {
    Wip = 0,
    Ready = 1,
    Divergent = 2,
    Approved = 3,
    Queued = 4,
    Landed = 5,
    NeedsRepair = 6,
    Abandoned = 7,
}

/// Cryptographic atomic multi-repo co-landing commitment (`PS-WIRE-LOG-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoLandGroupSpec {
    pub group_id: FixedUlid,
    pub member_nonce: [u8; 32],
    pub expected_repos: u8,
    pub group_commit: Digest,
}

impl CoLandGroupSpec {
    pub fn validate(&self) -> Result<()> {
        if !(2..=16).contains(&self.expected_repos) {
            return Err(CoreError::protocol(
                "ERR_INVALID_COLAND_GROUP",
                format!(
                    "CoLandGroupSpec.expected_repos {} outside 2..=16",
                    self.expected_repos
                ),
            ));
        }
        Ok(())
    }
}

/// Build the exact domain-separated `MemberTag` preimage (`PS-WIRE-LOG-05`, `QueueCohort.input`).
pub fn coland_member_tag_preimage(
    member_nonce: &[u8; 32],
    repo_id: &str,
    branch: &str,
    change_id: &str,
) -> Result<Vec<u8>> {
    validate_segment_id(repo_id)?;
    validate_slash_id(branch)?;
    validate_segment_id(change_id)?;
    let triple = cbor_encode(&CborValue::Array(vec![
        CborValue::Text(repo_id.to_owned()),
        CborValue::Text(branch.to_owned()),
        CborValue::Text(change_id.to_owned()),
    ]))?;
    let mut pre = Vec::with_capacity(domains::COLAND.len() + 1 + member_nonce.len() + triple.len());
    pre.extend_from_slice(domains::COLAND);
    pre.push(b'M');
    pre.extend_from_slice(member_nonce);
    pre.extend_from_slice(&triple);
    Ok(pre)
}

/// Compute `MemberTag_j = Digest(alg, "wvn-coland-v1\0" || "M" || member_nonce_j || encode([r_j, b_j, c_j]))`.
pub fn compute_coland_member_tag(
    alg: HashAlg,
    member_nonce: &[u8; 32],
    repo_id: &str,
    branch: &str,
    change_id: &str,
) -> Result<Digest> {
    let pre = coland_member_tag_preimage(member_nonce, repo_id, branch, change_id)?;
    Ok(domain_digest_parts(alg, &[], &[&pre]))
}

/// Build the exact domain-separated `group_commit` preimage (`PS-WIRE-LOG-05`, `QueueCohort.groupInput`).
pub fn coland_group_commit_preimage(
    group_id: &FixedUlid,
    member_tags: &[Digest],
) -> Result<Vec<u8>> {
    if !(2..=16).contains(&member_tags.len()) {
        return Err(CoreError::protocol(
            "ERR_INVALID_COLAND_GROUP",
            format!(
                "CoLandGroupSpec requires 2..=16 member tags, got {}",
                member_tags.len()
            ),
        ));
    }
    let mut encoded_tags: Vec<(Vec<u8>, CborValue)> = Vec::with_capacity(member_tags.len());
    for t in member_tags {
        let cv = t.to_cbor();
        encoded_tags.push((cbor_encode(&cv)?, cv));
    }
    encoded_tags.sort_by(|a, b| a.0.cmp(&b.0));
    let sorted_cbor: Vec<CborValue> = encoded_tags.into_iter().map(|(_, cv)| cv).collect();
    let payload = cbor_encode(&CborValue::Array(vec![
        CborValue::Text(group_id.as_str().to_owned()),
        CborValue::Array(sorted_cbor),
    ]))?;
    let mut pre = Vec::with_capacity(domains::COLAND.len() + 1 + payload.len());
    pre.extend_from_slice(domains::COLAND);
    pre.push(b'G');
    pre.extend_from_slice(&payload);
    Ok(pre)
}

/// Compute `group_commit = Digest(alg, "wvn-coland-v1\0" || "G" || encode([group_id, sorted_by_cbor(member_tags)]))`.
pub fn compute_coland_group_commit(
    alg: HashAlg,
    group_id: &FixedUlid,
    member_tags: &[Digest],
) -> Result<Digest> {
    let pre = coland_group_commit_preimage(group_id, member_tags)?;
    Ok(domain_digest_parts(alg, &[], &[&pre]))
}

/// Snapshot of caller credentials captured on caller-authenticated `Enqueue` (`PS-WIRE-LOG-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnqueuedBy {
    pub sponsor_id: String,
    pub actors: Vec<String>,
    pub key_ids: Vec<Digest>,
    pub token_ids: Vec<[u8; 16]>,
    pub issuer_ids: Vec<String>,
}

/// Active credential/revocation view queried on `WriterAutonomous` `CommitLanding`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CredentialStatus {
    pub revoked_principals: BTreeSet<String>,
    pub revoked_keys: BTreeSet<Digest>,
    pub revoked_tokens: BTreeSet<[u8; 16]>,
    pub revoked_issuers: BTreeSet<String>,
    /// `(repo_id, sponsor_id)` pairs holding a live `QueueManage` role (`RoleId ∈ {0, 1, 2}`).
    pub queue_manage_sponsors: BTreeSet<(String, String)>,
}

impl CredentialStatus {
    #[must_use]
    pub fn is_enqueued_by_live(&self, repo_id: &str, cred: &EnqueuedBy) -> bool {
        if self.revoked_principals.contains(&cred.sponsor_id) {
            return false;
        }
        if !self
            .queue_manage_sponsors
            .contains(&(repo_id.to_owned(), cred.sponsor_id.clone()))
        {
            return false;
        }
        if cred
            .actors
            .iter()
            .any(|a| self.revoked_principals.contains(a))
        {
            return false;
        }
        if cred.key_ids.iter().any(|k| self.revoked_keys.contains(k)) {
            return false;
        }
        if cred
            .token_ids
            .iter()
            .any(|t| self.revoked_tokens.contains(t))
        {
            return false;
        }
        if cred
            .issuer_ids
            .iter()
            .any(|iss| self.revoked_issuers.contains(iss))
        {
            return false;
        }
        true
    }
}

/// Active Ring 0 `QueueEntry` (`PS-WIRE-LOG-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueueEntry {
    pub qadm_id: QueueAdmissionId,
    pub repo_id: String,
    pub branch: String,
    pub change_id: String,
    pub expected_rev: Digest,
    pub depends_on_change: Option<String>,
    pub co_land_group: Option<CoLandGroupSpec>,
    pub enqueued_by: Option<EnqueuedBy>,
}

/// Minimal durable `Change` projection owned by the Ring 0 `MergeTrain` (`PS-WIRE-LOG-03`, `PS-WIRE-LOG-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChangeRecord {
    pub heads: Vec<Digest>,
    pub landed_revs: BTreeSet<Digest>,
    pub status: ChangeStatus,
    pub last_landed_ms: u64,
    pub approvals_cleared_ms: u64,
    pub approvals_cleared_ordinal: Option<u64>,
    /// Map of `approved_rev -> approve_ordinal` for logged `ApproveRevision` (`tag = 12`) entries.
    pub logged_approvals: BTreeMap<Digest, u64>,
}

impl ChangeRecord {
    #[must_use]
    pub fn new_empty_wip() -> Self {
        Self {
            heads: Vec::new(),
            landed_revs: BTreeSet::new(),
            status: ChangeStatus::Wip,
            last_landed_ms: 0,
            approvals_cleared_ms: 0,
            approvals_cleared_ordinal: None,
            logged_approvals: BTreeMap::new(),
        }
    }

    #[must_use]
    pub fn new_with_head(head: Digest, status: ChangeStatus) -> Self {
        Self {
            heads: vec![head],
            landed_revs: BTreeSet::new(),
            status,
            last_landed_ms: 0,
            approvals_cleared_ms: 0,
            approvals_cleared_ordinal: None,
            logged_approvals: BTreeMap::new(),
        }
    }

    /// `is_head_landed(ch) = (∃ h ∈ ch.heads, h ∈ ch.landed_revs)` (`PS-WIRE-LOG-03`).
    #[must_use]
    pub fn is_head_landed(&self) -> bool {
        self.heads.iter().any(|h| self.landed_revs.contains(h))
    }

    #[must_use]
    pub fn has_live_approval_for_sole_head(&self) -> bool {
        if self.heads.len() != 1 {
            return false;
        }
        let Some(&ord) = self.logged_approvals.get(&self.heads[0]) else {
            return false;
        };
        match self.approvals_cleared_ordinal {
            None => true,
            Some(cleared) => ord > cleared,
        }
    }
}

/// File entry snapshot used for `v0.32`/`v0.33` erasure- and chunk-safe `EvictReason::MergeConflict`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeFileVersion {
    pub exists: bool,
    pub is_regular: bool,
    pub is_chunked: bool,
    pub executable: bool,
    pub blob_id: Option<Digest>,
    /// `None` if blob bytes were erased via `RedactContent` or otherwise unavailable.
    pub bytes: Option<Vec<u8>>,
}

impl TreeFileVersion {
    #[must_use]
    pub fn absent() -> Self {
        Self {
            exists: false,
            is_regular: false,
            is_chunked: false,
            executable: false,
            blob_id: None,
            bytes: None,
        }
    }

    /// Structural identity equality (matches `TreeEntry` metadata regardless of byte availability).
    #[must_use]
    pub fn entry_eq(&self, other: &Self) -> bool {
        self.exists == other.exists
            && self.is_regular == other.is_regular
            && self.is_chunked == other.is_chunked
            && self.executable == other.executable
            && self.blob_id == other.blob_id
    }
}

/// Normative `v0.32`/`v0.33` `EvictReason::MergeConflict` check (`PS-WIRE-LOG-05`).
///
/// Counts any path modified on both sides (`vt != vb && va != vb && va != vt`) as conflicting
/// whenever any of the three versions is absent, non-regular, chunked (`is_chunked == true`),
/// has mismatched `executable` mode, has unavailable/erased blob bytes, or fails `CleanAutoRestack3Way`.
#[must_use]
pub fn has_evict_merge_conflict(
    base: &BTreeMap<String, TreeFileVersion>,
    tip: &BTreeMap<String, TreeFileVersion>,
    cand: &BTreeMap<String, TreeFileVersion>,
) -> bool {
    let absent = TreeFileVersion::absent();
    let mut paths: BTreeSet<&str> = BTreeSet::new();
    for k in base.keys() {
        paths.insert(k.as_str());
    }
    for k in tip.keys() {
        paths.insert(k.as_str());
    }
    for k in cand.keys() {
        paths.insert(k.as_str());
    }

    for path in paths {
        let vb = base.get(path).unwrap_or(&absent);
        let vt = tip.get(path).unwrap_or(&absent);
        let va = cand.get(path).unwrap_or(&absent);

        if vt.entry_eq(vb) || va.entry_eq(vb) || va.entry_eq(vt) {
            continue;
        }
        // Both sides modified `path` differently!
        if !vb.exists
            || !vt.exists
            || !va.exists
            || !vb.is_regular
            || !vt.is_regular
            || !va.is_regular
            || vb.is_chunked
            || vt.is_chunked
            || va.is_chunked
            || vb.executable != vt.executable
            || vb.executable != va.executable
        {
            return true;
        }
        let (Some(bb), Some(bt), Some(ba)) = (&vb.bytes, &vt.bytes, &va.bytes) else {
            return true;
        };
        if clean_auto_restack_3way(bb, ba, bt).is_none() {
            return true;
        }
    }
    false
}

/// Exact `v0.32`/`v0.33` Merkle-only full-rollback classification (`PS-WIRE-LOG-05`).
///
/// `shape1_ok = (R_cand.tree == Rev(revert_rev_id).base_tree)`
/// `shape3_ok = (expected_tip != revert_rev_id && R_cand.tree == expected_tip.tree)`
/// Evaluated strictly from immutable Merkle `TreeId`s so later `RedactContent` erasures
/// can never reclassify a retraction or flip `dep_landed_on_branch`!
#[must_use]
pub const fn retract_is_full_rollback(shape1_ok: bool, shape3_ok: bool) -> bool {
    shape1_ok && !shape3_ok
}

/// Durable Ring 0 `MergeTrain` state (`PS-PROJ-06`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MergeTrainState {
    pub next_qadm_id: BTreeMap<String, u64>,
    pub changes: BTreeMap<(String, String), ChangeRecord>,
    pub queue_entries: BTreeMap<(String, String, String), QueueEntry>,
    pub auto_enq_blocked: BTreeSet<(String, String, String)>,
    pub constrained_auto_enq_blocked: BTreeSet<(String, String, String)>,
    /// `(repo_id, branch) -> live non-retracted RevisionIds` (for `PublishRelease`).
    pub landed_on_branch: BTreeMap<(String, String), BTreeSet<Digest>>,
    /// `(repo_id, branch) -> change_id -> live landed RevisionIds` (for `depends_on_change`).
    pub dep_landed_on_branch: BTreeMap<(String, String), BTreeMap<String, BTreeSet<Digest>>>,
    pub landed_co_land_groups: BTreeSet<FixedUlid>,
}

/// Request arguments for `MergeTrainState::enqueue`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnqueueParams {
    pub repo_id: String,
    pub branch: String,
    pub change_id: String,
    pub qadm_id: QueueAdmissionId,
    pub expected_rev: Digest,
    pub depends_on_change: Option<String>,
    pub co_land_group: Option<CoLandGroupSpec>,
    pub is_writer_autonomous: bool,
    pub auto_enqueue_enabled: bool,
    pub auto_base_chain_landed: bool,
    pub enqueued_by: Option<EnqueuedBy>,
}

/// One landing item inside a co-framed `CommitLanding` (`PS-WIRE-LOG-05`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitLandingItem {
    pub change_id: String,
    pub revision_id: Digest,
    pub landed_at_ms: u64,
}

/// One per-repository `CommitLanding` inside a co-framed landing group.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepoCommitLanding {
    pub repo_id: String,
    pub repo_alg: HashAlg,
    pub branch: String,
    pub is_writer_autonomous: bool,
    pub auto_land_enabled: bool,
    pub items: Vec<CommitLandingItem>,
}

impl MergeTrainState {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn expected_next_qadm_id(&self, repo_id: &str) -> u64 {
        self.next_qadm_id.get(repo_id).copied().unwrap_or(1)
    }

    #[must_use]
    pub fn is_dep_landed_on_branch(&self, repo_id: &str, branch: &str, change_id: &str) -> bool {
        self.dep_landed_on_branch
            .get(&(repo_id.to_owned(), branch.to_owned()))
            .and_then(|m| m.get(change_id))
            .is_some_and(|revs| !revs.is_empty())
    }

    fn is_queued_on_any_branch(&self, repo_id: &str, change_id: &str) -> bool {
        self.queue_entries
            .keys()
            .any(|(r, _b, c)| r == repo_id && c == change_id)
    }

    fn recompute_unblocked_status(
        &self,
        repo_id: &str,
        change_id: &str,
        ch: &ChangeRecord,
    ) -> ChangeStatus {
        if ch.is_head_landed() {
            ChangeStatus::Landed
        } else if ch.status == ChangeStatus::Abandoned {
            ChangeStatus::Abandoned
        } else if self.is_queued_on_any_branch(repo_id, change_id) {
            ChangeStatus::Queued
        } else if ch.heads.len() > 1 {
            ChangeStatus::Divergent
        } else if ch.heads.is_empty() {
            ChangeStatus::Wip
        } else if ch.has_live_approval_for_sole_head() {
            ChangeStatus::Approved
        } else {
            ChangeStatus::Ready
        }
    }

    /// Apply `QueueTransition::Enqueue` (`tag = 16`, variant `0`) with full `v0.33` guards.
    pub fn enqueue(&mut self, p: EnqueueParams) -> Result<()> {
        validate_segment_id(&p.repo_id)?;
        validate_slash_id(&p.branch)?;
        validate_segment_id(&p.change_id)?;

        let expected_qadm = self.expected_next_qadm_id(&p.repo_id);
        if p.qadm_id.raw().get() != expected_qadm {
            return Err(CoreError::protocol(
                "ERR_QADM_ID_MISMATCH",
                format!(
                    "expected qadm_id {expected_qadm}, got {}",
                    p.qadm_id.raw().get()
                ),
            ));
        }

        let key = (p.repo_id.clone(), p.branch.clone(), p.change_id.clone());
        let ch = self
            .changes
            .get(&(p.repo_id.clone(), p.change_id.clone()))
            .ok_or_else(|| {
                CoreError::protocol(
                    "ERR_CHANGE_NOT_FOUND",
                    format!("missing change {}", p.change_id),
                )
            })?;

        if ch.is_head_landed() {
            return Err(CoreError::protocol(
                "ERR_CHANGE_ALREADY_LANDED",
                "cannot enqueue Change with a landed head",
            ));
        }
        if ch.status == ChangeStatus::Abandoned {
            return Err(CoreError::protocol(
                "ERR_CHANGE_ABANDONED",
                "cannot enqueue Abandoned Change",
            ));
        }
        if ch.heads.len() != 1 || ch.heads[0] != p.expected_rev {
            return Err(CoreError::protocol(
                "ERR_EXPECTED_REV_MISMATCH",
                "Enqueue requires sole head == expected_rev",
            ));
        }
        // A live admission is never replaced (`QueueCut.fresh`): that would drop the credentials and
        // constraints recorded for the caller who made it.
        if self.is_queued_on_any_branch(&p.repo_id, &p.change_id) {
            return Err(CoreError::protocol(
                "ERR_CHANGE_ALREADY_QUEUED",
                format!("Change {:?} already has an active QueueEntry", p.change_id),
            ));
        }
        // `CommitLanding` reads a missing `enqueued_by` as "admitted by the writer itself".
        if p.is_writer_autonomous == p.enqueued_by.is_some() {
            return Err(CoreError::protocol(
                "ERR_ENQUEUED_BY_MISMATCH",
                "enqueued_by must be recorded on caller-authenticated Enqueue, and only there",
            ));
        }

        if p.is_writer_autonomous {
            if !p.auto_enqueue_enabled {
                return Err(CoreError::protocol(
                    "ERR_AUTO_ENQUEUE_DISABLED",
                    "branch policy has auto_enqueue == false",
                ));
            }
            if p.depends_on_change.is_some() || p.co_land_group.is_some() {
                return Err(CoreError::protocol(
                    "ERR_WRITER_AUTO_CONSTRAINED_ENQUEUE",
                    "WriterAutonomous Enqueue cannot declare depends_on_change or co_land_group",
                ));
            }
            if self.auto_enq_blocked.contains(&key)
                || self.constrained_auto_enq_blocked.contains(&key)
            {
                return Err(CoreError::protocol(
                    "ERR_AUTO_ENQUEUE_BLOCKED",
                    "Change is blocked from WriterAutonomous auto_enqueue",
                ));
            }
            if ch.status == ChangeStatus::NeedsRepair {
                return Err(CoreError::protocol(
                    "ERR_AUTO_ENQUEUE_NEEDS_REPAIR",
                    "cannot auto_enqueue a NeedsRepair Change",
                ));
            }
            if !p.auto_base_chain_landed {
                return Err(CoreError::protocol(
                    "ERR_AUTO_ENQUEUE_UNLANDED_BASE",
                    "WriterAutonomous ancestor base_revision is not landed",
                ));
            }
        }

        if let Some(ref dep) = p.depends_on_change {
            validate_segment_id(dep)?;
            if dep == &p.change_id {
                return Err(CoreError::protocol(
                    "ERR_DEPENDENCY_CYCLE",
                    "Change cannot depend on itself",
                ));
            }
            let dep_landed = self.is_dep_landed_on_branch(&p.repo_id, &p.branch, dep);
            let dep_queued = self.queue_entries.contains_key(&(
                p.repo_id.clone(),
                p.branch.clone(),
                dep.clone(),
            ));
            if !dep_landed && !dep_queued {
                return Err(CoreError::protocol(
                    "ERR_DEPENDENCY_NOT_READY",
                    format!("depends_on_change {dep:?} is neither landed nor queued on branch"),
                ));
            }
            if dep_queued {
                let mut visited = BTreeSet::new();
                visited.insert(p.change_id.clone());
                let mut cur = Some(dep.clone());
                let mut depth = 0usize;
                while let Some(c) = cur {
                    depth += 1;
                    if depth > MAX_QUEUE_DEPENDENCY_DEPTH {
                        return Err(CoreError::protocol(
                            "ERR_DEPENDENCY_DEPTH_EXCEEDED",
                            "depends_on_change chain exceeds 64",
                        ));
                    }
                    if !visited.insert(c.clone()) {
                        return Err(CoreError::protocol(
                            "ERR_DEPENDENCY_CYCLE",
                            "cycle detected in depends_on_change chain",
                        ));
                    }
                    cur = self
                        .queue_entries
                        .get(&(p.repo_id.clone(), p.branch.clone(), c))
                        .and_then(|qe| qe.depends_on_change.clone());
                }
            }
        }

        if let Some(ref grp) = p.co_land_group {
            grp.validate()?;
            if grp.group_commit.alg() != p.expected_rev.alg() {
                return Err(CoreError::protocol(
                    "ERR_COLAND_GROUP_MISMATCH",
                    "CoLandGroupSpec.group_commit algorithm must match repository hash algorithm",
                ));
            }
            if self.landed_co_land_groups.contains(&grp.group_id) {
                return Err(CoreError::protocol(
                    "ERR_COLAND_GROUP_ALREADY_LANDED",
                    format!("co-land group {} already landed", grp.group_id.as_str()),
                ));
            }
            // Reject duplicate active group_id in the same repo.
            for (k, qe) in &self.queue_entries {
                if k.0 == p.repo_id
                    && qe
                        .co_land_group
                        .as_ref()
                        .is_some_and(|g| g.group_id == grp.group_id)
                {
                    return Err(CoreError::protocol(
                        "ERR_COLAND_GROUP_DUPLICATE_REPO",
                        format!(
                            "repo {} already has active QueueEntry for co-land group {}",
                            p.repo_id,
                            grp.group_id.as_str()
                        ),
                    ));
                }
            }
        }

        // Validate fallible admission-counter increment before mutating any state.
        let next_id = PositiveSqlInt::new(expected_qadm)?.checked_succ()?.get();

        // Update auto_enq_blocked / constrained_auto_enq_blocked per v0.33 rules.
        if !p.is_writer_autonomous {
            self.auto_enq_blocked.remove(&key);
            if p.co_land_group.is_some() || p.depends_on_change.is_some() {
                self.constrained_auto_enq_blocked.insert(key.clone());
            } else {
                // Caller-authenticated unconstrained solo Enqueue clears constrained_auto_enq_blocked.
                self.constrained_auto_enq_blocked.remove(&key);
            }
        }

        self.next_qadm_id.insert(p.repo_id.clone(), next_id);

        let entry = QueueEntry {
            qadm_id: p.qadm_id,
            repo_id: p.repo_id.clone(),
            branch: p.branch.clone(),
            change_id: p.change_id.clone(),
            expected_rev: p.expected_rev,
            depends_on_change: p.depends_on_change,
            co_land_group: p.co_land_group,
            enqueued_by: p.enqueued_by,
        };
        self.queue_entries.insert(key, entry);
        if let Some(ch_mut) = self.changes.get_mut(&(p.repo_id, p.change_id)) {
            ch_mut.status = ChangeStatus::Queued;
        }
        Ok(())
    }

    /// Apply caller-only single-entry `QueueTransition::Withdraw` (`tag = 16`, variant `1`, zero cascade).
    pub fn withdraw(
        &mut self,
        repo_id: &str,
        branch: &str,
        change_id: &str,
        is_writer_autonomous: bool,
    ) -> Result<()> {
        if is_writer_autonomous {
            return Err(CoreError::protocol(
                "ERR_WITHDRAW_MUST_BE_CALLER_AUTH",
                "QueueTransition::Withdraw is never permitted under WriterAutonomous",
            ));
        }
        let key = (repo_id.to_owned(), branch.to_owned(), change_id.to_owned());
        if self.queue_entries.remove(&key).is_none() {
            return Err(CoreError::protocol(
                "ERR_NOT_QUEUED",
                format!("Change {change_id:?} is not queued on ({repo_id}, {branch})"),
            ));
        }
        self.auto_enq_blocked.insert(key);
        let ch_key = (repo_id.to_owned(), change_id.to_owned());
        if let Some(ch) = self.changes.get(&ch_key).cloned() {
            let new_status = self.recompute_unblocked_status(repo_id, change_id, &ch);
            if let Some(ch_mut) = self.changes.get_mut(&ch_key) {
                ch_mut.status = new_status;
            }
        }
        Ok(())
    }

    /// Apply single-entry `QueueTransition::EvictToNeedsRepair` (`tag = 16`, variant `2`, zero cascade).
    pub fn evict_to_needs_repair(
        &mut self,
        repo_id: &str,
        branch: &str,
        change_id: &str,
        qadm_id: QueueAdmissionId,
    ) -> Result<()> {
        let key = (repo_id.to_owned(), branch.to_owned(), change_id.to_owned());
        let Some(existing) = self.queue_entries.get(&key) else {
            return Err(CoreError::protocol(
                "ERR_NOT_QUEUED",
                format!("Change {change_id:?} is not queued on ({repo_id}, {branch})"),
            ));
        };
        if existing.qadm_id != qadm_id {
            return Err(CoreError::protocol(
                "ERR_QADM_ID_MISMATCH",
                "EvictToNeedsRepair qadm_id does not match active QueueEntry",
            ));
        }
        self.queue_entries.remove(&key);
        self.auto_enq_blocked.insert(key);
        let ch_key = (repo_id.to_owned(), change_id.to_owned());
        if let Some(ch_mut) = self.changes.get_mut(&ch_key) {
            if !ch_mut.is_head_landed() {
                ch_mut.status = ChangeStatus::NeedsRepair;
            }
        }
        Ok(())
    }

    /// Update queue & auto-enqueue state upon `PublishRevision` (`tag = 10`).
    ///
    /// Crucially per `v0.33`: non-`WriterAutonomous` `PublishRevision` clears `auto_enq_blocked`
    /// and removes `(repo_id, *, change_id)` from `queue_entries`, while **NEVER clearing
    /// `constrained_auto_enq_blocked`**!
    ///
    /// `prev_heads` must match the complete, ordered pre-state. The publication fold is responsible
    /// for deriving `new_heads` from the revision and its parents before applying this projection.
    /// `new_status` is the wire status, either `Wip`, `Ready`, or `Divergent` with several heads.
    pub fn on_publish_revision(
        &mut self,
        repo_id: &str,
        change_id: &str,
        prev_heads: &[Digest],
        new_heads: Vec<Digest>,
        new_status: ChangeStatus,
        is_writer_autonomous: bool,
    ) -> Result<()> {
        if !(1..=MAX_CHANGE_HEADS).contains(&new_heads.len()) {
            return Err(CoreError::BoundsViolation(
                "PublishRevision new_heads must hold 1..=16 heads",
            ));
        }
        let status_allowed = match new_status {
            ChangeStatus::Wip | ChangeStatus::Ready => true,
            ChangeStatus::Divergent => new_heads.len() > 1,
            _ => false,
        };
        if !status_allowed {
            return Err(CoreError::BoundsViolation(
                "PublishRevision new_status must be Wip or Ready, or Divergent with several heads",
            ));
        }
        let ch_key = (repo_id.to_owned(), change_id.to_owned());
        let current = self.changes.get(&ch_key);
        let heads = current.map_or(&[][..], |ch| ch.heads.as_slice());
        if prev_heads != heads {
            return Err(CoreError::protocol(
                "ERR_EXPECTED_HEADS_MISMATCH",
                "PublishRevision expected_heads differ from the current Change heads",
            ));
        }
        if is_writer_autonomous {
            if prev_heads.len() != 1 || new_heads.len() != 1 {
                return Err(CoreError::protocol(
                    "ERR_WRITER_AUTO_HEADS",
                    "WriterAutonomous PublishRevision requires 1-head -> 1-head transition",
                ));
            }
            if current.is_some_and(|ch| ch.is_head_landed() || ch.status == ChangeStatus::Landed) {
                return Err(CoreError::protocol(
                    "ERR_CHANGE_ALREADY_LANDED",
                    "WriterAutonomous PublishRevision requires an unlanded head",
                ));
            }
            let prev = &prev_heads[0];
            let next = &new_heads[0];
            let mut still_queued = false;
            for ((r, _b, c), qe) in &mut self.queue_entries {
                if r == repo_id && c == change_id && &qe.expected_rev == prev {
                    qe.expected_rev = next.clone();
                    still_queued = true;
                }
            }
            if let Some(ch) = self.changes.get_mut(&ch_key) {
                ch.heads = new_heads;
                if still_queued {
                    ch.status = ChangeStatus::Queued;
                } else {
                    ch.status = new_status;
                }
            }
            return Ok(());
        }

        // Caller-authenticated PublishRevision:
        // 1. Clear auto_enq_blocked for (repo_id, *, change_id).
        // 2. Preserve constrained_auto_enq_blocked UNCHANGED!
        // 3. Remove only (repo_id, *, change_id) from queue_entries (zero cascade).
        self.auto_enq_blocked
            .retain(|(r, _b, c)| !(r == repo_id && c == change_id));
        self.queue_entries
            .retain(|(r, _b, c), _| !(r == repo_id && c == change_id));

        let folded_status = if new_heads.len() > 1 {
            ChangeStatus::Divergent
        } else {
            new_status
        };
        match self.changes.get_mut(&ch_key) {
            Some(ch) => {
                ch.heads = new_heads;
                ch.status = folded_status;
            }
            None => {
                let mut ch = ChangeRecord::new_with_head(new_heads[0].clone(), folded_status);
                ch.heads = new_heads;
                self.changes.insert(ch_key, ch);
            }
        }
        Ok(())
    }

    /// Apply `ChangeLifecycle::WithdrawApprovals` (`tag = 11`, action `2`).
    pub fn on_withdraw_approvals(
        &mut self,
        repo_id: &str,
        change_id: &str,
        frame_ordinal: u64,
        frame_clock_ms: u64,
    ) -> Result<()> {
        let ch_key = (repo_id.to_owned(), change_id.to_owned());
        let ch = self.changes.get_mut(&ch_key).ok_or_else(|| {
            CoreError::protocol(
                "ERR_CHANGE_NOT_FOUND",
                format!("missing change {change_id}"),
            )
        })?;
        if ch.is_head_landed() || ch.status == ChangeStatus::Abandoned {
            return Err(CoreError::protocol(
                "ERR_WITHDRAW_APPROVALS_FORBIDDEN",
                "WithdrawApprovals forbidden when is_head_landed or Abandoned",
            ));
        }
        ch.approvals_cleared_ms = frame_clock_ms;
        ch.approvals_cleared_ordinal = Some(frame_ordinal);
        ch.logged_approvals.clear();

        let queued_keys: Vec<(String, String, String)> = self
            .queue_entries
            .keys()
            .filter(|(r, _b, c)| r == repo_id && c == change_id)
            .cloned()
            .collect();
        for k in queued_keys {
            self.queue_entries.remove(&k);
            self.auto_enq_blocked.insert(k);
        }
        let ch_snap = self.changes.get(&ch_key).cloned().expect("exists");
        let new_status = self.recompute_unblocked_status(repo_id, change_id, &ch_snap);
        if let Some(ch_mut) = self.changes.get_mut(&ch_key) {
            ch_mut.status = new_status;
        }
        Ok(())
    }

    /// Apply `ChangeLifecycle::Abandon` (`tag = 11`, action `1`), enforcing `is_head_landed` protection.
    ///
    /// Drops every head, so a later `PublishRevision` starts from `expected_heads == []`.
    pub fn on_abandon(&mut self, repo_id: &str, change_id: &str) -> Result<()> {
        let ch_key = (repo_id.to_owned(), change_id.to_owned());
        let ch = self.changes.get_mut(&ch_key).ok_or_else(|| {
            CoreError::protocol(
                "ERR_CHANGE_NOT_FOUND",
                format!("missing change {change_id}"),
            )
        })?;
        if ch.is_head_landed() {
            return Err(CoreError::protocol(
                "ERR_ABANDON_LANDED_HEAD_FORBIDDEN",
                "ChangeLifecycle::Abandon is forbidden whenever is_head_landed(Change) holds",
            ));
        }
        ch.heads.clear();
        ch.status = ChangeStatus::Abandoned;
        self.queue_entries
            .retain(|(r, _b, c), _| !(r == repo_id && c == change_id));
        Ok(())
    }

    /// Validate and commit a co-framed group of `CommitLanding` windows sharing `landing_group_id`
    /// (`withheld_count` is `0` in a full store or `>= expected_repos - 1` in a filtered bundle).
    ///
    /// `frame_clock_ms` is the frame's `journal_clock_ms`. It becomes `last_landed_ms`, so an approval
    /// signed before this frame can never authorize a later landing.
    pub fn commit_landing_group(
        &mut self,
        windows: &[RepoCommitLanding],
        creds: &CredentialStatus,
        frame_clock_ms: u64,
        withheld_count: usize,
    ) -> Result<()> {
        if windows.is_empty() || windows.len() > 16 {
            return Err(CoreError::protocol(
                "ERR_INVALID_LANDING_GROUP",
                "landing group must contain 1..=16 repositories",
            ));
        }
        let mut seen_repos: BTreeSet<&str> = BTreeSet::new();
        for w in windows {
            if !(1..=MAX_LANDING_WINDOW_ITEMS).contains(&w.items.len()) {
                return Err(CoreError::BoundsViolation(
                    "each CommitLanding window must contain 1..=64 items",
                ));
            }
            if !seen_repos.insert(w.repo_id.as_str()) {
                return Err(CoreError::protocol(
                    "ERR_DUPLICATE_REPO_IN_LANDING_GROUP",
                    format!("duplicate CommitLanding for repo {:?}", w.repo_id),
                ));
            }
        }

        // Track co-land groups represented across disclosed windows in this frame.
        struct DisclosedCoLandMember<'a> {
            repo_id: &'a str,
            repo_alg: HashAlg,
            branch: &'a str,
            change_id: &'a str,
            spec: CoLandGroupSpec,
        }
        let mut group_members: BTreeMap<FixedUlid, Vec<DisclosedCoLandMember<'_>>> =
            BTreeMap::new();

        // Phase 1: Validate every item against frozen pre-frame state (and intra-window prior items).
        for w in windows {
            let mut newly_landed_changes_in_window: BTreeSet<&str> = BTreeSet::new();
            for item in &w.items {
                if !(1..=frame_clock_ms).contains(&item.landed_at_ms) {
                    return Err(CoreError::BoundsViolation(
                        "landed_at_ms must be in 1..=frame journal_clock_ms",
                    ));
                }
                let qkey = (w.repo_id.clone(), w.branch.clone(), item.change_id.clone());
                let qentry = self.queue_entries.get(&qkey);

                if w.is_writer_autonomous {
                    if !w.auto_land_enabled {
                        return Err(CoreError::protocol(
                            "ERR_AUTO_LAND_DISABLED",
                            "WriterAutonomous CommitLanding requires auto_land == true",
                        ));
                    }
                    let Some(qe) = qentry else {
                        return Err(CoreError::protocol(
                            "ERR_WRITER_AUTO_NOT_QUEUED",
                            format!(
                                "WriterAutonomous CommitLanding requires active QueueEntry for {:?}",
                                item.change_id
                            ),
                        ));
                    };
                    if qe.expected_rev != item.revision_id {
                        return Err(CoreError::protocol(
                            "ERR_WRITER_AUTO_NOT_QUEUED",
                            "active QueueEntry.expected_rev does not match landed revision_id",
                        ));
                    }
                    if qe
                        .enqueued_by
                        .as_ref()
                        .is_some_and(|cred| !creds.is_enqueued_by_live(&w.repo_id, cred))
                    {
                        return Err(CoreError::protocol(
                            "ERR_QUEUE_CALLER_REVOKED",
                            "enqueued_by caller credentials revoked or lost QueueManage role",
                        ));
                    }
                }

                if let Some(qe) = qentry {
                    if let Some(ref dep) = qe.depends_on_change {
                        let dep_ready = self.is_dep_landed_on_branch(&w.repo_id, &w.branch, dep)
                            || newly_landed_changes_in_window.contains(dep.as_str());
                        if !dep_ready {
                            return Err(CoreError::protocol(
                                "ERR_DEPENDENCY_NOT_LANDED",
                                format!(
                                    "depends_on_change {dep:?} has no live landed revision on ({}, {})",
                                    w.repo_id, w.branch
                                ),
                            ));
                        }
                    }
                    if let Some(ref grp) = qe.co_land_group {
                        group_members.entry(grp.group_id.clone()).or_default().push(
                            DisclosedCoLandMember {
                                repo_id: w.repo_id.as_str(),
                                repo_alg: w.repo_alg,
                                branch: w.branch.as_str(),
                                change_id: item.change_id.as_str(),
                                spec: grp.clone(),
                            },
                        );
                    }
                }

                let ch = self
                    .changes
                    .get(&(w.repo_id.clone(), item.change_id.clone()))
                    .ok_or_else(|| {
                        CoreError::protocol(
                            "ERR_CHANGE_NOT_FOUND",
                            format!("missing change {}", item.change_id),
                        )
                    })?;
                if ch.status == ChangeStatus::Abandoned {
                    return Err(CoreError::protocol(
                        "ERR_CHANGE_ABANDONED",
                        "cannot land Abandoned Change",
                    ));
                }
                if ch.heads.len() != 1 || ch.heads[0] != item.revision_id {
                    return Err(CoreError::protocol(
                        "ERR_EXPECTED_REV_MISMATCH",
                        "CommitLanding requires sole head == revision_id",
                    ));
                }
                if !newly_landed_changes_in_window.insert(item.change_id.as_str()) {
                    return Err(CoreError::protocol(
                        "ERR_DUPLICATE_CHANGE_IN_WINDOW",
                        format!(
                            "Change {:?} appears twice in one landing window",
                            item.change_id
                        ),
                    ));
                }
            }
        }

        // Phase 2: Verify co-land group completeness & exact cryptographic `group_commit`.
        for (gid, members) in &group_members {
            if self.landed_co_land_groups.contains(gid) {
                return Err(CoreError::protocol(
                    "ERR_COLAND_GROUP_ALREADY_LANDED",
                    format!("co-land group {} already landed", gid.as_str()),
                ));
            }
            let expected_repos = members[0].spec.expected_repos as usize;
            let mut distinct_repos: BTreeSet<&str> = BTreeSet::new();
            for m in members {
                if m.spec.expected_repos as usize != expected_repos {
                    return Err(CoreError::protocol(
                        "ERR_COLAND_GROUP_MISMATCH",
                        "mismatched expected_repos across co-land group members",
                    ));
                }
                if m.spec.group_commit.alg() != m.repo_alg {
                    return Err(CoreError::protocol(
                        "ERR_COLAND_GROUP_MISMATCH",
                        "CoLandGroupSpec.group_commit algorithm must match repository hash algorithm",
                    ));
                }
                if !distinct_repos.insert(m.repo_id) {
                    return Err(CoreError::protocol(
                        "ERR_COLAND_GROUP_DUPLICATE_REPO",
                        "duplicate repository in co-land group landing",
                    ));
                }
            }

            if withheld_count == 0 {
                if distinct_repos.len() != expected_repos {
                    return Err(CoreError::protocol(
                        "ERR_INCOMPLETE_COLAND_GROUP",
                        format!(
                            "co-land group {} expected {expected_repos} repos, got {}",
                            gid.as_str(),
                            distinct_repos.len()
                        ),
                    ));
                }
                // Compute each partner's MemberTag under THAT partner's own repository hash algorithm
                // (`PS-WIRE-LOG-05`, `QueueCohort.member`), then verify each member's `group_commit`
                // under its own repository algorithm (`QueueCohort.digest`).
                let mut tags = Vec::with_capacity(members.len());
                for m_j in members {
                    tags.push(compute_coland_member_tag(
                        m_j.repo_alg,
                        &m_j.spec.member_nonce,
                        m_j.repo_id,
                        m_j.branch,
                        m_j.change_id,
                    )?);
                }
                for m_i in members {
                    let computed = compute_coland_group_commit(m_i.repo_alg, gid, &tags)?;
                    if computed != m_i.spec.group_commit {
                        return Err(CoreError::protocol(
                            "ERR_COLAND_GROUP_MISMATCH",
                            format!(
                                "recomputed group_commit mismatch for co-land group {}",
                                gid.as_str()
                            ),
                        ));
                    }
                }
            } else if distinct_repos.len() + withheld_count < expected_repos {
                return Err(CoreError::protocol(
                    "ERR_INCOMPLETE_COLAND_GROUP",
                    "filtered bundle lacks enough withheld slots for co-land group",
                ));
            }
        }

        // Phase 3: Commit state updates atomically.
        for gid in group_members.keys() {
            self.landed_co_land_groups.insert(gid.clone());
        }
        for w in windows {
            let bkey = (w.repo_id.clone(), w.branch.clone());
            for item in &w.items {
                let qkey = (w.repo_id.clone(), w.branch.clone(), item.change_id.clone());
                self.queue_entries.remove(&qkey);
                self.auto_enq_blocked.remove(&qkey);
                self.constrained_auto_enq_blocked.remove(&qkey);

                self.landed_on_branch
                    .entry(bkey.clone())
                    .or_default()
                    .insert(item.revision_id.clone());
                self.dep_landed_on_branch
                    .entry(bkey.clone())
                    .or_default()
                    .entry(item.change_id.clone())
                    .or_default()
                    .insert(item.revision_id.clone());

                let ch_key = (w.repo_id.clone(), item.change_id.clone());
                let ch = self.changes.get_mut(&ch_key).expect("validated in phase 1");
                ch.landed_revs.insert(item.revision_id.clone());
                ch.last_landed_ms = frame_clock_ms;
                ch.status = ChangeStatus::Landed;
            }
        }

        Ok(())
    }

    /// Update `landed_on_branch` and `dep_landed_on_branch` on a verified `RetractRecord` landing (`v0.32`/`v0.33`).
    ///
    /// - `landed_on_branch` ALWAYS discards the full retracted suffix `[revert_rev_id .. expected_tip]`.
    /// - `dep_landed_on_branch` discards the full retracted suffix iff `retract_is_full_rollback(shape1_ok, shape3_ok)`,
    ///   otherwise (Shape 2 inverse 3-way merge or Shape 3 fix-forward) discards ONLY `revert_rev_id`!
    pub fn apply_retract_branch_sets(
        &mut self,
        repo_id: &str,
        branch: &str,
        revert_rev_id: &Digest,
        retracted_suffix: &[Digest],
        shape1_ok: bool,
        shape3_ok: bool,
    ) {
        let bkey = (repo_id.to_owned(), branch.to_owned());
        if let Some(landed) = self.landed_on_branch.get_mut(&bkey) {
            for r in retracted_suffix {
                landed.remove(r);
            }
        }
        let full_rollback = retract_is_full_rollback(shape1_ok, shape3_ok);
        if let Some(dep_map) = self.dep_landed_on_branch.get_mut(&bkey) {
            if full_rollback {
                for revs in dep_map.values_mut() {
                    for r in retracted_suffix {
                        revs.remove(r);
                    }
                }
            } else {
                for revs in dep_map.values_mut() {
                    revs.remove(revert_rev_id);
                }
            }
            dep_map.retain(|_, revs| !revs.is_empty());
        }
    }
}
