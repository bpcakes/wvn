//! O(frame-size) transactional rollback journal for `JournalReplayState`.
//!
//! Avoids cloning the full accumulated replay state (`O(N^2)` over `N` frames) while preserving
//! exact atomic rollback on any mid-frame error.

use wvn_cas::CatalogedPackMeta;
use wvn_core::crypto::{Digest, HashAlg};
use wvn_core::ids::FixedUlid;

use crate::auth::IdentityState;
use crate::footprint::FootprintKey;
use crate::frame::ClockChainState;
use crate::train::{ChangeRecord, QueueEntry};

use super::{
    ChangeAuthorSet, JournalPosition, JournalReplayState, ReplayDispatchedJob, ReplayReceipt,
    ReplayRelease, ReplaySettlement, ScopeQualKey, ScopeQualRecord,
};

#[derive(Debug)]
pub(crate) enum UndoOp {
    RestoreClock(Option<ClockChainState>),
    RestoreCurEpoch(u64),
    EpochOwner(u64, Option<String>),
    /// Full `IdentityState` snapshot pushed ONLY on rare admin/control frames (`tags 0, 3..=8`).
    IdentitySnapshot(Box<IdentityState>),
    PresentedToken([u8; 16], Option<Vec<u8>>),
    SeenGlobalId(String, bool),
    Repo(String, bool),
    RepoHashAlg(String, Option<HashAlg>),
    RepoSeed(String, Option<[u8; 32]>),
    Idem((Option<String>, String, String)),
    ActivePackRepoCreated(String),
    ActivePack(String, String, Option<CatalogedPackMeta>),
    SeenPackUlid(String, bool),
    TruncateRetiredRefs(usize),
    RetiredAtOrdinal(String, Option<u64>),
    TruncateRedactedLog(usize),
    LiveRedacted(String, Vec<u8>, bool),
    RepoTaintEpoch(String, Option<u64>),
    ScopeTaintGen((String, Vec<u8>), Option<u64>),
    BranchTip((String, String), Option<Digest>),
    BranchPolicy((String, String), Option<Digest>),
    PrimaryBranch(String, Option<String>),
    DispatchedJob((String, u8, String, u64), Option<ReplayDispatchedJob>),
    ExternalOpAttemptsPop(String, Vec<u8>),
    SettledAttempt((String, u8, String, u64), bool),
    Settlement((String, Digest), Option<ReplaySettlement>),
    Receipt((String, Digest), Option<ReplayReceipt>),
    EvidenceSigner((String, Digest), Option<(String, Digest)>),
    ScopeQual(ScopeQualKey, Option<ScopeQualRecord>),
    ScopeQualFootprint(ScopeQualKey, Option<(FootprintKey, Vec<FootprintKey>)>),
    ChangeAuthors((String, String), Option<ChangeAuthorSet>),
    LoggedApprovalEnvelope((String, String, String, Vec<u8>), Option<(u64, u64)>),
    Release((String, String), Option<ReplayRelease>),
    Sequence((String, String), Option<u64>),
    IrreversibleState((String, Option<String>, u8, String), Option<Digest>),
    LinkedExternalOp(String, Vec<u8>, bool),
    LandingGroupOrd(FixedUlid, Option<u64>),
    SeenReleaseId(String, bool),
    AllLandedInRepo(String, Digest, bool),
    QueueCallerReads((String, String, String), Option<Vec<FootprintKey>>),
    // Fine-grained MergeTrainState undo ops (strictly O(touched entries per frame)):
    TrainChange((String, String), Option<ChangeRecord>),
    TrainQueueEntry((String, String, String), Option<QueueEntry>),
    TrainAutoEnqBlocked((String, String, String), bool),
    TrainConstrainedBlocked((String, String, String), bool),
    TrainNextQadmId(String, Option<u64>),
    TrainLandedOnBranch((String, String), Digest, bool),
    TrainDepLandedOnBranch((String, String), String, Digest, bool),
    TrainLandedCoLandGroup(FixedUlid, bool),
}

/// Records exact inverse operations for every state mutation within one frame.
#[derive(Debug, Default)]
pub(crate) struct UndoLog {
    /// Current entry within the frame transaction, including withheld slots.
    pub(super) position: JournalPosition,
    ops: Vec<UndoOp>,
    identity_snapshotted: bool,
}

impl UndoLog {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn push(&mut self, op: UndoOp) {
        self.ops.push(op);
    }

    pub(super) fn projection_changes(&self) -> super::FrameChanges {
        let mut changes = super::FrameChanges::default();
        for op in &self.ops {
            match op {
                UndoOp::Idem(key) => {
                    changes.requests.insert(key.clone());
                }
                UndoOp::ActivePack(repo, key, _) => {
                    changes.packs.insert((repo.clone(), key.clone()));
                }
                UndoOp::BranchTip(key, _) => {
                    changes.branches.insert(key.clone());
                }
                UndoOp::TruncateRedactedLog(start) => {
                    changes.redacted_from.get_or_insert(*start);
                }
                _ => {}
            }
        }
        changes
    }

    /// Snapshot `state.identity` at most once per frame (only called by tags `0, 3..=8`).
    pub(crate) fn snapshot_identity_once(&mut self, state: &JournalReplayState) {
        if !self.identity_snapshotted {
            self.identity_snapshotted = true;
            self.ops
                .push(UndoOp::IdentitySnapshot(Box::new(state.identity.clone())));
        }
    }

    /// Snapshot all `MergeTrainState` entries associated with `(repo, chg)` before a change-level mutation.
    pub(crate) fn snapshot_train_change(
        &mut self,
        state: &JournalReplayState,
        repo: &str,
        chg: &str,
    ) {
        let ckey = (repo.to_owned(), chg.to_owned());
        self.ops.push(UndoOp::TrainChange(
            ckey.clone(),
            state.train.changes.get(&ckey).cloned(),
        ));
        for ((r, b, c), qe) in &state.train.queue_entries {
            if r == repo && c == chg {
                let qk = (r.clone(), b.clone(), c.clone());
                self.ops
                    .push(UndoOp::TrainQueueEntry(qk.clone(), Some(qe.clone())));
                self.ops.push(UndoOp::TrainAutoEnqBlocked(
                    qk.clone(),
                    state.train.auto_enq_blocked.contains(&qk),
                ));
                let was_constrained = state.train.constrained_auto_enq_blocked.contains(&qk);
                self.ops
                    .push(UndoOp::TrainConstrainedBlocked(qk, was_constrained));
            }
        }
        for (r, b, c) in &state.train.auto_enq_blocked {
            if r == repo && c == chg {
                self.ops.push(UndoOp::TrainAutoEnqBlocked(
                    (r.clone(), b.clone(), c.clone()),
                    true,
                ));
            }
        }
        for (r, b, c) in &state.train.constrained_auto_enq_blocked {
            if r == repo && c == chg {
                self.ops.push(UndoOp::TrainConstrainedBlocked(
                    (r.clone(), b.clone(), c.clone()),
                    true,
                ));
            }
        }
        for ((r, b, c), reads) in &state.queue_caller_reads {
            if r == repo && c == chg {
                self.ops.push(UndoOp::QueueCallerReads(
                    (r.clone(), b.clone(), c.clone()),
                    Some(reads.clone()),
                ));
            }
        }
    }

    /// Snapshot `(repo, branch, chg)` queue entry + blocked flags + `next_qadm_id` before a queue op.
    pub(crate) fn snapshot_train_queue_slot(
        &mut self,
        state: &JournalReplayState,
        repo: &str,
        branch: &str,
        chg: &str,
    ) {
        let ckey = (repo.to_owned(), chg.to_owned());
        let qkey = (repo.to_owned(), branch.to_owned(), chg.to_owned());
        self.ops.push(UndoOp::TrainChange(
            ckey.clone(),
            state.train.changes.get(&ckey).cloned(),
        ));
        self.ops.push(UndoOp::TrainQueueEntry(
            qkey.clone(),
            state.train.queue_entries.get(&qkey).cloned(),
        ));
        self.ops.push(UndoOp::TrainAutoEnqBlocked(
            qkey.clone(),
            state.train.auto_enq_blocked.contains(&qkey),
        ));
        self.ops.push(UndoOp::TrainConstrainedBlocked(
            qkey.clone(),
            state.train.constrained_auto_enq_blocked.contains(&qkey),
        ));
        self.ops.push(UndoOp::TrainNextQadmId(
            repo.to_owned(),
            state.train.next_qadm_id.get(repo).copied(),
        ));
        self.ops.push(UndoOp::QueueCallerReads(
            qkey.clone(),
            state.queue_caller_reads.get(&qkey).cloned(),
        ));
    }

    /// Roll back every recorded mutation in reverse chronological order.
    pub(crate) fn rollback(mut self, state: &mut JournalReplayState) {
        while let Some(op) = self.ops.pop() {
            match op {
                UndoOp::RestoreClock(prev) => state.clock = prev,
                UndoOp::RestoreCurEpoch(prev) => state.cur_epoch = prev,
                UndoOp::EpochOwner(ep, prev) => restore_map(&mut state.epoch_owner, ep, prev),
                UndoOp::IdentitySnapshot(prev) => state.identity = *prev,
                UndoOp::PresentedToken(tid, prev) => {
                    restore_map(&mut state.identity.seen_presented_tokens, tid, prev);
                }
                UndoOp::SeenGlobalId(id, existed) => {
                    restore_set(&mut state.identity.seen_global_ids, id, existed);
                }
                UndoOp::Repo(r, existed) => restore_set(&mut state.repos, r, existed),
                UndoOp::RepoHashAlg(r, prev) => restore_map(&mut state.repo_hash_algs, r, prev),
                UndoOp::RepoSeed(r, prev) => restore_map(&mut state.repo_seeds, r, prev),
                UndoOp::Idem(k) => {
                    state.idem_table.remove(&k);
                }
                UndoOp::ActivePackRepoCreated(r) => {
                    state.active_packs.remove(&r);
                }
                UndoOp::ActivePack(r, k, prev) => {
                    if let Some(m) = state.active_packs.get_mut(&r) {
                        restore_map(m, k, prev);
                    } else if let Some(v) = prev {
                        state.active_packs.entry(r).or_default().insert(k, v);
                    }
                }
                UndoOp::SeenPackUlid(u, existed) => {
                    restore_set(&mut state.seen_pack_ulids, u, existed);
                }
                UndoOp::TruncateRetiredRefs(len) => state.retired_refs.truncate(len),
                UndoOp::RetiredAtOrdinal(k, prev) => {
                    restore_map(&mut state.retired_at_ordinal, k, prev);
                }
                UndoOp::TruncateRedactedLog(len) => state.redacted_log.truncate(len),
                UndoOp::LiveRedacted(r, dig, existed) => {
                    if existed {
                        state
                            .live_redacted_by_repo
                            .entry(r)
                            .or_default()
                            .insert(dig);
                    } else if let Some(s) = state.live_redacted_by_repo.get_mut(&r) {
                        s.remove(&dig);
                        if s.is_empty() {
                            state.live_redacted_by_repo.remove(&r);
                        }
                    }
                }
                UndoOp::RepoTaintEpoch(r, prev) => {
                    restore_map(&mut state.repo_taint_epoch, r, prev);
                }
                UndoOp::ScopeTaintGen(k, prev) => restore_map(&mut state.scope_taint_gen, k, prev),
                UndoOp::BranchTip(k, prev) => restore_map(&mut state.branch_tips, k, prev),
                UndoOp::BranchPolicy(k, prev) => restore_map(&mut state.branch_policies, k, prev),
                UndoOp::PrimaryBranch(r, prev) => {
                    restore_map(&mut state.repo_primary_branch, r, prev);
                }
                UndoOp::DispatchedJob(k, prev) => restore_map(&mut state.dispatched_jobs, k, prev),
                UndoOp::ExternalOpAttemptsPop(r, ext) => {
                    if let Some(v) = state
                        .external_op_attempts
                        .get_mut(&(r.clone(), ext.clone()))
                    {
                        v.pop();
                        if v.is_empty() {
                            state.external_op_attempts.remove(&(r, ext));
                        }
                    }
                }
                UndoOp::SettledAttempt(k, existed) => {
                    restore_set(&mut state.settled_attempts, k, existed);
                }
                UndoOp::Settlement(k, prev) => restore_map(&mut state.settlements, k, prev),
                UndoOp::Receipt(k, prev) => restore_map(&mut state.receipts, k, prev),
                UndoOp::EvidenceSigner(k, prev) => {
                    restore_map(&mut state.evidence_signers, k, prev);
                }
                UndoOp::ScopeQual(k, prev) => restore_map(&mut state.scope_quals, k, prev),
                UndoOp::ScopeQualFootprint(k, prev) => {
                    restore_map(&mut state.scope_qual_footprints, k, prev);
                }
                UndoOp::ChangeAuthors(k, prev) => restore_map(&mut state.change_authors, k, prev),
                UndoOp::LoggedApprovalEnvelope(k, prev) => {
                    restore_map(&mut state.logged_approval_envelopes, k, prev);
                }
                UndoOp::Release(k, prev) => restore_map(&mut state.releases, k, prev),
                UndoOp::Sequence(k, prev) => restore_map(&mut state.sequences, k, prev),
                UndoOp::IrreversibleState(k, prev) => {
                    restore_map(&mut state.irreversible_states, k, prev);
                }
                UndoOp::LinkedExternalOp(r, ext, existed) => {
                    if existed {
                        state
                            .linked_external_ops_by_repo
                            .entry(r)
                            .or_default()
                            .insert(ext);
                    } else if let Some(s) = state.linked_external_ops_by_repo.get_mut(&r) {
                        s.remove(&ext);
                        if s.is_empty() {
                            state.linked_external_ops_by_repo.remove(&r);
                        }
                    }
                }
                UndoOp::LandingGroupOrd(lg, prev) => {
                    restore_map(&mut state.seen_landing_group_ord, lg, prev);
                }
                UndoOp::SeenReleaseId(id, existed) => {
                    restore_set(&mut state.seen_release_ids, id, existed);
                }
                UndoOp::AllLandedInRepo(r, rev, existed) => {
                    if existed {
                        state.all_landed_in_repo.entry(r).or_default().insert(rev);
                    } else if let Some(s) = state.all_landed_in_repo.get_mut(&r) {
                        s.remove(&rev);
                        if s.is_empty() {
                            state.all_landed_in_repo.remove(&r);
                        }
                    }
                }
                UndoOp::QueueCallerReads(k, prev) => {
                    restore_map(&mut state.queue_caller_reads, k, prev);
                }
                UndoOp::TrainChange(k, prev) => restore_map(&mut state.train.changes, k, prev),
                UndoOp::TrainQueueEntry(k, prev) => {
                    restore_map(&mut state.train.queue_entries, k, prev);
                }
                UndoOp::TrainAutoEnqBlocked(k, existed) => {
                    restore_set(&mut state.train.auto_enq_blocked, k, existed);
                }
                UndoOp::TrainConstrainedBlocked(k, existed) => {
                    restore_set(&mut state.train.constrained_auto_enq_blocked, k, existed);
                }
                UndoOp::TrainNextQadmId(r, prev) => {
                    restore_map(&mut state.train.next_qadm_id, r, prev);
                }
                UndoOp::TrainLandedOnBranch(br, rev, existed) => {
                    if existed {
                        state
                            .train
                            .landed_on_branch
                            .entry(br)
                            .or_default()
                            .insert(rev);
                    } else if let Some(s) = state.train.landed_on_branch.get_mut(&br) {
                        s.remove(&rev);
                        if s.is_empty() {
                            state.train.landed_on_branch.remove(&br);
                        }
                    }
                }
                UndoOp::TrainDepLandedOnBranch(br, chg, rev, existed) => {
                    if existed {
                        state
                            .train
                            .dep_landed_on_branch
                            .entry(br)
                            .or_default()
                            .entry(chg)
                            .or_default()
                            .insert(rev);
                    } else if let Some(cmap) = state.train.dep_landed_on_branch.get_mut(&br) {
                        if let Some(s) = cmap.get_mut(&chg) {
                            s.remove(&rev);
                            if s.is_empty() {
                                cmap.remove(&chg);
                            }
                        }
                        if cmap.is_empty() {
                            state.train.dep_landed_on_branch.remove(&br);
                        }
                    }
                }
                UndoOp::TrainLandedCoLandGroup(gid, existed) => {
                    restore_set(&mut state.train.landed_co_land_groups, gid, existed);
                }
            }
        }
    }
}

fn restore_map<K: Ord, V>(map: &mut std::collections::BTreeMap<K, V>, key: K, prev: Option<V>) {
    match prev {
        Some(v) => {
            map.insert(key, v);
        }
        None => {
            map.remove(&key);
        }
    }
}

fn restore_set<K: Ord>(set: &mut std::collections::BTreeSet<K>, key: K, existed: bool) {
    if existed {
        set.insert(key);
    } else {
        set.remove(&key);
    }
}
