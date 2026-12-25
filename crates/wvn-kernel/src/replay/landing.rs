//! MergeTrain queue transition (`tag = 16`) and per-repo `CommitLanding` (`tag = 17`) handlers,
//! including full Pass 2 policy evaluation, evidence-backed eviction, approval carry-forward
//! (`CleanAutoRestack3Way`, `ProseGuard`, Tier 1/2 `VerifiedRegenerator` + `LockfileGraph`,
//! `TierThree`), `PolicyOverrideRecord`, cross-repo consumers, and 3-shape `RetractRecord`.

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::MemberKind;
use wvn_core::bounds::PositiveSqlInt;
use wvn_core::cbor::{CborValue, decode as cbor_decode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{
    FixedUlid, QueueAdmissionId, validate_scoped_id, validate_segment_id, validate_slash_id,
};
use wvn_core::merge::{clean_auto_restack_3way, extract_markdown_code_fences, is_prose_guard_path};

use crate::auth::{
    OperationKind, VerifiedCallerAuth, operation_permission, verify_caller_auth,
    verify_signed_admin_cmd,
};
use crate::content::{
    FlatEntry, MemberStore, compute_scope_digest_for_tree, compute_upstream_bind_commit,
    is_tier3_irreversible_path, resolve_member_checked, seg_glob_match, validate_check_spec_obj,
    verify_blob_closure, verify_tier2_lockfile_union, verify_tree_closure,
};
use crate::evidence::{CheckEvalCtx, check_satisfied_11};
use crate::policy::{
    bootstrap_branch_policy_entry, bootstrap_policy_digest, bootstrap_policy_obj, cbor_text_map,
    effective_policy_from_tree, is_monotone_single_policy_tightening,
    validate_policy_config_bounds,
};
use crate::train::{
    CoLandGroupSpec, CommitLandingItem, EnqueueParams, EnqueuedBy, RepoCommitLanding,
};

use super::JournalReplayState;
use super::footprint_eval::caller_auth_reads;
use super::publication::verify_clean_3way_path;
use super::undo::{UndoLog, UndoOp};

/// Staged `RetractRecord` branch-set retraction applied atomically right after
/// `MergeTrainState::commit_landing_group` succeeds.
#[derive(Debug, Clone)]
pub(super) struct StagedRetract {
    pub(super) repo_id: String,
    pub(super) branch: String,
    pub(super) revert_rev_id: Digest,
    pub(super) retracted_suffix: Vec<Digest>,
    pub(super) shape1_ok: bool,
    pub(super) shape3_ok: bool,
}

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_queue_transition(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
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
        if self.identity.revoked_principals.contains(sponsor) && sponsor != h_node {
            return Err(CoreError::InvalidSignature(
                "QueueTransition sponsor revoked".into(),
            ));
        }
        let idem_k = body[3].as_text()?;
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 16, body, actor, idem_k, &body[4])?;

        let (qbranch, qchg) = match op_kind {
            0 => {
                if op_args.len() != 6 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::Enqueue expects 6 args".into(),
                    ));
                }
                (op_args[1].as_text()?, op_args[2].as_text()?)
            }
            1 => {
                if op_args.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::Withdraw expects 2 args".into(),
                    ));
                }
                (op_args[0].as_text()?, op_args[1].as_text()?)
            }
            2 => {
                if op_args.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "QueueOp::EvictToNeedsRepair expects 4 args".into(),
                    ));
                }
                (op_args[0].as_text()?, op_args[1].as_text()?)
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown QueueOp variant {op_kind}"
                )));
            }
        };
        validate_slash_id(qbranch)?;
        validate_segment_id(qchg)?;

        let (req_verb, req_roles) = operation_permission(OperationKind::QueueTransition);

        if filter_repo.is_some_and(|f| f != repo) {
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
                matches!(op_kind, 0 | 2),
                h_node,
                verifier,
            )?;
            self.record_presented_tokens(undo, &auth);
            return Ok(());
        }

        // Resolve effective branch policy when `MemberStore` is provided.
        let vis_q = pre_pack_keys.get(repo).cloned().unwrap_or_default();
        let bp_dig = bootstrap_policy_digest(repo_alg);
        let (pol_q_opt, br_pol_q_opt, auto_enqueue_enabled) = if let Some(store) = members {
            let (pol_q, br_pol_q) =
                self.resolve_branch_policy(store, repo, repo_alg, qbranch, ord, &vis_q)?;
            let auto_enq = br_pol_q.as_array()?[0].as_bool()?;
            (Some(pol_q), Some(br_pol_q), auto_enq)
        } else {
            (None, None, true)
        };

        let allow_auto = match op_kind {
            2 => true,
            0 => auto_enqueue_enabled && op_args[4].is_null() && op_args[5].is_null(),
            _ => false,
        };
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
        self.record_presented_tokens(undo, &auth);

        match op_kind {
            0 => {
                let qadm_id = QueueAdmissionId::new(PositiveSqlInt::new(op_args[0].as_u64()?)?);
                let branch = qbranch.to_owned();
                let change_id = qchg.to_owned();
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
                    let gc = Digest::from_cbor(&g[3])?;
                    if gc.alg() != repo_alg {
                        return Err(CoreError::InvalidFrame(
                            "CoLandGroupSpec.group_commit HashAlg mismatch".into(),
                        ));
                    }
                    Some(CoLandGroupSpec {
                        group_id: FixedUlid::parse(g[0].as_text()?)?,
                        member_nonce: nonce,
                        expected_repos,
                        group_commit: gc,
                    })
                };

                // Real `auto_base_chain_landed` and candidate policy TOML/branch verification.
                let mut auto_base_chain_landed = true;
                if let Some(store) = members {
                    let r_rec = self
                        .revisions
                        .get(&(repo.to_owned(), expected_rev.clone()))
                        .ok_or_else(|| {
                            CoreError::InvalidFrame("Enqueue expected_rev unknown".into())
                        })?;
                    if r_rec.has_conflicts {
                        return Err(CoreError::InvalidFrame(
                            "Enqueue expected_rev contains unresolved conflicts".into(),
                        ));
                    }
                    if is_writer_auto {
                        auto_base_chain_landed =
                            self.check_auto_base_chain_landed(repo, &expected_rev);
                    }
                    let live_red = self.live_redacted_by_repo.get(repo);
                    if let Some((cand_pol_d, cand_pol_obj)) = effective_policy_from_tree(
                        store,
                        live_red,
                        repo,
                        repo_alg,
                        &r_rec.flat_files,
                        &r_rec.file_bytes,
                        ord,
                        &vis_q,
                        true,
                        false,
                    )? {
                        if cand_pol_d != bp_dig {
                            let cand_bmap = cbor_text_map(&cand_pol_obj.as_array()?[7])?;
                            if !cand_bmap.contains_key(&branch) {
                                return Err(CoreError::protocol(
                                    "ERR_UNCONFIGURED_BRANCH",
                                    format!(
                                        "branch {branch:?} missing from candidate PolicyConfig.branches"
                                    ),
                                ));
                            }
                        }
                    }
                }

                undo.snapshot_train_queue_slot(self, repo, &branch, &change_id);
                self.train.enqueue(EnqueueParams {
                    repo_id: repo.to_owned(),
                    branch: branch.clone(),
                    change_id: change_id.clone(),
                    qadm_id,
                    expected_rev,
                    depends_on_change,
                    co_land_group,
                    is_writer_autonomous: is_writer_auto,
                    auto_enqueue_enabled,
                    auto_base_chain_landed,
                    enqueued_by,
                })?;
                if !saved_caller_reads.is_empty() {
                    self.queue_caller_reads
                        .insert((repo.to_owned(), branch, change_id), saved_caller_reads);
                }
            }
            1 => {
                undo.snapshot_train_queue_slot(self, repo, qbranch, qchg);
                self.train.withdraw(repo, qbranch, qchg, is_writer_auto)?;
                self.queue_caller_reads.remove(&(
                    repo.to_owned(),
                    qbranch.to_owned(),
                    qchg.to_owned(),
                ));
            }
            2 => {
                let qadm_id = QueueAdmissionId::new(PositiveSqlInt::new(op_args[2].as_u64()?)?);
                if let (Some(store), Some(pol_q), Some(br_pol_q)) =
                    (members, pol_q_opt.as_ref(), br_pol_q_opt.as_ref())
                {
                    self.verify_evict_evidence(
                        store,
                        repo,
                        repo_alg,
                        qbranch,
                        qchg,
                        qadm_id,
                        &op_args[3],
                        pol_q,
                        br_pol_q,
                        ord,
                        h_clock,
                        &vis_q,
                    )?;
                }
                undo.snapshot_train_queue_slot(self, repo, qbranch, qchg);
                self.train
                    .evict_to_needs_repair(repo, qbranch, qchg, qadm_id)?;
                self.queue_caller_reads.remove(&(
                    repo.to_owned(),
                    qbranch.to_owned(),
                    qchg.to_owned(),
                ));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    /// Walk `WriterAutonomous` `AutoRestack`/`Regenerate` single-parent chain and confirm every
    /// `base_revision` along the chain is already landed in `repo`.
    fn check_auto_base_chain_landed(&self, repo: &str, start_rev: &Digest) -> bool {
        let landed = self.all_landed_in_repo.get(repo);
        let mut cur = self.revisions.get(&(repo.to_owned(), start_rev.clone()));
        let mut seen = BTreeSet::new();
        while let Some(r) = cur {
            if let Some(ref br) = r.base_revision {
                if !landed.is_some_and(|s| s.contains(br)) {
                    return false;
                }
            }
            if matches!(r.origin, 3 | 5)
                && self.identity.node_keys.contains_key(&r.actor_id)
                && r.parent_revisions.len() == 1
            {
                let p = &r.parent_revisions[0];
                if !seen.insert(p.clone()) {
                    break;
                }
                cur = self.revisions.get(&(repo.to_owned(), p.clone()));
            } else {
                break;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_evict_evidence(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        qbranch: &str,
        qchg: &str,
        qadm_id: QueueAdmissionId,
        reason_val: &CborValue,
        pol_q: &CborValue,
        br_pol_q: &CborValue,
        ord: u64,
        h_clock: u64,
        vis_q: &BTreeSet<String>,
    ) -> Result<()> {
        let qrec = self
            .train
            .queue_entries
            .get(&(repo.to_owned(), qbranch.to_owned(), qchg.to_owned()))
            .ok_or_else(|| {
                CoreError::InvalidFrame("EvictToNeedsRepair on non-queued Change".into())
            })?;
        if qrec.qadm_id != qadm_id {
            return Err(CoreError::InvalidFrame(
                "EvictToNeedsRepair mismatched qadm_id".into(),
            ));
        }
        let reason = reason_val.as_array()?;
        if reason.len() != 2 {
            return Err(CoreError::InvalidFrame("malformed EvictReason".into()));
        }
        let rtag = reason[0].as_u64()?;
        let rbody = reason[1].as_array()?;
        match rtag {
            0 => {
                if rbody.len() != 1 {
                    return Err(CoreError::InvalidFrame(
                        "EvictReason::MergeConflict expects 1 field".into(),
                    ));
                }
                let cbase = Digest::from_cbor(&rbody[0])?;
                if self.branch_tips.get(&(repo.to_owned(), qbranch.to_owned())) != Some(&cbase) {
                    return Err(CoreError::InvalidFrame(
                        "EvictToNeedsRepair conflict_base_rev != current BranchTip".into(),
                    ));
                }
                let cb_rev = self
                    .revisions
                    .get(&(repo.to_owned(), cbase))
                    .ok_or_else(|| CoreError::InvalidFrame("unknown conflict_base_rev".into()))?;
                let qe_rev = self
                    .revisions
                    .get(&(repo.to_owned(), qrec.expected_rev.clone()))
                    .ok_or_else(|| CoreError::InvalidFrame("unknown queued expected_rev".into()))?;
                let eb_rec = qe_rev
                    .base_revision
                    .as_ref()
                    .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
                let empty_f: BTreeMap<String, FlatEntry> = BTreeMap::new();
                let empty_b: BTreeMap<String, Option<Vec<u8>>> = BTreeMap::new();
                let eb_flat = eb_rec.map_or(&empty_f, |r| &r.flat_files);
                let eb_bytes = eb_rec.map_or(&empty_b, |r| &r.file_bytes);

                let mut all_p: BTreeSet<&str> = eb_flat.keys().map(String::as_str).collect();
                all_p.extend(qe_rev.flat_files.keys().map(String::as_str));
                all_p.extend(cb_rev.flat_files.keys().map(String::as_str));
                let mut has_real_conflict = false;
                for p in all_p {
                    let vb = eb_flat.get(p);
                    let va = qe_rev.flat_files.get(p);
                    let vt = cb_rev.flat_files.get(p);
                    if vt != vb && va != vb && va != vt {
                        let clean_mergeable = match (vb, va, vt) {
                            (
                                Some(FlatEntry::File(fb)),
                                Some(FlatEntry::File(fa)),
                                Some(FlatEntry::File(ft)),
                            ) if !fb.is_chunked
                                && !fa.is_chunked
                                && !ft.is_chunked
                                && fb.executable == fa.executable
                                && fa.executable == ft.executable =>
                            {
                                match (
                                    eb_bytes.get(p).and_then(|o| o.as_deref()),
                                    qe_rev.file_bytes.get(p).and_then(|o| o.as_deref()),
                                    cb_rev.file_bytes.get(p).and_then(|o| o.as_deref()),
                                ) {
                                    (Some(bb), Some(ba), Some(bt)) => {
                                        clean_auto_restack_3way(bb, ba, bt).is_some()
                                    }
                                    _ => false,
                                }
                            }
                            _ => false,
                        };
                        if !clean_mergeable {
                            has_real_conflict = true;
                            break;
                        }
                    }
                }
                if !has_real_conflict {
                    return Err(CoreError::InvalidFrame(
                        "EvictToNeedsRepair claims MergeConflict on cleanly mergeable trees".into(),
                    ));
                }
            }
            1 => {
                if rbody.len() != 5 {
                    return Err(CoreError::InvalidFrame(
                        "EvictReason::CheckFailed expects 5 fields".into(),
                    ));
                }
                let r_chk = rbody[0].as_text()?;
                validate_scoped_id(r_chk)?;
                let r_cspec = Digest::from_cbor(&rbody[1])?;
                let r_csdig = Digest::from_cbor(&rbody[2])?;
                let r_bsdig = if rbody[3].is_null() {
                    None
                } else {
                    Some(Digest::from_cbor(&rbody[3])?)
                };
                let raw_sids = rbody[4].as_array()?;
                if !(1..=9).contains(&raw_sids.len()) {
                    return Err(CoreError::InvalidFrame(
                        "EvictToNeedsRepair settlement_ids count out of 1..=9".into(),
                    ));
                }
                let mut sids = Vec::with_capacity(raw_sids.len());
                let mut seen_sids = BTreeSet::new();
                for x in raw_sids {
                    let d = Digest::from_cbor(x)?;
                    if !seen_sids.insert(d.clone()) {
                        return Err(CoreError::InvalidFrame(
                            "EvictToNeedsRepair duplicate settlement_id".into(),
                        ));
                    }
                    sids.push(d);
                }

                let pol_chks = cbor_text_map(&pol_q.as_array()?[5])?;
                let br_arr = br_pol_q.as_array()?;
                let mut br_chk_set: BTreeSet<&str> = BTreeSet::new();
                for c in br_arr[8]
                    .as_array()?
                    .iter()
                    .chain(br_arr[9].as_array()?.iter())
                {
                    br_chk_set.insert(c.as_text()?);
                }
                let pchk_ev = pol_chks.get(r_chk).ok_or_else(|| {
                    CoreError::InvalidFrame(
                        "EvictToNeedsRepair check_id not in PolicyConfig".into(),
                    )
                })?;
                if !br_chk_set.contains(r_chk)
                    || Digest::from_cbor(&pchk_ev.as_array()?[0])? != r_cspec
                {
                    return Err(CoreError::InvalidFrame(
                        "EvictToNeedsRepair check_id/cspec is not configured on branch policy"
                            .into(),
                    ));
                }
                let pchk_arr = pchk_ev.as_array()?;
                let want_plat = pchk_arr[1].as_text()?;
                let want_assur = u8::try_from(pchk_arr[2].as_u64()?).unwrap_or(u8::MAX);
                let br_min_assur = u8::try_from(br_arr[4].as_u64()?).unwrap_or(0);

                let mut need_fails = 1usize;
                let mut cand_tree_ev: Option<Digest> = None;
                let mut base_tree_ev: Option<Digest> = None;

                for sid_ev in &sids {
                    let fs = self
                        .settlements
                        .get(&(repo.to_owned(), sid_ev.clone()))
                        .ok_or_else(|| {
                            CoreError::InvalidFrame(
                                "EvictToNeedsRepair cites unknown settlement".into(),
                            )
                        })?;
                    let spay = fs
                        .payload_cbor
                        .as_ref()
                        .and_then(|v| v.as_array().ok())
                        .ok_or_else(|| {
                            CoreError::InvalidFrame(
                                "EvictToNeedsRepair settlement payload missing".into(),
                            )
                        })?;
                    let cspec_fs = fs
                        .check_spec_cbor
                        .as_ref()
                        .and_then(|v| v.as_array().ok())
                        .ok_or_else(|| {
                            CoreError::InvalidFrame(
                                "EvictToNeedsRepair settlement cspec missing".into(),
                            )
                        })?;
                    if fs.terminal_kind != 1 || spay[3].as_array()?[0].as_u64()? != 1 {
                        return Err(CoreError::InvalidFrame(
                            "EvictToNeedsRepair cites non-Failed settlement".into(),
                        ));
                    }
                    if self.identity.revoked_runners.contains(&fs.runner_id)
                        || self.identity.revoked_keys.contains(&fs.runner_key_id)
                        || !self
                            .identity
                            .runner_repos
                            .get(&fs.runner_id)
                            .is_some_and(|rs| rs.contains(repo))
                        || self.identity.runner_info.get(&fs.runner_id)
                            != Some(&(want_plat.to_owned(), want_assur))
                    {
                        return Err(CoreError::InvalidSignature(
                            "EvictToNeedsRepair settlement from unauthorized or wrong-platform/assurance runner"
                                .into(),
                        ));
                    }
                    let fp = spay[3].as_array()?[1].as_array()?;
                    if fp[9].as_u64()? != 0 || fp[5].is_null() {
                        return Err(CoreError::InvalidFrame(
                            "EvictToNeedsRepair requires DeterministicCheckFailure with QueueTarget"
                                .into(),
                        ));
                    }
                    let qt = fp[5].as_array()?;
                    let qt_bsdig = if qt[9].is_null() {
                        None
                    } else {
                        Some(Digest::from_cbor(&qt[9])?)
                    };
                    if qt[0].as_text()? != repo
                        || qt[1].as_text()? != qbranch
                        || qt[2].as_text()? != qchg
                        || qt[3].as_u64()? != qadm_id.raw().get()
                        || Digest::from_cbor(&qt[4])? != qrec.expected_rev
                        || qt[6].as_text()? != r_chk
                        || Digest::from_cbor(&qt[7])? != r_cspec
                        || Digest::from_cbor(&qt[8])? != r_csdig
                        || qt_bsdig != r_bsdig
                    {
                        return Err(CoreError::InvalidFrame(
                            "EvictToNeedsRepair settlement QueueTarget mismatch".into(),
                        ));
                    }
                    need_fails = 1 + cspec_fs[10].as_u64()? as usize;
                    let qt_cand = Digest::from_cbor(&qt[5])?;
                    if let Some(ref prev_c) = cand_tree_ev {
                        if prev_c != &qt_cand {
                            return Err(CoreError::InvalidFrame(
                                "EvictToNeedsRepair settlements disagree on candidate_tree".into(),
                            ));
                        }
                    }
                    cand_tree_ev = Some(qt_cand);
                    base_tree_ev = if fp[2].is_null() {
                        None
                    } else {
                        Some(Digest::from_cbor(&fp[2])?)
                    };
                }
                if sids.len() < need_fails {
                    return Err(CoreError::InvalidFrame(
                        "EvictToNeedsRepair has fewer than 1 + flake_retries deterministic failures"
                            .into(),
                    ));
                }

                if let Some(ref cand_tree) = cand_tree_ev {
                    let live_red = self.live_redacted_by_repo.get(repo);
                    let cand_cl = verify_tree_closure(
                        store, live_red, repo, repo_alg, cand_tree, ord, vis_q, true, false,
                    )?;
                    let qe_rev = &self.revisions[&(repo.to_owned(), qrec.expected_rev.clone())];
                    let cur_tip = self.branch_tips.get(&(repo.to_owned(), qbranch.to_owned()));
                    match cur_tip {
                        None => {
                            if cand_tree != &qe_rev.tree_id {
                                return Err(CoreError::InvalidFrame(
                                    "EvictToNeedsRepair candidate_tree disagrees with expected_rev.tree"
                                        .into(),
                                ));
                            }
                        }
                        Some(tip_rev) if qe_rev.base_revision.as_ref() == Some(tip_rev) => {
                            if cand_tree != &qe_rev.tree_id {
                                return Err(CoreError::InvalidFrame(
                                    "EvictToNeedsRepair candidate_tree disagrees with expected_rev.tree"
                                        .into(),
                                ));
                            }
                        }
                        Some(tip_rev) => {
                            let tip_rec = &self.revisions[&(repo.to_owned(), tip_rev.clone())];
                            let ab_rec = qe_rev
                                .base_revision
                                .as_ref()
                                .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
                            let empty_f: BTreeMap<String, FlatEntry> = BTreeMap::new();
                            let empty_b: BTreeMap<String, Option<Vec<u8>>> = BTreeMap::new();
                            let ab_flat = ab_rec.map_or(&empty_f, |r| &r.flat_files);
                            let ab_bytes = ab_rec.map_or(&empty_b, |r| &r.file_bytes);

                            let mut all_p: BTreeSet<&str> =
                                ab_flat.keys().map(String::as_str).collect();
                            all_p.extend(qe_rev.flat_files.keys().map(String::as_str));
                            all_p.extend(tip_rec.flat_files.keys().map(String::as_str));
                            all_p.extend(cand_cl.flat_files.keys().map(String::as_str));
                            for p in all_p {
                                let vb = ab_flat.get(p);
                                let va = qe_rev.flat_files.get(p);
                                let vt = tip_rec.flat_files.get(p);
                                let vp = cand_cl.flat_files.get(p);
                                if vt == vb {
                                    if vp != va {
                                        return Err(CoreError::InvalidFrame(
                                            "EvictToNeedsRepair candidate_tree is not the merged queued change"
                                                .into(),
                                        ));
                                    }
                                } else if va == vb {
                                    if vp != vt {
                                        return Err(CoreError::InvalidFrame(
                                            "EvictToNeedsRepair candidate_tree is not the merged queued change"
                                                .into(),
                                        ));
                                    }
                                } else if va == vt {
                                    if vp != va {
                                        return Err(CoreError::InvalidFrame(
                                            "EvictToNeedsRepair candidate_tree is not the merged queued change"
                                                .into(),
                                        ));
                                    }
                                } else {
                                    verify_clean_3way_path(
                                        p,
                                        vb,
                                        va,
                                        vt,
                                        vp,
                                        ab_bytes.get(p).and_then(|o| o.as_deref()),
                                        qe_rev.file_bytes.get(p).and_then(|o| o.as_deref()),
                                        tip_rec.file_bytes.get(p).and_then(|o| o.as_deref()),
                                        cand_cl.file_bytes.get(p).and_then(|o| o.as_deref()),
                                        None,
                                        "EvictToNeedsRepair candidate_tree",
                                    )?;
                                }
                            }
                        }
                    }

                    let first_fs = &self.settlements[&(repo.to_owned(), sids[0].clone())];
                    let first_cspec = first_fs.check_spec_cbor.as_ref().expect("checked");
                    let want_csdig = compute_scope_digest_for_tree(
                        repo_alg,
                        cand_tree,
                        &cand_cl.flat_files,
                        cand_cl.total_dirs,
                        first_cspec,
                    )?;
                    if r_csdig != want_csdig {
                        return Err(CoreError::InvalidFrame(
                            "EvictToNeedsRepair cand_scope_digest disagrees with candidate_tree"
                                .into(),
                        ));
                    }

                    let (bf_ev, bd_ev) = if let Some(ref bt) = base_tree_ev {
                        let bcl = verify_tree_closure(
                            store, live_red, repo, repo_alg, bt, ord, vis_q, true, false,
                        )?;
                        (Some(bcl.flat_files), bcl.total_dirs)
                    } else {
                        (None, 1)
                    };

                    // Live `CheckSatisfied` receipt veto across ALL receipts in `repo`!
                    for ((rr_id, _), rec_e) in &self.receipts {
                        if rr_id != repo {
                            continue;
                        }
                        let ctx = CheckEvalCtx {
                            repo_id: repo,
                            repo_alg,
                            base_tree: base_tree_ev.as_ref(),
                            base_flat: bf_ev.as_ref(),
                            base_dirs: bd_ev,
                            cand_tree,
                            cand_flat: &cand_cl.flat_files,
                            cand_dirs: cand_cl.total_dirs,
                            check_id: r_chk,
                            pol_chk: pchk_ev,
                            rec_entry: rec_e,
                            now_ms: h_clock,
                            expected_upstream_binding: None,
                            min_assurance: br_min_assur,
                            ord,
                            vis_pks: vis_q,
                        };
                        if check_satisfied_11(self, store, &ctx)? {
                            return Err(CoreError::InvalidFrame(
                                "EvictToNeedsRepair vetoed by live CheckSatisfied receipt".into(),
                            ));
                        }
                    }
                }
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown EvictReason tag {rtag}"
                )));
            }
        }
        Ok(())
    }

    /// Resolve active `(PolicyConfig, BranchPolicyEntry)` for `(repo, branch)` from `branch_policies`.
    fn resolve_branch_policy(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        branch: &str,
        ord: u64,
        vis_pks: &BTreeSet<String>,
    ) -> Result<(CborValue, CborValue)> {
        let bp_dig = bootstrap_policy_digest(repo_alg);
        let cur_dig = self
            .branch_policies
            .get(&(repo.to_owned(), branch.to_owned()));
        if cur_dig.is_none() || cur_dig == Some(&bp_dig) {
            return Ok((bootstrap_policy_obj(), bootstrap_branch_policy_entry()));
        }
        let pdig = cur_dig.expect("checked");
        let live_red = self.live_redacted_by_repo.get(repo);
        let raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            pdig,
            MemberKind::PolicyConfig,
            ord,
            vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing branch PolicyConfig member".into()))?;
        let pol_obj = cbor_decode(&raw)?;
        let br_map = cbor_text_map(&pol_obj.as_array()?[7])?;
        let br_pol = br_map.get(branch).cloned().ok_or_else(|| {
            CoreError::protocol(
                "ERR_UNCONFIGURED_BRANCH",
                format!("branch {branch:?} missing from PolicyConfig.branches"),
            )
        })?;
        Ok((pol_obj, br_pol))
    }

    /// Walk `parent_revisions` within `chg_id` to verify `anc_rev` is a same-Change ancestor of `desc_rev`.
    fn is_same_change_ancestor(
        &self,
        repo: &str,
        chg_id: &str,
        anc_rev: &Digest,
        desc_rev: &Digest,
    ) -> bool {
        if anc_rev == desc_rev {
            return true;
        }
        let mut vis = BTreeSet::new();
        let mut stack = vec![desc_rev.clone()];
        while let Some(cur) = stack.pop() {
            if !vis.insert(cur.clone()) {
                continue;
            }
            let Some(r_inf) = self.revisions.get(&(repo.to_owned(), cur.clone())) else {
                continue;
            };
            if r_inf.change_id != chg_id {
                continue;
            }
            if &cur == anc_rev {
                return true;
            }
            for p_d in &r_inf.parent_revisions {
                if let Some(p_inf) = self.revisions.get(&(repo.to_owned(), p_d.clone())) {
                    if p_inf.change_id == chg_id && !vis.contains(p_d) {
                        stack.push(p_d.clone());
                    }
                }
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn validate_and_stage_commit_landing(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        withheld_count: usize,
        filter_repo: Option<&str>,
        pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
        frame_landed_by_lg: &BTreeMap<FixedUlid, BTreeMap<(String, String), CborValue>>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<(FixedUlid, RepoCommitLanding, Option<StagedRetract>)> {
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
        let b_pol_dig = if win[3].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&win[3])?)
        };
        let c_pol_dig = Digest::from_cbor(&win[4])?;
        let raw_items = win[5].as_array()?;
        let ev_rids_raw = win[6].as_array()?;
        let cons_rids_raw = win[7].as_array()?;
        let co_cons_raw = win[8].as_array()?;
        if !(1..=64).contains(&raw_items.len())
            || ev_rids_raw.len() > 256
            || cons_rids_raw.len() > 256
            || co_cons_raw.len() > 64
        {
            return Err(CoreError::InvalidFrame(
                "CommitLanding window/receipt/consumer bounds violation".into(),
            ));
        }

        let actor = body[2].as_text()?;
        let sponsor = body[3].as_text()?;
        if self.identity.revoked_principals.contains(sponsor) && sponsor != h_node {
            return Err(CoreError::InvalidSignature(
                "CommitLanding sponsor revoked".into(),
            ));
        }
        let idem_k = body[4].as_text()?;
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 17, body, actor, idem_k, &body[5])?;
        self.verify_pinned_packs(repo, &win[9], 512, filter_repo)?;

        let (req_verb, req_roles) = operation_permission(OperationKind::CommitLanding {
            is_revert: !win[11].is_null(),
        });

        if filter_repo.is_some_and(|f| f != repo) {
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
                win[11].is_null(),
                h_node,
                verifier,
            )?;
            let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
            self.record_presented_tokens(undo, &auth);
            let mut items = Vec::with_capacity(raw_items.len());
            for raw_it in raw_items {
                let it = raw_it.as_array()?;
                if it.len() != 9 {
                    return Err(CoreError::InvalidFrame(
                        "CommitLanding item expects 9 fields".into(),
                    ));
                }
                items.push(CommitLandingItem {
                    change_id: it[0].as_text()?.to_owned(),
                    revision_id: Digest::from_cbor(&it[2])?,
                    landed_at_ms: it[7].as_u64()?,
                });
            }
            let bp_key = (repo.to_owned(), branch.to_owned());
            let prev_bp = self.branch_policies.insert(bp_key.clone(), c_pol_dig);
            undo.push(UndoOp::BranchPolicy(bp_key, prev_bp));
            return Ok((
                lg_id,
                RepoCommitLanding {
                    repo_id: repo.to_owned(),
                    repo_alg,
                    branch: branch.to_owned(),
                    is_writer_autonomous: is_writer_auto,
                    auto_land_enabled: true,
                    items,
                },
                None,
            ));
        }

        // Full Pass 2 content-aware CommitLanding verification when `MemberStore` is provided.
        if let Some(store) = members {
            return self.validate_and_stage_commit_landing_full(
                undo,
                repo,
                repo_alg,
                &repo_seed,
                lg_id,
                win,
                branch,
                exp_tip,
                b_pol_dig,
                c_pol_dig,
                actor,
                sponsor,
                idem_k,
                &rhash,
                &body[6],
                ord,
                h_ep,
                h_clock,
                h_node,
                withheld_count,
                filter_repo,
                pre_pack_keys,
                frame_landed_by_lg,
                verifier,
                store,
            );
        }

        // Pass 1 structural-only path (no `MemberStore`).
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
            win[11].is_null(),
            h_node,
            verifier,
        )?;
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        self.record_presented_tokens(undo, &auth);

        for er in ev_rids_raw {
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
            let _ = self.verify_signed_approval(
                undo,
                &it[1],
                repo,
                chg,
                Some(branch),
                h_clock,
                true,
                filter_repo,
                false,
                verifier,
            )?;
            items.push(CommitLandingItem {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                landed_at_ms,
            });
        }

        let bp_key = (repo.to_owned(), branch.to_owned());
        let prev_bp = self.branch_policies.insert(bp_key.clone(), c_pol_dig);
        undo.push(UndoOp::BranchPolicy(bp_key, prev_bp));

        if !win[11].is_null() {
            let rr = win[11].as_array()?;
            if rr.len() != 4 {
                return Err(CoreError::InvalidFrame(
                    "RetractRecord expects 4 fields".into(),
                ));
            }
            let bump_ep = rr[3].as_bool()?;
            if bump_ep {
                let prev = self.repo_taint_epoch.get(repo).copied();
                let next_val = prev.unwrap_or(0) + 1;
                self.repo_taint_epoch.insert(repo.to_owned(), next_val);
                undo.push(UndoOp::RepoTaintEpoch(repo.to_owned(), prev));
            } else {
                for aff in rr[2].as_array()? {
                    let sd = Digest::from_cbor(aff)?;
                    let sk = (repo.to_owned(), sd.bytes().to_vec());
                    let prev = self.scope_taint_gen.get(&sk).copied();
                    let next_val = prev.unwrap_or(0) + 1;
                    self.scope_taint_gen.insert(sk.clone(), next_val);
                    undo.push(UndoOp::ScopeTaintGen(sk, prev));
                }
            }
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
            None,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_and_stage_commit_landing_full(
        &mut self,
        undo: &mut UndoLog,
        repo: &str,
        repo_alg: HashAlg,
        repo_seed: &[u8; 32],
        lg_id: FixedUlid,
        win: &[CborValue],
        branch: &str,
        exp_tip: Option<Digest>,
        b_pol_dig: Option<Digest>,
        c_pol_dig: Digest,
        actor: &str,
        sponsor: &str,
        idem_k: &str,
        rhash: &Digest,
        cauth_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        withheld_count: usize,
        filter_repo: Option<&str>,
        pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
        frame_landed_by_lg: &BTreeMap<FixedUlid, BTreeMap<(String, String), CborValue>>,
        verifier: &dyn PqcVerifier,
        store: &dyn MemberStore,
    ) -> Result<(FixedUlid, RepoCommitLanding, Option<StagedRetract>)> {
        let raw_items = win[5].as_array()?;
        let ev_rids_raw = win[6].as_array()?;
        let cons_rids_raw = win[7].as_array()?;
        let co_cons_raw = win[8].as_array()?;
        let pinned_land_raw = win[9].as_array()?;
        let pol_ovr_val = &win[10];
        let retract_val = &win[11];

        let bp_dig = bootstrap_policy_digest(repo_alg);
        let vis_pks = pre_pack_keys.get(repo).cloned().unwrap_or_default();
        let live_red = self.live_redacted_by_repo.get(repo);

        // 1. Primary-branch protection when cutting a brand-new branch (`PS-MUT-LAND-01`).
        let mut protecting_pols: Vec<(CborValue, CborValue)> = Vec::new();
        let repo_has_any_branch = self.repo_primary_branch.contains_key(repo);
        if exp_tip.is_none() && repo_has_any_branch {
            let prim_br = &self.repo_primary_branch[repo];
            if let Some(prim_pdig) = self
                .branch_policies
                .get(&(repo.to_owned(), prim_br.clone()))
            {
                if prim_pdig != &bp_dig {
                    let prim_raw = resolve_member_checked(
                        store,
                        live_red,
                        repo,
                        repo_alg,
                        prim_pdig,
                        MemberKind::PolicyConfig,
                        ord,
                        &vis_pks,
                        false,
                        false,
                    )?
                    .ok_or_else(|| {
                        CoreError::InvalidPack("missing primary branch PolicyConfig".into())
                    })?;
                    let prim_pobj = cbor_decode(&prim_raw)?;
                    let prim_bmap = cbor_text_map(&prim_pobj.as_array()?[7])?;
                    if let Some(p_br_entry) = prim_bmap.get(branch) {
                        protecting_pols.push((prim_pobj, p_br_entry.clone()));
                    }
                }
            }
        }

        // 2. Determine initial base revision/tree/policy (existing branch vs forked vs parentless root).
        let first_it = raw_items[0].as_array()?;
        if first_it.len() != 9 {
            return Err(CoreError::InvalidFrame(
                "LandedRevisionItem expects 9 fields".into(),
            ));
        }
        let first_base_rev = if first_it[3].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&first_it[3])?)
        };
        let mut need_root_ga_approval = false;
        let (r0_tree, r0_flat, r0_bytes, r0_dirs) = if let Some(ref et) = exp_tip {
            if first_base_rev.as_ref() != Some(et) {
                return Err(CoreError::InvalidFrame(
                    "LandedRevisionItem[0].base_revision must equal expected_tip".into(),
                ));
            }
            let r0 = self
                .revisions
                .get(&(repo.to_owned(), et.clone()))
                .ok_or_else(|| CoreError::InvalidFrame("unknown expected_tip revision".into()))?;
            let want_b_pol = self
                .branch_policies
                .get(&(repo.to_owned(), branch.to_owned()));
            if b_pol_dig.as_ref() != want_b_pol {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding b_policy_digest disagrees with current branch policy".into(),
                ));
            }
            (
                Some(r0.tree_id.clone()),
                r0.flat_files.clone(),
                r0.file_bytes.clone(),
                r0.total_dirs,
            )
        } else if let Some(ref fbr) = first_base_rev {
            if !self
                .all_landed_in_repo
                .get(repo)
                .is_some_and(|s| s.contains(fbr))
            {
                return Err(CoreError::InvalidFrame(
                    "new branch fork base_revision must be already landed in repo".into(),
                ));
            }
            let r0 = self
                .revisions
                .get(&(repo.to_owned(), fbr.clone()))
                .ok_or_else(|| CoreError::InvalidFrame("unknown fork base_revision".into()))?;
            let (fork_pol_dig, _) = effective_policy_from_tree(
                store,
                live_red,
                repo,
                repo_alg,
                &r0.flat_files,
                &r0.file_bytes,
                ord,
                &vis_pks,
                false,
                false,
            )?
            .ok_or_else(|| CoreError::InvalidPack("missing fork base policy".into()))?;
            let pol_ok = b_pol_dig.as_ref() == Some(&fork_pol_dig)
                || (b_pol_dig.is_none() && fork_pol_dig == bp_dig);
            if !pol_ok {
                return Err(CoreError::InvalidFrame(
                    "forked new branch b_policy_digest disagrees with fork base tree policy".into(),
                ));
            }
            (
                Some(r0.tree_id.clone()),
                r0.flat_files.clone(),
                r0.file_bytes.clone(),
                r0.total_dirs,
            )
        } else {
            if repo_has_any_branch {
                if !protecting_pols.is_empty() {
                    return Err(CoreError::InvalidFrame(
                        "parentless new branch forbidden when an active repo policy protects the branch"
                            .into(),
                    ));
                }
                need_root_ga_approval = true;
            }
            if b_pol_dig.is_some() {
                return Err(CoreError::InvalidFrame(
                    "root branch CommitLanding must have b_policy_digest == null".into(),
                ));
            }
            (None, BTreeMap::new(), BTreeMap::new(), 1u64)
        };

        // 3. Load base PolicyConfig (`b_pol`) and final candidate PolicyConfig (`c_pol`).
        let has_real_b_pol = b_pol_dig.as_ref().is_some_and(|d| d != &bp_dig);
        let (b_pol, eff_b_dig) = if !has_real_b_pol {
            (bootstrap_policy_obj(), bp_dig.clone())
        } else {
            let bd = b_pol_dig.as_ref().expect("checked");
            let bp_raw = resolve_member_checked(
                store,
                live_red,
                repo,
                repo_alg,
                bd,
                MemberKind::PolicyConfig,
                ord,
                &vis_pks,
                false,
                false,
            )?
            .ok_or_else(|| CoreError::InvalidPack("missing base PolicyConfig".into()))?;
            let pobj = cbor_decode(&bp_raw)?;
            validate_policy_config_bounds(&pobj)?;
            (pobj, bd.clone())
        };

        let last_it = raw_items[raw_items.len() - 1].as_array()?;
        if last_it.len() != 9 {
            return Err(CoreError::InvalidFrame(
                "LandedRevisionItem expects 9 fields".into(),
            ));
        }
        let rk_rev = Digest::from_cbor(&last_it[2])?;
        let rk_tree = Digest::from_cbor(&last_it[4])?;
        if !self
            .revisions
            .contains_key(&(repo.to_owned(), rk_rev.clone()))
        {
            return Err(CoreError::InvalidFrame(
                "CommitLanding final revision unknown".into(),
            ));
        }
        let rk_closure = verify_tree_closure(
            store, live_red, repo, repo_alg, &rk_tree, ord, &vis_pks, true, false,
        )?;
        let (tree_c_pol_dig, c_pol) = effective_policy_from_tree(
            store,
            live_red,
            repo,
            repo_alg,
            &rk_closure.flat_files,
            &rk_closure.file_bytes,
            ord,
            &vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing landed Tree PolicyConfig".into()))?;
        if c_pol_dig != tree_c_pol_dig {
            return Err(CoreError::InvalidFrame(
                "CommitLanding c_policy_digest disagrees with .wvn/policy.cbor in landed Tree"
                    .into(),
            ));
        }

        let b_pol_arr = b_pol.as_array()?;
        let c_pol_arr = c_pol.as_array()?;
        let b_checks_map = cbor_text_map(&b_pol_arr[5])?;
        let c_checks_map = cbor_text_map(&c_pol_arr[5])?;
        let c_regs_map = cbor_text_map(&c_pol_arr[6])?;
        let b_branches_map = cbor_text_map(&b_pol_arr[7])?;
        let c_branches_map = cbor_text_map(&c_pol_arr[7])?;

        if has_real_b_pol && exp_tip.is_some() && !b_branches_map.contains_key(branch) {
            return Err(CoreError::protocol(
                "ERR_UNCONFIGURED_BRANCH",
                format!("branch {branch:?} missing from base PolicyConfig.branches"),
            ));
        }
        if c_pol_dig != bp_dig && !c_branches_map.contains_key(branch) {
            return Err(CoreError::protocol(
                "ERR_UNCONFIGURED_BRANCH",
                format!("branch {branch:?} missing from candidate PolicyConfig.branches"),
            ));
        }
        let default_br_pol = bootstrap_branch_policy_entry();
        let b_br_pol = b_branches_map.get(branch).unwrap_or(&default_br_pol);
        let c_br_pol = c_branches_map.get(branch).unwrap_or(&default_br_pol);
        let enforce_b_approver =
            exp_tip.is_some() || (has_real_b_pol && b_branches_map.contains_key(branch));

        let semantic_policy_changed = c_pol != b_pol;
        if semantic_policy_changed && raw_items.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "policy-modifying CommitLanding must land solo (k == 1)".into(),
            ));
        }
        let needs_policy_owner =
            semantic_policy_changed && !is_monotone_single_policy_tightening(&b_pol, &c_pol);

        let b_auto_land = b_br_pol.as_array()?[1].as_bool()?;
        let c_auto_land = c_br_pol.as_array()?[1].as_bool()?;
        let mut protecting_auto_land = true;
        for (_, p_br) in &protecting_pols {
            if !p_br.as_array()?[1].as_bool()? {
                protecting_auto_land = false;
            }
        }
        let auto_land_enabled = retract_val.is_null()
            && c_auto_land
            && (!enforce_b_approver || b_auto_land)
            && protecting_auto_land;

        let (req_verb, req_roles) = operation_permission(OperationKind::CommitLanding {
            is_revert: !retract_val.is_null(),
        });
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            repo_seed,
            repo_alg,
            17,
            actor,
            sponsor,
            idem_k,
            rhash,
            cauth_val,
            h_clock,
            req_verb,
            req_roles,
            auto_land_enabled,
            h_node,
            verifier,
        )?;
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        self.record_presented_tokens(undo, &auth);

        // 4. Enforce persistent branch protection when cutting a new branch protected by primary branch.
        for (p_obj_pr, p_br_pr) in &protecting_pols {
            let p_obj_arr = p_obj_pr.as_array()?;
            let p_br_arr = p_br_pr.as_array()?;
            if c_pol_dig == bp_dig || c_branches_map.get(branch) != Some(p_br_pr) {
                return Err(CoreError::protocol(
                    "ERR_BRANCH_PROTECTION_DOWNGRADE",
                    format!(
                        "new branch {branch:?} must carry primary branch's PolicyConfig.branches rules"
                    ),
                ));
            }
            let p_chks_pr = cbor_text_map(&p_obj_arr[5])?;
            let p_regs_pr = cbor_text_map(&p_obj_arr[6])?;
            for cid_val in p_br_arr[8]
                .as_array()?
                .iter()
                .chain(p_br_arr[9].as_array()?.iter())
            {
                let cid = cid_val.as_text()?;
                if c_checks_map.get(cid) != p_chks_pr.get(cid) {
                    return Err(CoreError::protocol(
                        "ERR_BRANCH_PROTECTION_DOWNGRADE",
                        format!("new branch {branch:?} altered protected check {cid:?}"),
                    ));
                }
            }
            for cf_val in p_br_arr[10].as_array()? {
                let cf = cf_val.as_text()?;
                if cf != "ast:markdown_docs_only" {
                    if c_regs_map.get(cf) != p_regs_pr.get(cf) {
                        return Err(CoreError::protocol(
                            "ERR_BRANCH_PROTECTION_DOWNGRADE",
                            format!("new branch {branch:?} altered protected regenerator {cf:?}"),
                        ));
                    }
                    let rg_cid = p_regs_pr[cf].as_array()?[1].as_text()?;
                    if c_checks_map.get(rg_cid) != p_chks_pr.get(rg_cid) {
                        return Err(CoreError::protocol(
                            "ERR_BRANCH_PROTECTION_DOWNGRADE",
                            format!("new branch {branch:?} altered regenerator check {rg_cid:?}"),
                        ));
                    }
                }
            }
            let c_owners = cbor_role_set(&c_pol_arr[1])?;
            let p_owners = cbor_role_set(&p_obj_arr[1])?;
            if !c_owners.is_subset(&p_owners) || c_pol_arr[2].as_u64()? < p_obj_arr[2].as_u64()? {
                return Err(CoreError::protocol(
                    "ERR_BRANCH_PROTECTION_DOWNGRADE",
                    format!(
                        "new branch {branch:?} weakened policy_owners or min_break_glass_owners"
                    ),
                ));
            }
        }

        // 5. Pre-validate RetractRecord (3 exact revert shapes + affected_scope_digests).
        let mut staged_retract: Option<StagedRetract> = None;
        let mut retract_taint_info: Option<(bool, Vec<Digest>)> = None;
        if !retract_val.is_null() {
            let (st_ret, bump_ep, aff_digs) = self.verify_retract_record(
                store,
                repo,
                repo_alg,
                branch,
                exp_tip.as_ref(),
                &rk_rev,
                &rk_closure.flat_files,
                &rk_closure.file_bytes,
                raw_items.len(),
                retract_val,
                &c_checks_map,
                pinned_land_raw,
                ord,
                &vis_pks,
            )?;
            staged_retract = Some(st_ret);
            retract_taint_info = Some((bump_ep, aff_digs));
        }

        // 6. Validate optional PolicyOverrideRecord quorum (Human owner precedence).
        let mut waived_base: BTreeSet<String> = BTreeSet::new();
        let mut waived_cons: BTreeSet<(String, String, String)> = BTreeSet::new();
        if !pol_ovr_val.is_null() {
            let ovr = pol_ovr_val.as_array()?;
            if ovr.len() != 4 {
                return Err(CoreError::InvalidFrame(
                    "PolicyOverrideRecord expects 4 fields".into(),
                ));
            }
            let w_list = ovr[0].as_array()?;
            let wc_list = ovr[1].as_array()?;
            let votes = ovr[2].as_array()?;
            let ovr_reason = ovr[3].as_text()?;
            let total_w = w_list.len() + wc_list.len();
            if !(1..=128).contains(&total_w)
                || !(1..=64).contains(&votes.len())
                || !(1..=4096).contains(&ovr_reason.len())
            {
                return Err(CoreError::InvalidFrame(
                    "PolicyOverrideRecord bounds violation".into(),
                ));
            }
            for wb in w_list {
                let s = wb.as_text()?;
                validate_scoped_id(s)?;
                waived_base.insert(s.to_owned());
            }
            for wc in wc_list {
                let wca = wc.as_array()?;
                if wca.len() != 3 {
                    return Err(CoreError::InvalidFrame(
                        "waived_consumers item must have 3 fields".into(),
                    ));
                }
                let dr = wca[0].as_text()?;
                let db = wca[1].as_text()?;
                let dc = wca[2].as_text()?;
                validate_segment_id(dr)?;
                validate_slash_id(db)?;
                validate_scoped_id(dc)?;
                waived_cons.insert((dr.to_owned(), db.to_owned(), dc.to_owned()));
            }
            let mut pol_owner_roles = cbor_role_set(&b_pol_arr[1])?;
            let mut min_bg = b_pol_arr[2].as_u64()?.max(1) as usize;
            for (p_obj_pr, _) in &protecting_pols {
                let pa = p_obj_pr.as_array()?;
                let p_set = cbor_role_set(&pa[1])?;
                pol_owner_roles = pol_owner_roles.intersection(&p_set).copied().collect();
                min_bg = min_bg.max(pa[2].as_u64()? as usize);
            }
            let any_human_owner = self.identity.principal_kind.iter().any(|(pid, &kind)| {
                kind == 0
                    && !self.identity.revoked_principals.contains(pid)
                    && self
                        .identity
                        .effective_roles(Some(repo), pid)
                        .iter()
                        .any(|r| pol_owner_roles.contains(r))
            });
            let want_vc = CborValue::Array(vec![
                CborValue::Text(repo.to_owned()),
                CborValue::Text(branch.to_owned()),
                exp_tip.as_ref().map_or(CborValue::Null, Digest::to_cbor),
                eff_b_dig.to_cbor(),
                c_pol_dig.to_cbor(),
                rk_rev.to_cbor(),
                ovr[0].clone(),
                ovr[1].clone(),
                ovr[3].clone(),
            ]);
            let mut bg_sponsors = BTreeSet::new();
            for vcmd in votes {
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    vcmd,
                    17,
                    h_ep,
                    h_clock,
                    Some(repo),
                    None,
                    verifier,
                )?;
                if cmd.cmd_body != want_vc {
                    return Err(CoreError::InvalidSignature(
                        "PolicyOverride vote payload mismatch".into(),
                    ));
                }
                if !self
                    .identity
                    .effective_roles(Some(repo), &cmd.sponsor_id)
                    .iter()
                    .any(|r| pol_owner_roles.contains(r))
                {
                    return Err(CoreError::InvalidSignature(
                        "PolicyOverride voter is not in policy_owners".into(),
                    ));
                }
                if any_human_owner
                    && self.identity.principal_kind.get(&cmd.sponsor_id).copied() != Some(0)
                {
                    return Err(CoreError::InvalidSignature(
                        "PolicyOverride requires Human sponsor when any Human holds policy_owners"
                            .into(),
                    ));
                }
                bg_sponsors.insert(cmd.sponsor_id);
            }
            if bg_sponsors.len() < min_bg {
                return Err(CoreError::InvalidSignature(
                    "PolicyOverride quorum < min_break_glass_owners".into(),
                ));
            }
        }

        // 7. Collect evidence receipts (must exist prior to `ord`) and driver paths.
        let mut ev_digests: Vec<Digest> = Vec::with_capacity(ev_rids_raw.len());
        let mut driver_paths: BTreeSet<String> = BTreeSet::new();
        for er in ev_rids_raw {
            let rid = Digest::from_cbor(er)?;
            let rec = self
                .receipts
                .get(&(repo.to_owned(), rid.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame(
                        "CommitLanding references unknown evidence receipt".into(),
                    )
                })?;
            if rec.ordinal >= ord {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding evidence receipt not committed prior to landing".into(),
                ));
            }
            if let Some(ref cspec_v) = rec.check_spec_cbor {
                for (dp_k, _) in cspec_v.as_array()?[7].as_map()? {
                    driver_paths.insert(dp_k.as_text()?.to_owned());
                }
            }
            ev_digests.push(rid);
        }

        // 8. Validate each landed item in window order: approval, ancestry, roles, carry-forward!
        let mut prev_tree_id = r0_tree.clone();
        let mut prev_flat = r0_flat.clone();
        let mut prev_bytes = r0_bytes;
        let mut prev_dirs = r0_dirs;
        let mut prev_rev_id = first_base_rev;

        let mut items = Vec::with_capacity(raw_items.len());
        for (idx_it, raw_it) in raw_items.iter().enumerate() {
            let it = raw_it.as_array()?;
            if it.len() != 9 {
                return Err(CoreError::InvalidFrame(
                    "LandedRevisionItem expects 9 fields".into(),
                ));
            }
            let chg_id = it[0].as_text()?;
            validate_segment_id(chg_id)?;
            let s_app = &it[1];
            let rev_id = Digest::from_cbor(&it[2])?;
            let base_rev = if it[3].is_null() {
                None
            } else {
                Some(Digest::from_cbor(&it[3])?)
            };
            let tree_id = Digest::from_cbor(&it[4])?;
            let proj_tree = if it[5].is_null() {
                None
            } else {
                Some(Digest::from_cbor(&it[5])?)
            };
            let intent_id = Digest::from_cbor(&it[6])?;
            let landed_ms = it[7].as_u64()?;
            let is_tip = it[8].as_bool()?;
            if !(1..=h_clock).contains(&landed_ms) || is_tip != (idx_it == raw_items.len() - 1) {
                return Err(CoreError::InvalidFrame(
                    "LandedRevisionItem timestamp or is_batch_tip invalid".into(),
                ));
            }
            if base_rev != prev_rev_id {
                return Err(CoreError::InvalidFrame(
                    "LandedRevisionItem base_revision chain mismatch".into(),
                ));
            }

            let rev_info = self
                .revisions
                .get(&(repo.to_owned(), rev_id.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("CommitLanding references unknown revision".into())
                })?;
            if rev_info.change_id != chg_id
                || rev_info.base_revision != base_rev
                || rev_info.tree_id != tree_id
                || rev_info.intent_id != intent_id
                || rev_info.has_conflicts
                || landed_ms < rev_info.created_at_ms
            {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding revision mismatch, timestamp < created_at_ms, or has_conflicts"
                        .into(),
                ));
            }

            // Re-verify item tree closure against current live packs & policy consistency.
            let live_red_now = self.live_redacted_by_repo.get(repo);
            let cand_cl = verify_tree_closure(
                store,
                live_red_now,
                repo,
                repo_alg,
                &tree_id,
                ord,
                &vis_pks,
                true,
                false,
            )?;
            let _ = effective_policy_from_tree(
                store,
                live_red_now,
                repo,
                repo_alg,
                &cand_cl.flat_files,
                &cand_cl.file_bytes,
                ord,
                &vis_pks,
                false,
                false,
            )?;

            let ainfo = self.verify_signed_approval(
                undo,
                s_app,
                repo,
                chg_id,
                Some(branch),
                h_clock,
                true,
                filter_repo,
                true,
                verifier,
            )?;
            if !self.is_same_change_ancestor(repo, chg_id, &ainfo.approved_rev, &rev_id) {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord.approved_rev is not an ancestor of landed revision_id".into(),
                ));
            }

            let approver_rset = self
                .identity
                .effective_roles(Some(repo), &ainfo.approver_sponsor);
            if need_root_ga_approval && !approver_rset.contains(&0) {
                return Err(CoreError::InvalidSignature(
                    "parentless new branch in non-empty repo requires GlobalAdmin approval".into(),
                ));
            }
            let mut active_br_pols: Vec<&CborValue> = vec![c_br_pol];
            if enforce_b_approver {
                active_br_pols.push(b_br_pol);
            }
            for (_, p_br) in &protecting_pols {
                active_br_pols.push(p_br);
            }
            let chg_sponsors = self
                .change_authors
                .get(&(repo.to_owned(), chg_id.to_owned()));
            for br_p_chk in active_br_pols {
                let bp_a = br_p_chk.as_array()?;
                let allowed_roles = cbor_role_set(&bp_a[5])?;
                if !approver_rset.iter().any(|r| allowed_roles.contains(r)) {
                    return Err(CoreError::InvalidSignature(
                        "CommitLanding approver lacks branch approver_roles".into(),
                    ));
                }
                if bp_a[6].as_bool()? && ainfo.approver_sponsor_kind != 0 {
                    return Err(CoreError::InvalidSignature(
                        "branch require_human_sponsor violated".into(),
                    ));
                }
                if bp_a[7].as_bool()?
                    && chg_sponsors
                        .is_some_and(|s| s.all_sponsors.contains(&ainfo.approver_sponsor))
                {
                    return Err(CoreError::InvalidSignature(
                        "branch independent_sponsor_approval violated across Change sponsors"
                            .into(),
                    ));
                }
            }
            if needs_policy_owner {
                let b_owners = cbor_role_set(&b_pol_arr[1])?;
                if !approver_rset.iter().any(|r| b_owners.contains(r)) {
                    return Err(CoreError::InvalidSignature(
                        "PolicyCut requires approval from R_0.policy.policy_owners".into(),
                    ));
                }
            }

            // Approval tree binding OR full 3-way projection + carry-forward (`ProseGuard` / Tier 1 / Tier 2 / Tier 3).
            if let Some(ref pt_dig) = proj_tree {
                self.verify_item_carry_forward(
                    store,
                    repo,
                    repo_alg,
                    &ainfo.approved_rev,
                    pt_dig,
                    prev_tree_id.as_ref(),
                    &prev_flat,
                    &prev_bytes,
                    prev_dirs,
                    &cand_cl.flat_files,
                    &cand_cl.file_bytes,
                    b_br_pol,
                    c_br_pol,
                    enforce_b_approver,
                    semantic_policy_changed,
                    &c_checks_map,
                    &c_regs_map,
                    &ev_digests,
                    &driver_paths,
                    ord,
                    h_clock,
                    &vis_pks,
                )?;
            } else if ainfo.approved_rev != rev_id || ainfo.approved_tree != tree_id {
                return Err(CoreError::InvalidFrame(
                    "SignedApproval covers a different Revision/Tree (code swapped after approval)"
                        .into(),
                ));
            }

            prev_rev_id = Some(rev_id.clone());
            prev_tree_id = Some(tree_id);
            prev_flat = cand_cl.flat_files;
            prev_bytes = cand_cl.file_bytes;
            prev_dirs = cand_cl.total_dirs;

            items.push(CommitLandingItem {
                change_id: chg_id.to_owned(),
                revision_id: rev_id,
                landed_at_ms: landed_ms,
            });
        }

        // 9. Verify all required checks across `b_br_pol[9]`, `protecting_pols`, and `c_br_pol[8..=9]`.
        let b_min_assur = u8::try_from(b_br_pol.as_array()?[4].as_u64()?).unwrap_or(0);
        for b_chk_v in b_br_pol.as_array()?[9].as_array()? {
            let b_chk = b_chk_v.as_text()?;
            if waived_base.contains(b_chk) {
                continue;
            }
            let Some(pchk) = b_checks_map.get(b_chk) else {
                return Err(CoreError::InvalidFrame(format!(
                    "unsatisfied R_0.policy base landing_check {b_chk:?}"
                )));
            };
            if !self.any_evidence_satisfies(
                store,
                repo,
                repo_alg,
                r0_tree.as_ref(),
                Some(&r0_flat),
                r0_dirs,
                &rk_tree,
                &rk_closure.flat_files,
                rk_closure.total_dirs,
                b_chk,
                pchk,
                &ev_digests,
                h_clock,
                b_min_assur,
                ord,
                &vis_pks,
            )? {
                return Err(CoreError::InvalidFrame(format!(
                    "unsatisfied R_0.policy base landing_check {b_chk:?}"
                )));
            }
        }
        for (p_obj_pr, p_br_pr) in &protecting_pols {
            let pr_chks = cbor_text_map(&p_obj_pr.as_array()?[5])?;
            let pr_br_arr = p_br_pr.as_array()?;
            let pr_min_assur = u8::try_from(pr_br_arr[4].as_u64()?).unwrap_or(0);
            for p_chk_v in pr_br_arr[9].as_array()? {
                let p_chk = p_chk_v.as_text()?;
                if waived_base.contains(p_chk) {
                    continue;
                }
                let Some(pchk) = pr_chks.get(p_chk) else {
                    return Err(CoreError::InvalidFrame(format!(
                        "unsatisfied active repo policy check {p_chk:?} protecting new branch {branch:?}"
                    )));
                };
                if !self.any_evidence_satisfies(
                    store,
                    repo,
                    repo_alg,
                    r0_tree.as_ref(),
                    Some(&r0_flat),
                    r0_dirs,
                    &rk_tree,
                    &rk_closure.flat_files,
                    rk_closure.total_dirs,
                    p_chk,
                    pchk,
                    &ev_digests,
                    h_clock,
                    pr_min_assur,
                    ord,
                    &vis_pks,
                )? {
                    return Err(CoreError::InvalidFrame(format!(
                        "unsatisfied active repo policy check {p_chk:?} protecting new branch {branch:?}"
                    )));
                }
            }
        }
        let c_br_arr = c_br_pol.as_array()?;
        let c_min_assur = u8::try_from(c_br_arr[4].as_u64()?).unwrap_or(0);
        for c_chk_v in c_br_arr[8]
            .as_array()?
            .iter()
            .chain(c_br_arr[9].as_array()?.iter())
        {
            let c_chk = c_chk_v.as_text()?;
            let Some(pchk) = c_checks_map.get(c_chk) else {
                return Err(CoreError::InvalidFrame(format!(
                    "unsatisfied R_k.policy check {c_chk:?}"
                )));
            };
            if !self.any_evidence_satisfies(
                store,
                repo,
                repo_alg,
                r0_tree.as_ref(),
                Some(&r0_flat),
                r0_dirs,
                &rk_tree,
                &rk_closure.flat_files,
                rk_closure.total_dirs,
                c_chk,
                pchk,
                &ev_digests,
                h_clock,
                c_min_assur,
                ord,
                &vis_pks,
            )? {
                return Err(CoreError::InvalidFrame(format!(
                    "unsatisfied R_k.policy check {c_chk:?}"
                )));
            }
        }

        // 10. Verify cross-repo `consumer_receipt_ids`, `co_landed_consumers`, and Required consumers.
        self.verify_consumers(
            store,
            repo,
            branch,
            &lg_id,
            &rk_rev,
            &rk_tree,
            b_pol_arr[9].as_array()?,
            c_pol_arr[9].as_array()?,
            cons_rids_raw,
            co_cons_raw,
            &waived_cons,
            withheld_count,
            filter_repo,
            pre_pack_keys,
            frame_landed_by_lg,
            ord,
            h_clock,
        )?;

        // 11. Stage branch_policies & RetractRecord taint updates with UndoLog coverage.
        let bp_key = (repo.to_owned(), branch.to_owned());
        let prev_bp = self.branch_policies.insert(bp_key.clone(), c_pol_dig);
        undo.push(UndoOp::BranchPolicy(bp_key, prev_bp));

        if let Some((bump_ep, aff_digs)) = retract_taint_info {
            if bump_ep {
                let prev = self.repo_taint_epoch.get(repo).copied();
                let next_val = prev.unwrap_or(0) + 1;
                self.repo_taint_epoch.insert(repo.to_owned(), next_val);
                undo.push(UndoOp::RepoTaintEpoch(repo.to_owned(), prev));
            } else {
                for sd in aff_digs {
                    let sk = (repo.to_owned(), sd.bytes().to_vec());
                    let prev = self.scope_taint_gen.get(&sk).copied();
                    let next_val = prev.unwrap_or(0) + 1;
                    self.scope_taint_gen.insert(sk.clone(), next_val);
                    undo.push(UndoOp::ScopeTaintGen(sk, prev));
                }
            }
        }

        Ok((
            lg_id,
            RepoCommitLanding {
                repo_id: repo.to_owned(),
                repo_alg,
                branch: branch.to_owned(),
                is_writer_autonomous: is_writer_auto,
                auto_land_enabled,
                items,
            },
            staged_retract,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_retract_record(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        branch: &str,
        exp_tip: Option<&Digest>,
        rk_rev: &Digest,
        rk_flat: &BTreeMap<String, FlatEntry>,
        rk_bytes: &BTreeMap<String, Option<Vec<u8>>>,
        item_count: usize,
        retract_val: &CborValue,
        c_checks_map: &BTreeMap<String, CborValue>,
        pinned_land_raw: &[CborValue],
        ord: u64,
        vis_pks: &BTreeSet<String>,
    ) -> Result<(StagedRetract, bool, Vec<Digest>)> {
        let rk_rec = self
            .revisions
            .get(&(repo.to_owned(), rk_rev.clone()))
            .ok_or_else(|| CoreError::InvalidFrame("RetractRecord unknown revert rev".into()))?;
        if item_count != 1 || rk_rec.origin != 6 {
            return Err(CoreError::InvalidFrame(
                "RetractRecord requires solo CommitLanding (k == 1) with RevisionOrigin::Revert (6)"
                    .into(),
            ));
        }
        let rr = retract_val.as_array()?;
        if rr.len() != 4 {
            return Err(CoreError::InvalidFrame(
                "RetractRecord expects 4 fields".into(),
            ));
        }
        let rev_t_id = Digest::from_cbor(&rr[0])?;
        let ret_range_raw = rr[1].as_array()?;
        let aff_scopes_raw = rr[2].as_array()?;
        let bump_ep = rr[3].as_bool()?;
        let Some(et) = exp_tip else {
            return Err(CoreError::InvalidFrame(
                "RetractRecord requires existing expected_tip".into(),
            ));
        };
        if !(1..=65_536).contains(&ret_range_raw.len()) || aff_scopes_raw.len() > 4_096 {
            return Err(CoreError::InvalidFrame(
                "RetractRecord retracted_tip_range/affected_scope_digests bounds violation".into(),
            ));
        }
        let mut ret_range = Vec::with_capacity(ret_range_raw.len());
        for d in ret_range_raw {
            ret_range.push(Digest::from_cbor(d)?);
        }
        let mut aff_scopes = Vec::with_capacity(aff_scopes_raw.len());
        for d in aff_scopes_raw {
            aff_scopes.push(Digest::from_cbor(d)?);
        }

        // Walk `base_revision` lineage backwards from `exp_tip` to `rev_t_id`.
        let mut rev_chain_back = Vec::new();
        let mut cur_b: Option<Digest> = Some(et.clone());
        let mut found_t = false;
        let mut seen_walk = BTreeSet::new();
        while let Some(cb) = cur_b {
            if !seen_walk.insert(cb.clone()) {
                break;
            }
            rev_chain_back.push(cb.clone());
            if cb == rev_t_id {
                found_t = true;
                break;
            }
            cur_b = self
                .revisions
                .get(&(repo.to_owned(), cb))
                .and_then(|r| r.base_revision.clone());
        }
        if !found_t {
            return Err(CoreError::InvalidFrame(
                "RetractRecord revert_rev_id not found in expected_tip base_revision lineage"
                    .into(),
            ));
        }
        rev_chain_back.reverse();
        let retract_span = rev_chain_back;
        let is_full_enum = retract_span.len() <= 65_536 && ret_range == retract_span;
        let is_two_endpoint = retract_span.len() > 65_536
            && ret_range == vec![rev_t_id.clone(), et.clone()]
            && aff_scopes.is_empty()
            && bump_ep;
        if !(is_full_enum || is_two_endpoint) {
            return Err(CoreError::InvalidFrame(
                "RetractRecord retracted_tip_range must be full contiguous suffix [revert_rev_id .. expected_tip]"
                    .into(),
            ));
        }

        // Verify candidate tree satisfies one of the 3 exact revert shapes (`v0.32`).
        let rev_t_rec = &self.revisions[&(repo.to_owned(), rev_t_id.clone())];
        let pre_bad_rec = rev_t_rec
            .base_revision
            .as_ref()
            .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
        let empty_f: BTreeMap<String, FlatEntry> = BTreeMap::new();
        let empty_b: BTreeMap<String, Option<Vec<u8>>> = BTreeMap::new();
        let pre_bad_flat = pre_bad_rec.map_or(&empty_f, |r| &r.flat_files);
        let pre_bad_bytes = pre_bad_rec.map_or(&empty_b, |r| &r.file_bytes);
        let bad_flat = &rev_t_rec.flat_files;
        let bad_bytes = &rev_t_rec.file_bytes;
        let exp_tip_rec = &self.revisions[&(repo.to_owned(), et.clone())];
        let exp_tip_flat = &exp_tip_rec.flat_files;
        let exp_tip_bytes = &exp_tip_rec.file_bytes;
        let live_red = self.live_redacted_by_repo.get(repo);

        let shape1_ok = rk_flat == pre_bad_flat;
        let shape3_ok = et != &rev_t_id && rk_flat == exp_tip_flat;
        let mut shape2_ok = true;
        let mut bad_touched: BTreeSet<&str> = BTreeSet::new();
        for p in pre_bad_flat.keys().chain(bad_flat.keys()) {
            if pre_bad_flat.get(p) != bad_flat.get(p) {
                bad_touched.insert(p.as_str());
            }
        }
        if bad_touched.is_empty() {
            shape2_ok = false;
        } else {
            let mut all_s2: BTreeSet<&str> = pre_bad_flat.keys().map(String::as_str).collect();
            all_s2.extend(bad_flat.keys().map(String::as_str));
            all_s2.extend(exp_tip_flat.keys().map(String::as_str));
            all_s2.extend(rk_flat.keys().map(String::as_str));
            for p in all_s2 {
                if !bad_touched.contains(p) {
                    if rk_flat.get(p) != exp_tip_flat.get(p) {
                        shape2_ok = false;
                        break;
                    }
                } else {
                    let vb = bad_flat.get(p);
                    let va = pre_bad_flat.get(p);
                    let vt = exp_tip_flat.get(p);
                    let vp = rk_flat.get(p);
                    if vt == vb || vt == va {
                        if vp != va {
                            shape2_ok = false;
                            break;
                        }
                    } else if verify_clean_3way_path(
                        p,
                        vb,
                        va,
                        vt,
                        vp,
                        bad_bytes.get(p).and_then(|o| o.as_deref()),
                        pre_bad_bytes.get(p).and_then(|o| o.as_deref()),
                        exp_tip_bytes.get(p).and_then(|o| o.as_deref()),
                        rk_bytes.get(p).and_then(|o| o.as_deref()),
                        live_red,
                        "RetractRecord Shape 2",
                    )
                    .is_err()
                    {
                        shape2_ok = false;
                        break;
                    }
                }
            }
        }
        if !(shape1_ok || shape2_ok || shape3_ok) {
            return Err(CoreError::InvalidFrame(
                "RetractRecord false revert: tree is neither full rollback, clean inverse merge, nor pure fix-forward"
                    .into(),
            ));
        }

        if bump_ep {
            if !aff_scopes.is_empty() {
                return Err(CoreError::InvalidFrame(
                    "RetractRecord with bump_repo_taint_epoch=true must have empty affected_scope_digests"
                        .into(),
                ));
            }
        } else {
            let mut aff_set: BTreeSet<Vec<u8>> = BTreeSet::new();
            for d in &aff_scopes {
                if !aff_set.insert(d.bytes().to_vec()) {
                    return Err(CoreError::InvalidFrame(
                        "RetractRecord duplicate affected_scope_digest".into(),
                    ));
                }
            }
            let pre_bad_tree = pre_bad_rec.map(|r| &r.tree_id);
            let pre_bad_dirs = pre_bad_rec.map_or(1, |r| r.total_dirs);
            let mut cur_vis_ret = vis_pks.clone();
            for pm in pinned_land_raw {
                if let Some(pk) = pm
                    .as_array()
                    .ok()
                    .and_then(|a| a.first())
                    .and_then(|v| v.as_text().ok())
                {
                    cur_vis_ret.insert(pk.to_owned());
                }
            }
            let mut exact_affected: BTreeSet<Vec<u8>> = BTreeSet::new();
            for sp_rev in &retract_span {
                let sp_rec = &self.revisions[&(repo.to_owned(), sp_rev.clone())];
                for pce_ret in c_checks_map.values() {
                    let cspec_dig = Digest::from_cbor(&pce_ret.as_array()?[0])?;
                    if let Some(cs_raw) = resolve_member_checked(
                        store,
                        live_red,
                        repo,
                        repo_alg,
                        &cspec_dig,
                        MemberKind::CheckSpec,
                        ord,
                        &cur_vis_ret,
                        false,
                        false,
                    )? {
                        let cs_obj = cbor_decode(&cs_raw)?;
                        validate_check_spec_obj(&cs_obj)?;
                        let sd_tip = compute_scope_digest_for_tree(
                            repo_alg,
                            &sp_rec.tree_id,
                            &sp_rec.flat_files,
                            sp_rec.total_dirs,
                            &cs_obj,
                        )?;
                        let sd_pre = match pre_bad_tree {
                            Some(pbt) => Some(compute_scope_digest_for_tree(
                                repo_alg,
                                pbt,
                                pre_bad_flat,
                                pre_bad_dirs,
                                &cs_obj,
                            )?),
                            None => None,
                        };
                        if sd_pre.as_ref() != Some(&sd_tip) {
                            exact_affected.insert(sd_tip.bytes().to_vec());
                        }
                    }
                }
            }
            if aff_set != exact_affected {
                return Err(CoreError::InvalidFrame(
                    "RetractRecord with bump_repo_taint_epoch=false must list exact affected_scope_digests"
                        .into(),
                ));
            }
        }

        Ok((
            StagedRetract {
                repo_id: repo.to_owned(),
                branch: branch.to_owned(),
                revert_rev_id: rev_t_id,
                retracted_suffix: retract_span,
                shape1_ok,
                shape3_ok,
            },
            bump_ep,
            aff_scopes,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_item_carry_forward(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        approved_rev: &Digest,
        proj_tree: &Digest,
        prev_tree_id: Option<&Digest>,
        prev_flat: &BTreeMap<String, FlatEntry>,
        prev_bytes: &BTreeMap<String, Option<Vec<u8>>>,
        prev_dirs: u64,
        cand_flat: &BTreeMap<String, FlatEntry>,
        cand_bytes: &BTreeMap<String, Option<Vec<u8>>>,
        b_br_pol: &CborValue,
        c_br_pol: &CborValue,
        enforce_b_approver: bool,
        semantic_policy_changed: bool,
        c_checks_map: &BTreeMap<String, CborValue>,
        c_regs_map: &BTreeMap<String, CborValue>,
        ev_digests: &[Digest],
        driver_paths: &BTreeSet<String>,
        ord: u64,
        h_clock: u64,
        vis_pks: &BTreeSet<String>,
    ) -> Result<()> {
        let live_red = self.live_redacted_by_repo.get(repo);
        let proj_cl = verify_tree_closure(
            store, live_red, repo, repo_alg, proj_tree, ord, vis_pks, true, true,
        )?;
        if proj_cl.has_conflicts {
            return Err(CoreError::InvalidFrame(
                "projected_tree cannot contain conflicts".into(),
            ));
        }

        let app_rev_rec = &self.revisions[&(repo.to_owned(), approved_rev.clone())];
        let ab_rec = app_rev_rec
            .base_revision
            .as_ref()
            .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
        let empty_f: BTreeMap<String, FlatEntry> = BTreeMap::new();
        let empty_b: BTreeMap<String, Option<Vec<u8>>> = BTreeMap::new();
        let ab_flat = ab_rec.map_or(&empty_f, |r| &r.flat_files);
        let ab_bytes = ab_rec.map_or(&empty_b, |r| &r.file_bytes);

        let mut all_3w: BTreeSet<&str> = ab_flat.keys().map(String::as_str).collect();
        all_3w.extend(app_rev_rec.flat_files.keys().map(String::as_str));
        all_3w.extend(prev_flat.keys().map(String::as_str));
        all_3w.extend(proj_cl.flat_files.keys().map(String::as_str));
        for p3 in all_3w {
            let vb = ab_flat.get(p3);
            let va = app_rev_rec.flat_files.get(p3);
            let vt = prev_flat.get(p3);
            let vp = proj_cl.flat_files.get(p3);
            if vt == vb {
                if vp != va {
                    return Err(CoreError::InvalidFrame(format!(
                        "3-way projection altered path {p3:?} untouched by target base"
                    )));
                }
            } else if va == vb {
                if vp != vt {
                    return Err(CoreError::InvalidFrame(format!(
                        "3-way projection altered target path {p3:?} untouched by approved change"
                    )));
                }
            } else if va == vt {
                if vp != va {
                    return Err(CoreError::InvalidFrame(format!(
                        "3-way projection dropped agreed change on {p3:?}"
                    )));
                }
            } else {
                verify_clean_3way_path(
                    p3,
                    vb,
                    va,
                    vt,
                    vp,
                    ab_bytes.get(p3).and_then(|o| o.as_deref()),
                    app_rev_rec.file_bytes.get(p3).and_then(|o| o.as_deref()),
                    prev_bytes.get(p3).and_then(|o| o.as_deref()),
                    proj_cl.file_bytes.get(p3).and_then(|o| o.as_deref()),
                    live_red,
                    "3-way projection",
                )?;
            }
        }

        // Compute allowed carry-forward set (`c_br_pol[10]`, intersected with `b_br_pol[10]` on PolicyCut).
        let mut cf_allow: BTreeSet<String> = BTreeSet::new();
        for x in c_br_pol.as_array()?[10].as_array()? {
            cf_allow.insert(x.as_text()?.to_owned());
        }
        if enforce_b_approver && semantic_policy_changed {
            let mut b_cf: BTreeSet<String> = BTreeSet::new();
            for x in b_br_pol.as_array()?[10].as_array()? {
                b_cf.insert(x.as_text()?.to_owned());
            }
            cf_allow = cf_allow.intersection(&b_cf).cloned().collect();
        }

        let mut diff_paths: BTreeSet<&str> = BTreeSet::new();
        for p in proj_cl.flat_files.keys().chain(cand_flat.keys()) {
            if proj_cl.flat_files.get(p) != cand_flat.get(p) {
                diff_paths.insert(p.as_str());
            }
        }
        let is_manifest_path = |mp: &str| {
            mp == "Cargo.toml"
                || mp.ends_with("/Cargo.toml")
                || mp == "package.json"
                || mp.ends_with("/package.json")
        };
        let manifests_unchanged = diff_paths.iter().all(|mp| !is_manifest_path(mp));
        let stable_manifests: BTreeSet<String> = proj_cl
            .flat_files
            .iter()
            .filter_map(|(mp, ment)| {
                if is_manifest_path(mp)
                    && matches!(ment, FlatEntry::File(f) if !f.executable)
                    && cand_flat.get(mp) == Some(ment)
                {
                    Some(mp.clone())
                } else {
                    None
                }
            })
            .collect();

        // Tier-3 unlinked ExternalEffect guard.
        let linked_ext_ops = self.linked_external_ops_by_repo.get(repo);
        for ((er, ext_b), atts) in &self.external_op_attempts {
            if er != repo {
                continue;
            }
            let any_active = atts.iter().any(|&(pk, ref pjk, patt)| {
                self.dispatched_jobs
                    .get(&(er.clone(), pk, pjk.clone(), patt))
                    .and_then(|d| d.terminal_kind)
                    != Some(3)
            });
            if any_active && !linked_ext_ops.is_some_and(|s| s.contains(ext_b)) {
                return Err(CoreError::protocol(
                    "ERR_TIER3_UNLINKED_EXTERNAL_EFFECT",
                    "unlinked ExternalEffect operation blocks carry-forward",
                ));
            }
        }

        let repo_irrev_keys: BTreeSet<String> = self
            .irreversible_states
            .keys()
            .filter(|(r, _, _, _)| r == repo)
            .map(|(_, _, _, k)| k.clone())
            .collect();

        for dp in diff_paths {
            if is_tier3_irreversible_path(dp, &repo_irrev_keys) {
                return Err(CoreError::protocol(
                    "ERR_TIER3_CARRY_FORWARD_FORBIDDEN",
                    format!("irreversible/migration path {dp:?}"),
                ));
            }
            let mut ok_cf = false;

            // ProseGuard (`ast:markdown_docs_only`).
            if cf_allow.contains("ast:markdown_docs_only") {
                let p_ent = proj_cl.flat_files.get(dp);
                let c_ent = cand_flat.get(dp);
                if let Some(FlatEntry::File(cf)) = c_ent {
                    let c_ok =
                        !cf.executable && !live_red.is_some_and(|s| s.contains(cf.blob_id.bytes()));
                    let p_ok = match p_ent {
                        None => true,
                        Some(FlatEntry::File(pf)) => {
                            !pf.executable
                                && !live_red.is_some_and(|s| s.contains(pf.blob_id.bytes()))
                        }
                        _ => false,
                    };
                    if c_ok && p_ok && is_prose_guard_path(dp, false, driver_paths) {
                        let pb_md = proj_cl.file_bytes.get(dp).and_then(|o| o.as_deref());
                        let cb_md = cand_bytes.get(dp).and_then(|o| o.as_deref());
                        match (p_ent, pb_md, cb_md) {
                            (None, _, None) => ok_cf = true,
                            (None, _, Some(cb)) if extract_markdown_code_fences(cb).is_empty() => {
                                ok_cf = true;
                            }
                            (Some(_), Some(pb), Some(cb))
                                if extract_markdown_code_fences(pb)
                                    == extract_markdown_code_fences(cb) =>
                            {
                                ok_cf = true;
                            }
                            (Some(_), None, _) | (Some(_), _, None) => {
                                // Redacted strictly after this landing (`ord_r > ord`).
                                ok_cf = true;
                            }
                            _ => {}
                        }
                    }
                }
            }

            // Tier 1 / Tier 2 VerifiedRegenerator.
            if !ok_cf && manifests_unchanged {
                let p_ent = proj_cl.flat_files.get(dp);
                let c_ent = cand_flat.get(dp);
                if let Some(FlatEntry::File(cf)) = c_ent {
                    let entries_ok = !cf.executable
                        && match p_ent {
                            None => true,
                            Some(FlatEntry::File(pf)) => !pf.executable,
                            _ => false,
                        };
                    if entries_ok {
                        'reg_loop: for (reg_id, reg_val) in c_regs_map {
                            if !cf_allow.contains(reg_id) {
                                continue;
                            }
                            let reg_arr = reg_val.as_array()?;
                            let r_tier = reg_arr[0].as_u64()?;
                            let r_chk_id = reg_arr[1].as_text()?;
                            let r_globs = reg_arr[2].as_array()?;
                            let r_lfmt = if reg_arr[3].is_null() {
                                None
                            } else {
                                Some(u8::try_from(reg_arr[3].as_u64()?).unwrap_or(u8::MAX))
                            };
                            if !r_globs
                                .iter()
                                .any(|g| g.as_text().is_ok_and(|gp| seg_glob_match(gp, dp)))
                            {
                                continue;
                            }
                            let Some(pol_chk) = c_checks_map.get(r_chk_id) else {
                                continue;
                            };
                            if pol_chk.as_array()?[2].as_u64()? != 1 {
                                continue;
                            }
                            for er_dig in ev_digests {
                                let er = &self.receipts[&(repo.to_owned(), er_dig.clone())];
                                if er.job_kind != 1 {
                                    continue;
                                }
                                let Some(ref rpay_v) = er.payload_cbor else {
                                    continue;
                                };
                                let rpay = rpay_v.as_array()?;
                                if Digest::from_cbor(&rpay[8]).ok().as_ref() != Some(proj_tree) {
                                    continue;
                                }
                                let art_map = cbor_text_map(&rpay[18])?;
                                let Some(art_d) = art_map.get(dp) else {
                                    continue;
                                };
                                let aa = art_d.as_array()?;
                                if aa[0].as_u64()? != 0 {
                                    continue;
                                }
                                let ab = aa[1].as_array()?;
                                if Digest::from_cbor(&ab[0])? != cf.blob_id
                                    || ab[3].as_u64()? != cf.size_bytes
                                {
                                    continue;
                                }
                                let ctx = CheckEvalCtx {
                                    repo_id: repo,
                                    repo_alg,
                                    base_tree: prev_tree_id,
                                    base_flat: Some(prev_flat),
                                    base_dirs: prev_dirs,
                                    cand_tree: proj_tree,
                                    cand_flat: &proj_cl.flat_files,
                                    cand_dirs: proj_cl.total_dirs,
                                    check_id: r_chk_id,
                                    pol_chk,
                                    rec_entry: er,
                                    now_ms: h_clock,
                                    expected_upstream_binding: None,
                                    min_assurance: 1,
                                    ord,
                                    vis_pks,
                                };
                                if !check_satisfied_11(self, store, &ctx)? {
                                    continue;
                                }
                                if r_tier == 2 {
                                    let lf_entries = [
                                        ab_flat.get(dp),
                                        app_rev_rec.flat_files.get(dp),
                                        prev_flat.get(dp),
                                        cand_flat.get(dp),
                                    ];
                                    let pre_red_lf = lf_entries.iter().any(|e| {
                                        matches!(e, Some(FlatEntry::File(f)) if live_red.is_some_and(|s| s.contains(f.blob_id.bytes())))
                                    });
                                    if pre_red_lf {
                                        continue;
                                    }
                                    let w_keys = [
                                        format!("__wvn_lockgraph/{dp}/prior"),
                                        format!("__wvn_lockgraph/{dp}/approved"),
                                        format!("__wvn_lockgraph/{dp}/base"),
                                        format!("__wvn_lockgraph/{dp}/cand"),
                                    ];
                                    if !w_keys.iter().all(|wk| art_map.contains_key(wk)) {
                                        continue;
                                    }
                                    let mut w_blobs: Vec<Vec<u8>> = Vec::with_capacity(4);
                                    let mut any_future_red_w = false;
                                    let mut bad_w = false;
                                    for wk in &w_keys {
                                        let wa = art_map[wk].as_array()?;
                                        if wa[0].as_u64()? != 0 {
                                            bad_w = true;
                                            break;
                                        }
                                        let wb = wa[1].as_array()?;
                                        let wbid = Digest::from_cbor(&wb[0])?;
                                        let wrid = Digest::from_cbor(&wb[1])?;
                                        let wchk = wb[2].as_bool()?;
                                        let wsz = wb[3].as_u64()?;
                                        if live_red.is_some_and(|s| s.contains(wbid.bytes())) {
                                            bad_w = true;
                                            break;
                                        }
                                        let (_, w_raw) = verify_blob_closure(
                                            store, live_red, repo, repo_alg, &wbid, &wrid, wchk,
                                            wsz, ord, vis_pks, true, false,
                                        )?;
                                        match w_raw {
                                            Some(bytes) => w_blobs.push(bytes),
                                            None => any_future_red_w = true,
                                        }
                                    }
                                    if bad_w {
                                        continue;
                                    }
                                    let expected_lf_bids: [Option<Digest>; 4] = [
                                        match lf_entries[0] {
                                            Some(FlatEntry::File(f)) => Some(f.blob_id.clone()),
                                            _ => None,
                                        },
                                        match lf_entries[1] {
                                            Some(FlatEntry::File(f)) => Some(f.blob_id.clone()),
                                            _ => None,
                                        },
                                        match lf_entries[2] {
                                            Some(FlatEntry::File(f)) => Some(f.blob_id.clone()),
                                            _ => None,
                                        },
                                        match lf_entries[3] {
                                            Some(FlatEntry::File(f)) => Some(f.blob_id.clone()),
                                            _ => None,
                                        },
                                    ];
                                    if !any_future_red_w
                                        && !verify_tier2_lockfile_union(
                                            r_lfmt,
                                            &w_blobs,
                                            &expected_lf_bids,
                                            &stable_manifests,
                                        )
                                    {
                                        continue;
                                    }
                                }
                                ok_cf = true;
                                break 'reg_loop;
                            }
                        }
                    }
                }
            }

            if !ok_cf {
                return Err(CoreError::InvalidFrame(format!(
                    "unapproved post-approval edit on {dp:?} outside carry_forward"
                )));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn any_evidence_satisfies(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        base_tree: Option<&Digest>,
        base_flat: Option<&BTreeMap<String, FlatEntry>>,
        base_dirs: u64,
        cand_tree: &Digest,
        cand_flat: &BTreeMap<String, FlatEntry>,
        cand_dirs: u64,
        check_id: &str,
        pol_chk: &CborValue,
        ev_digests: &[Digest],
        h_clock: u64,
        min_assurance: u8,
        ord: u64,
        vis_pks: &BTreeSet<String>,
    ) -> Result<bool> {
        for er_dig in ev_digests {
            let er = &self.receipts[&(repo.to_owned(), er_dig.clone())];
            let ctx = CheckEvalCtx {
                repo_id: repo,
                repo_alg,
                base_tree,
                base_flat,
                base_dirs,
                cand_tree,
                cand_flat,
                cand_dirs,
                check_id,
                pol_chk,
                rec_entry: er,
                now_ms: h_clock,
                expected_upstream_binding: None,
                min_assurance,
                ord,
                vis_pks,
            };
            if check_satisfied_11(self, store, &ctx)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_consumers(
        &self,
        store: &dyn MemberStore,
        w_repo: &str,
        branch: &str,
        lg_id: &FixedUlid,
        rk_rev: &Digest,
        rk_tree: &Digest,
        b_consumers: &[CborValue],
        c_consumers: &[CborValue],
        cons_rids_raw: &[CborValue],
        co_cons_raw: &[CborValue],
        waived_cons: &BTreeSet<(String, String, String)>,
        withheld_count: usize,
        filter_repo: Option<&str>,
        pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
        frame_landed_by_lg: &BTreeMap<FixedUlid, BTreeMap<(String, String), CborValue>>,
        ord: u64,
        h_clock: u64,
    ) -> Result<()> {
        let mut declared: BTreeSet<(String, String)> = BTreeSet::new();
        for cr in b_consumers.iter().chain(c_consumers.iter()) {
            let ca = cr.as_array()?;
            declared.insert((ca[0].as_text()?.to_owned(), ca[1].as_text()?.to_owned()));
        }

        let mut parsed_cons_rids: Vec<(String, String, Digest, [u8; 32])> =
            Vec::with_capacity(cons_rids_raw.len());
        for cr in cons_rids_raw {
            let ca = cr.as_array()?;
            if ca.len() != 4 {
                return Err(CoreError::InvalidFrame(
                    "consumer_receipt_ids entry expects 4 fields".into(),
                ));
            }
            let dr = ca[0].as_text()?.to_owned();
            let db = ca[1].as_text()?.to_owned();
            let rid = Digest::from_cbor(&ca[2])?;
            let nonce: [u8; 32] = ca[3].as_bytes()?.try_into().map_err(|_| {
                CoreError::InvalidFrame("consumer_receipt_ids bind_nonce must be 32 B".into())
            })?;
            if !declared.contains(&(dr.clone(), db.clone())) {
                return Err(CoreError::InvalidFrame(format!(
                    "undeclared foreign consumer_receipt_ids target ({dr:?}, {db:?})"
                )));
            }
            parsed_cons_rids.push((dr, db, rid, nonce));
        }

        let mut co_cons_set: BTreeSet<(String, String)> = BTreeSet::new();
        for cc in co_cons_raw {
            let ca = cc.as_array()?;
            if ca.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "co_landed_consumers entry expects 2 fields".into(),
                ));
            }
            let ct = (ca[0].as_text()?.to_owned(), ca[1].as_text()?.to_owned());
            if !declared.contains(&ct) || !co_cons_set.insert(ct) {
                return Err(CoreError::InvalidFrame(
                    "undeclared or duplicate co_landed_consumers target".into(),
                ));
            }
        }

        let empty_lg_map: BTreeMap<(String, String), CborValue> = BTreeMap::new();
        let co_map_lg = frame_landed_by_lg.get(lg_id).unwrap_or(&empty_lg_map);
        let actual_co: BTreeSet<(String, String)> = co_map_lg
            .keys()
            .filter(|(r, b)| {
                !(r == w_repo && b == branch) && declared.contains(&(r.clone(), b.clone()))
            })
            .cloned()
            .collect();

        if filter_repo.is_none() {
            if co_cons_set != actual_co {
                return Err(CoreError::InvalidFrame(
                    "co_landed_consumers disagrees with co-framed CommitLanding entries".into(),
                ));
            }
            for (cr_repo, cr_branch, cr_rid, cr_nonce) in &parsed_cons_rids {
                let cr_rec = self
                    .receipts
                    .get(&(cr_repo.clone(), cr_rid.clone()))
                    .ok_or_else(|| {
                        CoreError::InvalidFrame(format!(
                            "unknown consumer_receipt_id for {cr_repo}:{cr_branch}"
                        ))
                    })?;
                let cr_alg = *self
                    .repo_hash_algs
                    .get(cr_repo)
                    .ok_or_else(|| CoreError::InvalidFrame("unknown consumer repo".into()))?;
                let want_up = compute_upstream_bind_commit(
                    w_repo, branch, rk_rev, rk_tree, cr_nonce, cr_alg,
                )?;
                let got_up = cr_rec
                    .payload_cbor
                    .as_ref()
                    .and_then(|v| v.as_array().ok())
                    .and_then(|a| a.get(22))
                    .and_then(|v| Digest::from_cbor(v).ok());
                if got_up.as_ref() != Some(&want_up) {
                    return Err(CoreError::InvalidFrame(format!(
                        "consumer_receipt_id for {cr_repo}:{cr_branch} lacks matching UpstreamBindCommit"
                    )));
                }
            }
        } else if co_cons_set.len() > withheld_count {
            return Err(CoreError::InvalidFrame(
                "co_landed_consumers exceeds withheld sibling slots in filtered frame".into(),
            ));
        }

        for c_ent in c_consumers {
            let ca = c_ent.as_array()?;
            let d_repo = ca[0].as_text()?;
            let d_branch = ca[1].as_text()?;
            let d_chks = ca[2].as_array()?;
            let d_mode = ca[3].as_u64()?;
            if d_mode != 0 {
                continue;
            }
            let mut unwaived: Vec<&str> = Vec::new();
            for dc in d_chks {
                let s = dc.as_text()?;
                if !waived_cons.contains(&(d_repo.to_owned(), d_branch.to_owned(), s.to_owned())) {
                    unwaived.push(s);
                }
            }
            if unwaived.is_empty() {
                continue;
            }
            let matching_cr: Vec<(&Digest, &[u8; 32])> = parsed_cons_rids
                .iter()
                .filter(|(r, b, _, _)| r == d_repo && b == d_branch)
                .map(|(_, _, rid, nonce)| (rid, nonce))
                .collect();

            if filter_repo.is_some() {
                let distinct_rids: BTreeSet<&Digest> =
                    matching_cr.iter().map(|(r, _)| *r).collect();
                let distinct_chks: BTreeSet<&str> = unwaived.iter().copied().collect();
                if distinct_rids.len() < distinct_chks.len() {
                    return Err(CoreError::InvalidFrame(format!(
                        "unsatisfied Required consumer checks for {d_repo}:{d_branch} in filtered bundle"
                    )));
                }
                continue;
            }

            let d_alg = *self
                .repo_hash_algs
                .get(d_repo)
                .ok_or_else(|| CoreError::InvalidFrame("unknown consumer repo".into()))?;
            let d_vis = pre_pack_keys.get(d_repo).cloned().unwrap_or_default();
            let d_live_red = self.live_redacted_by_repo.get(d_repo);
            let (d_target_tree, d_pol_d, d_base_rev) = if co_cons_set
                .contains(&(d_repo.to_owned(), d_branch.to_owned()))
            {
                let d_co_win = co_map_lg[&(d_repo.to_owned(), d_branch.to_owned())].as_array()?;
                let co_items = d_co_win[5].as_array()?;
                let t_tree = Digest::from_cbor(&co_items[co_items.len() - 1].as_array()?[4])?;
                let p_dig = Digest::from_cbor(&d_co_win[4])?;
                let b_rev = if d_co_win[2].is_null() {
                    None
                } else {
                    Some(Digest::from_cbor(&d_co_win[2])?)
                };
                (t_tree, Some(p_dig), b_rev)
            } else {
                let d_tip = self
                    .branch_tips
                    .get(&(d_repo.to_owned(), d_branch.to_owned()))
                    .ok_or_else(|| {
                        CoreError::InvalidFrame(format!(
                            "Required consumer {d_repo}:{d_branch} has no landed BranchTip"
                        ))
                    })?;
                let d_tip_rec = &self.revisions[&(d_repo.to_owned(), d_tip.clone())];
                let p_dig = self
                    .branch_policies
                    .get(&(d_repo.to_owned(), d_branch.to_owned()))
                    .cloned();
                (
                    d_tip_rec.tree_id.clone(),
                    p_dig,
                    d_tip_rec.base_revision.clone(),
                )
            };

            let d_bp_dig = bootstrap_policy_digest(d_alg);
            let d_pol_obj = match d_pol_d.as_ref() {
                None => bootstrap_policy_obj(),
                Some(pd) if pd == &d_bp_dig => bootstrap_policy_obj(),
                Some(pd) => {
                    let raw = resolve_member_checked(
                        store,
                        d_live_red,
                        d_repo,
                        d_alg,
                        pd,
                        MemberKind::PolicyConfig,
                        ord,
                        &d_vis,
                        false,
                        false,
                    )?
                    .ok_or_else(|| {
                        CoreError::InvalidPack("missing consumer PolicyConfig".into())
                    })?;
                    cbor_decode(&raw)?
                }
            };
            let d_pol_arr = d_pol_obj.as_array()?;
            let d_pchecks = cbor_text_map(&d_pol_arr[5])?;
            let d_bmap = cbor_text_map(&d_pol_arr[7])?;
            let d_min_assur = match d_bmap.get(d_branch) {
                Some(b) => u8::try_from(b.as_array()?[4].as_u64()?).unwrap_or(0),
                None => 0,
            };
            let d_cl = verify_tree_closure(
                store,
                d_live_red,
                d_repo,
                d_alg,
                &d_target_tree,
                ord,
                &d_vis,
                true,
                false,
            )?;
            let db_inf = d_base_rev
                .as_ref()
                .and_then(|br| self.revisions.get(&(d_repo.to_owned(), br.clone())));
            let db_tree = db_inf.map(|r| &r.tree_id);
            let db_flat = db_inf.map(|r| &r.flat_files);
            let db_dirs = db_inf.map_or(1, |r| r.total_dirs);

            for d_chk in unwaived {
                let pol_chk = d_pchecks.get(d_chk).ok_or_else(|| {
                    CoreError::InvalidFrame(format!(
                        "Required consumer check {d_chk:?} missing from {d_repo} PolicyConfig"
                    ))
                })?;
                let mut ok = false;
                for &(cr_rid, cr_nonce) in &matching_cr {
                    let Some(rec) = self.receipts.get(&(d_repo.to_owned(), cr_rid.clone())) else {
                        continue;
                    };
                    let want_up = compute_upstream_bind_commit(
                        w_repo, branch, rk_rev, rk_tree, cr_nonce, d_alg,
                    )?;
                    let ctx = CheckEvalCtx {
                        repo_id: d_repo,
                        repo_alg: d_alg,
                        base_tree: db_tree,
                        base_flat: db_flat,
                        base_dirs: db_dirs,
                        cand_tree: &d_target_tree,
                        cand_flat: &d_cl.flat_files,
                        cand_dirs: d_cl.total_dirs,
                        check_id: d_chk,
                        pol_chk,
                        rec_entry: rec,
                        now_ms: h_clock,
                        expected_upstream_binding: Some(&want_up),
                        min_assurance: d_min_assur,
                        ord,
                        vis_pks: &d_vis,
                    };
                    if check_satisfied_11(self, store, &ctx)? {
                        ok = true;
                        break;
                    }
                }
                if !ok {
                    return Err(CoreError::InvalidFrame(format!(
                        "unsatisfied Required consumer check {d_repo}:{d_chk}"
                    )));
                }
            }
        }
        Ok(())
    }
}

fn cbor_role_set(val: &CborValue) -> Result<BTreeSet<u8>> {
    let mut out = BTreeSet::new();
    for v in val.as_array()? {
        let r = u8::try_from(v.as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid RoleId".into()))?;
        out.insert(r);
    }
    Ok(out)
}
