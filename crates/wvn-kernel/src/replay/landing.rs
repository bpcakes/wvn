//! MergeTrain queue transition (`tag = 16`) and per-repo `CommitLanding` (`tag = 17`) handlers.

use wvn_core::bounds::PositiveSqlInt;
use wvn_core::cbor::CborValue;
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, QueueAdmissionId, validate_segment_id, validate_slash_id};

use crate::auth::{OperationKind, VerifiedCallerAuth, operation_permission, verify_caller_auth};
use crate::content::MemberStore;
use crate::train::{
    CoLandGroupSpec, CommitLandingItem, EnqueueParams, EnqueuedBy, RepoCommitLanding,
};

use super::JournalReplayState;
use super::footprint_eval::caller_auth_reads;
use super::undo::{UndoLog, UndoOp};

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_queue_transition(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        _ord: u64,
        h_clock: u64,
        h_node: &str,
        _filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 16, body, actor, idem_k, &body[4])?;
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
        self.record_presented_tokens(undo, &auth);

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
                undo.snapshot_train_queue_slot(self, repo, br, chg);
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
                undo.snapshot_train_queue_slot(self, repo, br, chg);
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
    pub(super) fn validate_and_stage_commit_landing(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
        let c_pol_dig = Digest::from_cbor(&win[4])?;
        let actor = body[2].as_text()?;
        let sponsor = body[3].as_text()?;
        let idem_k = body[4].as_text()?;
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 17, body, actor, idem_k, &body[5])?;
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
        self.record_presented_tokens(undo, &auth);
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
            let _ = self.verify_signed_approval(
                undo,
                &it[1],
                repo,
                chg,
                Some(branch),
                h_clock,
                verifier,
            )?;
            items.push(CommitLandingItem {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                landed_at_ms,
            });
        }

        // Update branch_policies & RetractRecord taint tracking.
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
        ))
    }
}
