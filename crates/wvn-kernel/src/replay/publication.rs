//! Revision publication (`tag = 10`) and Change lifecycle (`tag = 11`) handlers.

use wvn_core::cbor::CborValue;
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{CapabilityVerb, validate_segment_id};

use crate::auth::{
    OperationKind, VerifiedCallerAuth, leaf_token_has_verb, operation_permission,
    verify_caller_auth,
};
use crate::content::MemberStore;
use crate::train::{ChangeRecord, ChangeStatus};

use super::undo::{UndoLog, UndoOp};
use super::{JournalReplayState, ReplayRevision};

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_publish_revision(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 10, body, actor, idem_k, &body[11])?;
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
        self.record_presented_tokens(undo, &auth);

        for pm in added {
            self.register_added_pack(undo, repo, pm, h_ep)?;
        }
        undo.snapshot_train_change(self, repo, chg);
        self.train
            .on_publish_revision(repo, chg, &exp_heads, new_heads, new_st, is_writer_auto)?;
        if !is_writer_auto {
            self.queue_caller_reads
                .retain(|(r, _, c), _| !(r == repo && c == chg));
        }
        let rkey = (repo.to_owned(), rev_id.clone());
        let prev_rev = self.revisions.insert(
            rkey.clone(),
            ReplayRevision {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                base_revision: None,
                base_tree: None,
                parent_revisions: Vec::new(),
                tree_id,
                intent_id,
                description_blob: None,
                origin: 1,
                has_conflicts: false,
                total_dirs: 1,
                actor_id: actor.to_owned(),
                sponsor_id: sponsor.to_owned(),
                thread_id: String::new(),
                created_at_ms: h_clock,
                published_ordinal: ord,
            },
        );
        undo.push(UndoOp::Revision(rkey, prev_rev));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_change_lifecycle(
        &mut self,
        undo: &mut UndoLog,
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
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 11, body, actor, idem_k, &body[5])?;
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
        self.record_presented_tokens(undo, &auth);

        undo.snapshot_train_change(self, repo, chg);
        match action {
            0 => {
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
}

pub(super) fn parse_change_status(v: u64) -> Result<ChangeStatus> {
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
