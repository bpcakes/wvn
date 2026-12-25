//! Signed approval verification and `ApproveRevision` (`tag = 12`) replay handler,
//! including full Pass 2 approval freshness, cumulative self-approval prohibition,
//! expired-token prior-log carry-over, and branch policy validation (`PS-MUT-LAND-01`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, PqcVerifier, Signature, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{CapabilityVerb, validate_segment_id, validate_slash_id};

use crate::auth::{ROLE_PERMS_APPROVE_LOG, verify_token_chain};
use crate::content::MemberStore;
use crate::policy::{bootstrap_policy_digest, cbor_text_map, effective_policy_from_tree};
use crate::train::ChangeStatus;

use super::JournalReplayState;
use super::undo::{UndoLog, UndoOp};

/// Verified fields extracted from a `SignedApproval`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct VerifiedApproval {
    pub(super) approver_actor: String,
    pub(super) approver_sponsor: String,
    pub(super) approver_sponsor_kind: u8,
    pub(super) approver_thread: String,
    pub(super) target_branch: String,
    pub(super) approved_rev: Digest,
    pub(super) approved_tree: Digest,
    pub(super) approved_base_tree: Option<Digest>,
    pub(super) approved_at_ms: u64,
}

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_signed_approval(
        &mut self,
        undo: &mut UndoLog,
        s_app: &CborValue,
        expected_repo: &str,
        expected_chg: &str,
        expected_branch: Option<&str>,
        frame_clock_ms: u64,
        is_landing: bool,
        filter_repo: Option<&str>,
        has_members: bool,
        verifier: &dyn PqcVerifier,
    ) -> Result<VerifiedApproval> {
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
        let atree = Digest::from_cbor(&app[5])?;
        let abase_tree = if app[6].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&app[6])?)
        };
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
        let athread = app[10].as_text()?;
        validate_segment_id(athread)?;
        let aat_ms = app[11].as_u64()?;
        if expected_branch.is_some_and(|b| b != abranch) {
            return Err(CoreError::protocol(
                "ERR_APPROVAL_BRANCH_MISMATCH",
                format!("ApprovalRecord.target_branch {abranch:?} disagrees with target branch"),
            ));
        }
        if arepo != expected_repo
            || achg != expected_chg
            || self.identity.revoked_principals.contains(asponsor)
            || !(1..=frame_clock_ms).contains(&aat_ms)
            || self.identity.principal_kind.get(asponsor).copied() != Some(asp_kind)
        {
            return Err(CoreError::InvalidSignature(
                "ApprovalRecord repo/change/sponsor/timestamp violation".into(),
            ));
        }
        if auth.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "ApprovalAuth must have 2 fields".into(),
            ));
        }

        let mut signing_keys_used: BTreeSet<Digest> = BTreeSet::new();
        let mut chain_tids_used: BTreeSet<[u8; 16]> = BTreeSet::new();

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
                signing_keys_used.insert(kid);
            }
            1 => {
                let pair = auth[1].as_array()?;
                if pair.len() != 2 {
                    return Err(CoreError::InvalidSignature(
                        "ApprovalAuth::Delegated expects [token_chain, opened_rules]".into(),
                    ));
                }
                let tchain = pair[0].as_array()?;
                let repo_alg = self.repo_hash_algs[arepo];
                let repo_seed = self.repo_seeds[arepo];
                let verified = verify_token_chain(
                    &self.identity,
                    tchain,
                    pair[1].as_array()?,
                    arepo,
                    &repo_seed,
                    repo_alg,
                    aat_ms,
                    Some(CapabilityVerb::Approve),
                    verifier,
                )?;

                // Check token liveness at `frame_clock_ms`.
                let mut currently_live = true;
                for st_chk in tchain {
                    let st_arr = st_chk.as_array()?;
                    let cl_val = cbor_decode(st_arr[0].as_bytes()?)?;
                    let cl_arr = cl_val.as_array()?;
                    let nb = cl_arr[12].as_u64()?;
                    let exp = cl_arr[13].as_u64()?;
                    if !(nb <= frame_clock_ms && frame_clock_ms < exp) {
                        currently_live = false;
                        break;
                    }
                }
                if !is_landing {
                    if !currently_live {
                        return Err(CoreError::InvalidSignature(
                            "delegated SignedApproval token expired before ApproveRevision frame"
                                .into(),
                        ));
                    }
                } else if !currently_live && filter_repo.is_none_or(|f| f == arepo) {
                    let cleared_ord = self
                        .train
                        .changes
                        .get(&(arepo.to_owned(), achg.to_owned()))
                        .and_then(|c| c.approvals_cleared_ordinal);
                    let env_key = (
                        arepo.to_owned(),
                        achg.to_owned(),
                        abranch.to_owned(),
                        cbor_encode(s_app)?,
                    );
                    let prior_log = self.logged_approval_envelopes.get(&env_key).copied();
                    let ok_prior = match (prior_log, cleared_ord) {
                        (Some((p_ord, _)), Some(c_ord)) => p_ord > c_ord,
                        (Some(_), None) => true,
                        (None, _) => false,
                    };
                    if !ok_prior {
                        return Err(CoreError::protocol(
                            "ERR_EXPIRED_TOKEN_APPROVAL",
                            "delegated approval token expired without prior logged ApproveRevision",
                        ));
                    }
                }

                let (_, holder_vk) = verified.leaf_holder.as_ref().ok_or_else(|| {
                    CoreError::InvalidSignature(
                        "delegated SignedApproval leaf token missing holder_key".into(),
                    )
                })?;
                if verified.actor_id != aactor
                    || verified.sponsor_id != asponsor
                    || verified.thread_id != athread
                {
                    return Err(CoreError::InvalidSignature(
                        "delegated SignedApproval actor/sponsor/thread mismatch".into(),
                    ));
                }
                verifier.verify(holder_vk, domains::APPROVAL, app_cbor, &sig)?;
                signing_keys_used.extend(verified.chain_holder_keys);
                chain_tids_used.extend(verified.chain_token_ids);
                for (tid, bytes) in verified.presented_tokens {
                    let prev = self.identity.seen_presented_tokens.insert(tid, bytes);
                    undo.push(UndoOp::PresentedToken(tid, prev));
                }
            }
            v => {
                return Err(CoreError::InvalidSignature(format!(
                    "unknown ApprovalAuth variant {v}"
                )));
            }
        }

        if filter_repo.is_none_or(|f| f == arepo) {
            let app_rev_info = self
                .revisions
                .get(&(arepo.to_owned(), arev.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("ApprovalRecord.approved_rev unknown".into())
                })?;
            if app_rev_info.change_id != achg {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord.approved_rev belongs to a different Change".into(),
                ));
            }
            if has_members && aat_ms < app_rev_info.created_at_ms {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord.approved_at_ms precedes approved_rev.created_at_ms".into(),
                ));
            }
            if atree != app_rev_info.tree_id {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord.approved_tree disagrees with approved_rev".into(),
                ));
            }
            if has_members && abase_tree != app_rev_info.base_tree {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord.approved_base_tree disagrees with approved_rev".into(),
                ));
            }
            let chg_info = self
                .train
                .changes
                .get(&(arepo.to_owned(), achg.to_owned()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame("ApprovalRecord references unknown Change".into())
                })?;
            if chg_info.landed_revs.contains(&arev) || aat_ms <= chg_info.last_landed_ms {
                return Err(CoreError::InvalidFrame(
                    "ApprovalRecord covers an already-landed Revision or pre-landing timestamp"
                        .into(),
                ));
            }
            if aat_ms <= chg_info.approvals_cleared_ms {
                return Err(CoreError::protocol(
                    "ERR_APPROVAL_WITHDRAWN",
                    "SignedApproval predates ChangeLifecycle::WithdrawApprovals",
                ));
            }
            if let Some(authors) = self
                .change_authors
                .get(&(arepo.to_owned(), achg.to_owned()))
            {
                if authors.all_actors.contains(aactor)
                    || authors.all_threads.contains(athread)
                    || signing_keys_used
                        .iter()
                        .any(|k| authors.all_author_keys.contains(k))
                    || chain_tids_used
                        .iter()
                        .any(|t| authors.all_token_ids.contains(t))
                {
                    return Err(CoreError::InvalidSignature(
                        "self-approval forbidden across cumulative Change actors, threads, keys, and token lineage"
                            .into(),
                    ));
                }
            }
        }

        Ok(VerifiedApproval {
            approver_actor: aactor.to_owned(),
            approver_sponsor: asponsor.to_owned(),
            approver_sponsor_kind: asp_kind,
            approver_thread: athread.to_owned(),
            target_branch: abranch.to_owned(),
            approved_rev: arev,
            approved_tree: atree,
            approved_base_tree: abase_tree,
            approved_at_ms: aat_ms,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_approve_revision(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        filter_repo: Option<&str>,
        pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("ApproveRevision requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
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
        let vapp = self.verify_signed_approval(
            undo,
            &body[0],
            repo,
            &chg,
            Some(&branch),
            h_clock,
            false,
            filter_repo,
            members.is_some(),
            verifier,
        )?;
        self.check_idem_and_req_hash(
            undo,
            Some(repo),
            12,
            body,
            &vapp.approver_actor,
            idem_k,
            &body[2],
        )?;
        if !self
            .identity
            .has_any_role(Some(repo), &vapp.approver_sponsor, ROLE_PERMS_APPROVE_LOG)
        {
            return Err(CoreError::InvalidSignature(
                "approver sponsor lacks approver role".into(),
            ));
        }

        if filter_repo.is_none_or(|f| f == repo) {
            if let Some(store) = members {
                let ap_rev_rec = self
                    .revisions
                    .get(&(repo.to_owned(), vapp.approved_rev.clone()))
                    .ok_or_else(|| {
                        CoreError::InvalidFrame(
                            "ApproveRevision references unknown RevisionId".into(),
                        )
                    })?;
                let vis_pks = pre_pack_keys.get(repo).cloned().unwrap_or_default();
                let live_red = self.live_redacted_by_repo.get(repo);
                if let Some((pol_dig, pol_obj)) = effective_policy_from_tree(
                    store,
                    live_red,
                    repo,
                    repo_alg,
                    &ap_rev_rec.flat_files,
                    &ap_rev_rec.file_bytes,
                    ord,
                    &vis_pks,
                    true,
                    false,
                )? {
                    if pol_dig != bootstrap_policy_digest(repo_alg) {
                        let br_map = cbor_text_map(&pol_obj.as_array()?[7])?;
                        if !br_map.contains_key(&vapp.target_branch) {
                            return Err(CoreError::protocol(
                                "ERR_UNCONFIGURED_BRANCH",
                                format!(
                                    "ApprovalRecord.target_branch {:?} missing from PolicyConfig.branches",
                                    vapp.target_branch
                                ),
                            ));
                        }
                    }
                }
            }

            let env_key = (
                repo.to_owned(),
                chg.clone(),
                vapp.target_branch.clone(),
                cbor_encode(&body[0])?,
            );
            let prev_env = self
                .logged_approval_envelopes
                .insert(env_key.clone(), (ord, h_clock));
            undo.push(UndoOp::LoggedApprovalEnvelope(env_key, prev_env));

            undo.snapshot_train_change(self, repo, &chg);
            if let Some(ch) = self.train.changes.get_mut(&(repo.to_owned(), chg)) {
                ch.logged_approvals.insert(vapp.approved_rev, ord);
                if ch.status == ChangeStatus::Ready && ch.has_live_approval_for_sole_head() {
                    ch.status = ChangeStatus::Approved;
                }
            }
        }
        Ok(())
    }
}
