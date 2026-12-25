//! Signed approval verification and `ApproveRevision` (`tag = 12`) replay handler.

use wvn_core::cbor::{CborValue, decode as cbor_decode};
use wvn_core::crypto::{Digest, PqcVerifier, Signature, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{CapabilityVerb, validate_segment_id, validate_slash_id};

use crate::auth::{ROLE_PERMS_APPROVE_LOG, verify_token_chain};
use crate::content::MemberStore;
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
        verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
        let vapp =
            self.verify_signed_approval(undo, &body[0], repo, &chg, Some(&branch), h_clock, verifier)?;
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
        if !self
            .revisions
            .contains_key(&(repo.to_owned(), vapp.approved_rev.clone()))
        {
            return Err(CoreError::InvalidFrame(
                "ApproveRevision references unknown RevisionId".into(),
            ));
        }
        undo.snapshot_train_change(self, repo, &chg);
        if let Some(ch) = self.train.changes.get_mut(&(repo.to_owned(), chg)) {
            ch.logged_approvals.insert(vapp.approved_rev, ord);
            if ch.status == ChangeStatus::Ready && ch.has_live_approval_for_sole_head() {
                ch.status = ChangeStatus::Approved;
            }
        }
        Ok(())
    }
}
