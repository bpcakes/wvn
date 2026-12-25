//! Release lifecycle (`tag = 18`) and sequence / irreversible effect (`tag = 19`) handlers.

use wvn_core::bounds::PositiveSqlInt;
use wvn_core::cbor::CborValue;
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, validate_scoped_id, validate_segment_id, validate_slash_id};

use crate::auth::{OperationKind, operation_permission, verify_caller_auth};
use crate::content::MemberStore;

use super::undo::{UndoLog, UndoOp};
use super::{JournalReplayState, ReplayRelease};

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_release_lifecycle(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        _ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
                let rhash = self
                    .check_idem_and_req_hash(undo, Some(repo), 18, body, actor, idem_k, &sub[5])?;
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
                self.record_presented_tokens(undo, &auth);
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
                undo.push(UndoOp::SeenReleaseId(rel_id.as_str().to_owned(), false));
                let track = b[3].as_text()?;
                validate_segment_id(track)?;
                let rev_id = Digest::from_cbor(&b[4])?;
                let tree_id = Digest::from_cbor(&b[5])?;
                let pol_dig = Digest::from_cbor(&b[6])?;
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
                let init_status = if required_release_checks.is_empty() {
                    1
                } else {
                    0
                };
                let rkey = (repo.to_owned(), rel_id.as_str().to_owned());
                let prev = self.releases.insert(
                    rkey.clone(),
                    ReplayRelease {
                        release_id: rel_id,
                        track: track.to_owned(),
                        revision_id: rev_id,
                        tree_id,
                        policy_digest: pol_dig,
                        build_receipt_id: build_rid,
                        required_release_checks,
                        status: init_status,
                    },
                );
                undo.push(UndoOp::Release(rkey, prev));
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
                undo.push(UndoOp::Release(rkey.clone(), Some(rel)));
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

    pub(super) fn apply_sequence_event(
        &mut self,
        undo: &mut UndoLog,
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
                let rhash = self
                    .check_idem_and_req_hash(undo, Some(repo), 19, body, actor, idem_k, &sub[5])?;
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
                self.record_presented_tokens(undo, &auth);
                let skey = (repo.to_owned(), sname.to_owned());
                let prev = self.sequences.get(&skey).copied();
                if val != prev.unwrap_or(0) + 1 {
                    return Err(CoreError::InvalidFrame(format!(
                        "IssueSequence non-consecutive {val} after {}",
                        prev.unwrap_or(0)
                    )));
                }
                self.sequences.insert(skey.clone(), val);
                undo.push(UndoOp::Sequence(skey, prev));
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
                let ext_op = if sub[3].is_null() {
                    None
                } else {
                    let ext = Digest::from_cbor(&sub[3])?;
                    if ext.alg() != repo_alg {
                        return Err(CoreError::InvalidFrame(
                            "RecordIrreversibleEffect external_op_id HashAlg mismatch".into(),
                        ));
                    }
                    Some(ext)
                };
                let actor = sub[4].as_text()?;
                let sponsor = sub[5].as_text()?;
                let idem_k = sub[6].as_text()?;
                let rhash = self
                    .check_idem_and_req_hash(undo, Some(repo), 19, body, actor, idem_k, &sub[7])?;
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
                self.record_presented_tokens(undo, &auth);
                let ikey = (repo.to_owned(), scope_target, domain, skey.to_owned());
                if self.irreversible_states.contains_key(&ikey) {
                    return Err(CoreError::InvalidFrame(
                        "duplicate IrreversibleStateKey".into(),
                    ));
                }
                self.irreversible_states.insert(ikey.clone(), edig);
                undo.push(UndoOp::IrreversibleState(ikey, None));
                if let Some(ext) = ext_op {
                    let eb = ext.bytes().to_vec();
                    let existed = !self
                        .linked_external_ops_by_repo
                        .entry(repo.to_owned())
                        .or_default()
                        .insert(eb.clone());
                    undo.push(UndoOp::LinkedExternalOp(repo.to_owned(), eb, existed));
                }
            }
            v => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown SequenceEvent variant {v}"
                )));
            }
        }
        Ok(())
    }
}
