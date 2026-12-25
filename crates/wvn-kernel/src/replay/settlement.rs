//! Stateful job dispatch (`tag = 13`), settlement/receipt recording (`tag = 14`), and scope
//! qualification (`tag = 15`) replay handlers.

use std::collections::BTreeSet;

use wvn_core::bounds::{BoundedSqlInt, PositiveSqlInt};
use wvn_core::cbor::{CborValue, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{validate_scoped_id, validate_segment_id, validate_slash_id};

use crate::auth::{OperationKind, operation_permission, verify_caller_auth};
use crate::content::MemberStore;
use crate::footprint::FootprintKey;

use super::footprint_eval::runner_evidence_reads;
use super::undo::{UndoLog, UndoOp};
use super::{JournalReplayState, ReplayDispatchedJob, ReplayReceipt, ReplaySettlement};

pub(super) struct ParsedJobOrigin {
    pub(super) repo_id: String,
    pub(super) job_kind: u8,
    pub(super) job_key: String,
    pub(super) attempt_id: u64,
    pub(super) runner_id: String,
    pub(super) runner_key_id: Digest,
    pub(super) request_hash: Digest,
    pub(super) writer_epoch: u64,
}

impl JournalReplayState {
    pub(super) fn apply_dispatch_job(
        &mut self,
        undo: &mut UndoLog,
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
                .entry((repo.to_owned(), ext_bytes.clone()))
                .or_default()
                .push((origin.job_kind, origin.job_key, origin.attempt_id));
            undo.push(UndoOp::ExternalOpAttemptsPop(repo.to_owned(), ext_bytes));
        }
        let prev_dj = self.dispatched_jobs.insert(
            jkey.clone(),
            ReplayDispatchedJob {
                ordinal: ord,
                clock_ms: h_clock,
                runner_id: origin.runner_id,
                runner_key_id: origin.runner_key_id,
                request_hash: origin.request_hash,
                origin_cbor: body[0].clone(),
                lease_inputs_cbor: lease_inputs.to_vec(),
                external_op_id: ext_op_id,
                terminal_kind: None,
            },
        );
        undo.push(UndoOp::DispatchedJob(jkey, prev_dj));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_record_settlement(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        _h_clock: u64,
        _filter_repo: Option<&str>,
        _verifier: &dyn PqcVerifier,
        _members: Option<&dyn MemberStore>,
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
        undo.push(UndoOp::SettledAttempt(jkey.clone(), false));
        if let Some(dj) = self.dispatched_jobs.get_mut(&jkey) {
            undo.push(UndoOp::DispatchedJob(jkey.clone(), Some(dj.clone())));
            dj.terminal_kind = Some(tkind);
        }
        for pm in added {
            self.register_added_pack(undo, repo, pm, h_ep)?;
        }
        if let Some(ref receipt_id) = rid {
            let ek = (repo.to_owned(), receipt_id.clone());
            let prev_es = self.evidence_signers.insert(
                ek.clone(),
                (origin.runner_id.clone(), origin.runner_key_id.clone()),
            );
            undo.push(UndoOp::EvidenceSigner(ek.clone(), prev_es));
            let prev_r = self.receipts.insert(
                ek.clone(),
                ReplayReceipt {
                    ordinal: ord,
                    runner_id: origin.runner_id.clone(),
                    runner_key_id: origin.runner_key_id.clone(),
                    job_kind: origin.job_kind,
                    job_key: origin.job_key.clone(),
                    settlement_id: sid.clone(),
                    payload_cbor: None,
                    check_spec_cbor: None,
                    artifact_blob_ids: BTreeSet::new(),
                },
            );
            undo.push(UndoOp::Receipt(ek, prev_r));
        }
        let sk = (repo.to_owned(), sid);
        let prev_es = self.evidence_signers.insert(
            sk.clone(),
            (origin.runner_id.clone(), origin.runner_key_id.clone()),
        );
        undo.push(UndoOp::EvidenceSigner(sk.clone(), prev_es));
        let prev_s = self.settlements.insert(
            sk.clone(),
            ReplaySettlement {
                ordinal: ord,
                runner_id: origin.runner_id,
                runner_key_id: origin.runner_key_id,
                job_kind: origin.job_kind,
                job_key: origin.job_key,
                terminal_kind: tkind,
                receipt_id: rid,
                payload_cbor: None,
                check_spec_cbor: None,
                diag_text: None,
            },
        );
        undo.push(UndoOp::Settlement(sk, prev_s));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_qualify_scope(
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
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 15, body, actor, idem_k, &body[15])?;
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
        self.record_presented_tokens(undo, &auth);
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
            let prev_fp = self.scope_qual_footprints.insert(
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
            undo.push(UndoOp::ScopeQualFootprint(qkey.clone(), prev_fp));
            let taint_now = self.repo_taint_epoch.get(repo).copied().unwrap_or(0);
            let prev_sq = self.scope_quals.insert(qkey.clone(), taint_now);
            undo.push(UndoOp::ScopeQual(qkey, prev_sq));
        }
        Ok(())
    }
}

pub(super) fn parse_job_origin_key(v: &CborValue) -> Result<ParsedJobOrigin> {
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

pub(super) fn validate_queue_target(v: &CborValue, expected_repo: &str) -> Result<()> {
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

pub(super) fn validate_job_lease_inputs(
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
