//! Stateful job dispatch (`tag = 13`), settlement/receipt recording (`tag = 14`), and scope
//! qualification (`tag = 15`) replay handlers, including full Pass 2 `PS-MUT-CHK-01` verification.

use std::collections::BTreeSet;

use wvn_cas::MemberKind;
use wvn_core::bounds::{BoundedSqlInt, MAX_RUNNER_CLOCK_SKEW_MS, PositiveSqlInt};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier, Signature, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{validate_scoped_id, validate_segment_id, validate_slash_id};
use wvn_core::unicode17::validate_repo_path;

use crate::auth::{OperationKind, operation_permission, verify_caller_auth};
use crate::content::{
    MemberStore, PackMemberSet, resolve_member_checked, resolve_whole_or_chunked_blob,
    validate_artifact_descriptor, validate_check_spec_obj, validate_env_fp_obj,
    validate_salted_env_map, validate_salted_text_blob, verify_blob_closure, verify_tree_closure,
};
use crate::footprint::FootprintKey;

use super::footprint_eval::runner_evidence_reads;
use super::undo::{UndoLog, UndoOp};
use super::{
    FramePackOverlay, JournalReplayState, ReplayDispatchedJob, ReplayReceipt, ReplaySettlement,
    ScopeQualRecord,
};

/// Maximum pack members referenced across one `Receipt`'s artifacts + log (`PS-WIRE-CHK-03`).
const MAX_ARTIFACT_MEMBERS: usize = 4_096;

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
        h_clock: u64,
        filter_repo: Option<&str>,
        frame_packs: &mut FramePackOverlay,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<()> {
        let repo = scope_repo.ok_or_else(|| {
            CoreError::InvalidFrame("RecordSettlement requires scope_repo".into())
        })?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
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
        if self.settled_attempts.contains(&jkey) {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement attempt already settled".into(),
            ));
        }

        let mut own_added = Vec::with_capacity(added.len());
        for pm in added {
            let reg = self.register_added_pack(
                undo,
                repo,
                pm,
                h_ep,
                ord,
                filter_repo,
                frame_packs,
                members,
            )?;
            own_added.push(reg.physical_key);
        }

        if filter_repo.is_some_and(|f| f != repo) {
            self.settled_attempts.insert(jkey.clone());
            undo.push(UndoOp::SettledAttempt(jkey, false));
            return Ok(());
        }

        if let Some(store) = members {
            return self.apply_record_settlement_full(
                undo,
                repo,
                repo_alg,
                sid,
                &body[1],
                origin,
                tkind,
                rid,
                &body[4],
                jkey,
                ord,
                h_clock,
                frame_packs,
                &own_added,
                verifier,
                store,
            );
        }

        // Pass 1 structural-only path (no `MemberStore`).
        self.settled_attempts.insert(jkey.clone());
        undo.push(UndoOp::SettledAttempt(jkey.clone(), false));
        if let Some(dj) = self.dispatched_jobs.get_mut(&jkey) {
            undo.push(UndoOp::DispatchedJob(jkey.clone(), Some(dj.clone())));
            dj.terminal_kind = Some(tkind);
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
    fn apply_record_settlement_full(
        &mut self,
        undo: &mut UndoLog,
        repo: &str,
        repo_alg: HashAlg,
        sid: Digest,
        origin_val: &CborValue,
        origin: ParsedJobOrigin,
        tkind: u8,
        rid: Option<Digest>,
        qtarget_val: &CborValue,
        jkey: (String, u8, String, u64),
        ord: u64,
        h_clock: u64,
        frame_packs: &FramePackOverlay,
        own_added: &[String],
        verifier: &dyn PqcVerifier,
        store: &dyn MemberStore,
    ) -> Result<()> {
        if origin.request_hash.alg() != repo_alg {
            return Err(CoreError::InvalidFrame(
                "RecordSettlement request_hash HashAlg mismatch".into(),
            ));
        }
        let vis_pks = &self.pre_frame_pack_cut(repo, frame_packs, own_added);
        let live_red = self.live_redacted_by_repo.get(repo);
        let runner_vk = self
            .identity
            .keys
            .get(&origin.runner_key_id)
            .ok_or_else(|| CoreError::InvalidSignature("missing runner VerifyingKey".into()))?;

        // 1. Resolve & verify SignedJobSettlement (kind = 8) PQC signature.
        let s_raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &sid,
            MemberKind::SignedJobSettlement,
            ord,
            vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing SignedJobSettlement member".into()))?;
        let s_outer_val = cbor_decode(&s_raw)?;
        let s_outer = s_outer_val.as_array()?;
        if s_outer.len() != 2 {
            return Err(CoreError::InvalidPack(
                "malformed SignedJobSettlement outer envelope".into(),
            ));
        }
        let s_pay_bytes = s_outer[0].as_bytes()?;
        let s_sig = Signature::from_cbor(&s_outer[1])?;
        verifier.verify(runner_vk, domains::SETTLEMENT, s_pay_bytes, &s_sig)?;

        let s_pay_val = cbor_decode(s_pay_bytes)?;
        let s_pay = s_pay_val.as_array()?;
        if s_pay.len() != 4 || s_pay[0].as_u64()? != 1 || &s_pay[1] != origin_val {
            return Err(CoreError::InvalidPack(
                "SignedJobSettlement version or origin disagrees with RecordSettlement".into(),
            ));
        }
        let outcome = s_pay[3].as_array()?;
        if outcome.len() != 2 || outcome[0].as_u64()? != u64::from(tkind) {
            return Err(CoreError::InvalidPack(
                "SignedJobSettlement outcome tag disagrees with terminal_kind".into(),
            ));
        }

        // 2. Validate JobLeaseInputs & request_hash & queue_target binding.
        let lease_inputs = s_pay[2].as_array()?;
        let ext_op = validate_job_lease_inputs(lease_inputs, repo, repo_alg)?;
        if origin.job_kind == 3 && ext_op.is_none() {
            return Err(CoreError::InvalidPack(
                "ExternalEffect RecordSettlement requires non-null external_op_id".into(),
            ));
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
        if want_jreq != origin.request_hash || qtarget_val != &lease_inputs[7] {
            return Err(CoreError::InvalidPack(
                "SignedJobSettlement lease_inputs/queue_target disagrees with origin.request_hash"
                    .into(),
            ));
        }

        let li_cand = Digest::from_cbor(&lease_inputs[0])?;
        let li_base = &lease_inputs[1];
        let li_sdig = Digest::from_cbor(&lease_inputs[3])?;
        let li_cspec_dig = Digest::from_cbor(&lease_inputs[4])?;
        let li_eff_strict = lease_inputs[5].as_bool()?;
        let li_taint = lease_inputs[6].as_u64()?;
        let li_qt = &lease_inputs[7];
        let li_upstream = &lease_inputs[9];

        // 3. Resolve & verify CheckSpec (kind = 11), ScopeManifest (kind = 10 + 14), and candidate tree closure.
        let cspec_raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &li_cspec_dig,
            MemberKind::CheckSpec,
            ord,
            vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing CheckSpec member".into()))?;
        let cspec_val = cbor_decode(&cspec_raw)?;
        validate_check_spec_obj(&cspec_val)?;
        let cspec = cspec_val.as_array()?;

        let sman_raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &li_sdig,
            MemberKind::ScopeManifest,
            ord,
            vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing ScopeManifest member".into()))?;
        let sman_val = cbor_decode(&sman_raw)?;
        let sman = sman_val.as_array()?;
        if sman.len() != 5 || sman[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack("malformed ScopeManifest".into()));
        }
        let sman_whole = sman[1].as_bool()?;
        let sman_pages = sman[2].as_array()?;
        let sman_entries = BoundedSqlInt::new(sman[3].as_u64()?)?.get();
        let sman_dirs = BoundedSqlInt::new(sman[4].as_u64()?)?.get();
        if !(1..=64).contains(&sman_pages.len()) {
            return Err(CoreError::InvalidPack(
                "ScopeManifest pages count out of 1..=64".into(),
            ));
        }
        let mut parsed_pages = Vec::with_capacity(sman_pages.len());
        for pd in sman_pages {
            parsed_pages.push(Digest::from_cbor(pd)?);
        }

        let cand_closure = verify_tree_closure(
            store, live_red, repo, repo_alg, &li_cand, ord, vis_pks, true, false,
        )?;
        if sman_whole {
            if parsed_pages.len() != 1
                || parsed_pages[0] != li_cand
                || sman_entries != cand_closure.flat_files.len() as u64
                || sman_dirs != cand_closure.total_dirs
            {
                return Err(CoreError::InvalidPack(
                    "whole-tree ScopeManifest must bind [candidate_tree, total_entries, total_dirs]"
                        .into(),
                ));
            }
        } else {
            for (pidx, pdig) in parsed_pages.iter().enumerate() {
                let pg_raw = resolve_member_checked(
                    store,
                    live_red,
                    repo,
                    repo_alg,
                    pdig,
                    MemberKind::ScopeManifestPage,
                    ord,
                    vis_pks,
                    false,
                    false,
                )?
                .ok_or_else(|| CoreError::InvalidPack("missing ScopeManifestPage member".into()))?;
                let pg_val = cbor_decode(&pg_raw)?;
                let pg = pg_val.as_array()?;
                if pg.len() != 4 || pg[0].as_u64()? != 1 || pg[1].as_u64()? != pidx as u64 {
                    return Err(CoreError::InvalidPack("malformed ScopeManifestPage".into()));
                }
            }
        }

        // 4. Enforce prior-frame DispatchStatefulJob correspondence (`PS-MUT-CHK-01`).
        let requires_dispatch = (origin.job_kind != 0)
            || !li_eff_strict
            || !cspec[3].as_bool()?
            || !cspec[6].as_bool()?;
        let disp_clock_ms = if let Some(dj) = self.dispatched_jobs.get(&jkey) {
            if dj.terminal_kind.is_some()
                || dj.ordinal >= ord
                || &dj.origin_cbor != origin_val
                || dj.lease_inputs_cbor != lease_inputs
            {
                return Err(CoreError::InvalidFrame(
                    "RecordSettlement disagrees with prior DispatchStatefulJob inputs or already settled"
                        .into(),
                ));
            }
            Some(dj.clock_ms)
        } else if requires_dispatch {
            return Err(CoreError::InvalidFrame(
                "non-strict or stateful job settled without prior-frame DispatchStatefulJob".into(),
            ));
        } else {
            None
        };

        // 5. Validate per-terminal_kind outcome payload & referenced pack closures.
        let mut verified_receipt: Option<(CborValue, BTreeSet<Vec<u8>>)> = None;
        let mut diag_text: Option<String> = None;

        match tkind {
            0 => {
                let receipt_id = rid.as_ref().expect("tkind == 0 implies rid.is_some()");
                let r_raw = resolve_member_checked(
                    store,
                    live_red,
                    repo,
                    repo_alg,
                    receipt_id,
                    MemberKind::SignedReceipt,
                    ord,
                    vis_pks,
                    false,
                    false,
                )?
                .ok_or_else(|| CoreError::InvalidPack("missing SignedReceipt member".into()))?;
                let r_outer_val = cbor_decode(&r_raw)?;
                let r_outer = r_outer_val.as_array()?;
                if r_outer.len() != 2 {
                    return Err(CoreError::InvalidPack(
                        "malformed SignedReceipt outer envelope".into(),
                    ));
                }
                let r_pay_bytes = r_outer[0].as_bytes()?;
                let r_sig = Signature::from_cbor(&r_outer[1])?;
                if r_outer_val != outcome[1]
                    || &domain_digest(repo_alg, domains::RECEIPT, r_pay_bytes) != receipt_id
                {
                    return Err(CoreError::InvalidPack(
                        "SignedReceipt bytes/digest mismatch between settlement and .widx".into(),
                    ));
                }
                verifier.verify(runner_vk, domains::RECEIPT, r_pay_bytes, &r_sig)?;

                let r_pay_val = cbor_decode(r_pay_bytes)?;
                let r_pay = r_pay_val.as_array()?;
                if r_pay.len() != 23 || r_pay[0].as_u64()? != 1 {
                    return Err(CoreError::InvalidPack(
                        "ReceiptPayload must be 23-field v1 array".into(),
                    ));
                }
                let (r_plat, r_assur) = self
                    .identity
                    .runner_info
                    .get(&origin.runner_id)
                    .ok_or_else(|| CoreError::InvalidSignature("missing runner_info".into()))?;
                let rp_rk = Digest::from_cbor(&r_pay[2])?;
                let rp_chk = r_pay[3].as_text()?;
                validate_scoped_id(rp_chk)?;
                let rp_cspec = Digest::from_cbor(&r_pay[4])?;
                let rp_assur = u8::try_from(r_pay[5].as_u64()?).map_err(|_| {
                    CoreError::InvalidPack("invalid ReceiptPayload.assurance".into())
                })?;
                let rp_plat = r_pay[6].as_text()?;
                validate_segment_id(rp_plat)?;
                validate_segment_id(r_pay[7].as_text()?)?;
                let rp_cand = Digest::from_cbor(&r_pay[8])?;
                let rp_sdig = Digest::from_cbor(&r_pay[9])?;
                if !r_pay[10].is_null() {
                    let _ = Digest::from_cbor(&r_pay[10])?;
                }
                let rp_strict = r_pay[11].as_bool()?;
                let rp_taint = BoundedSqlInt::new(r_pay[12].as_u64()?)?.get();
                let rp_efp = Digest::from_cbor(&r_pay[13])?;
                let rp_exit = r_pay[14].as_u64()?;
                let rp_clean = r_pay[15].as_bool()?;
                let rp_comp = r_pay[16].as_bool()?;
                let rp_tests = r_pay[17].as_u64()?;
                if rp_tests > u64::from(u32::MAX) {
                    return Err(CoreError::InvalidPack(
                        "ReceiptPayload.discovered_tests exceeds u32::MAX".into(),
                    ));
                }
                let rp_arts = r_pay[18].as_map()?;
                let rp_log = if r_pay[19].is_null() {
                    None
                } else {
                    Some(Digest::from_cbor(&r_pay[19])?)
                };
                let rp_started = BoundedSqlInt::new(r_pay[20].as_u64()?)?.get();
                let rp_settled = BoundedSqlInt::new(r_pay[21].as_u64()?)?.get();
                if !r_pay[22].is_null() {
                    let _ = Digest::from_cbor(&r_pay[22])?;
                }
                if r_pay[1].as_text()? != repo
                    || rp_rk != origin.runner_key_id
                    || rp_chk != origin.job_key
                    || rp_plat != r_plat
                    || rp_assur != *r_assur
                    || rp_cspec != li_cspec_dig
                    || rp_cand != li_cand
                    || rp_sdig != li_sdig
                    || rp_strict != li_eff_strict
                    || rp_taint != li_taint
                    || rp_exit != 0
                    || !rp_clean
                    || !rp_comp
                    || rp_started > rp_settled
                    || rp_settled > h_clock.saturating_add(MAX_RUNNER_CLOCK_SKEW_MS)
                    || &r_pay[22] != li_upstream
                {
                    return Err(CoreError::InvalidPack(
                        "ReceiptPayload fields/timestamps/lease-binding invalid".into(),
                    ));
                }
                if let Some(dc) = disp_clock_ms {
                    if rp_started < dc {
                        return Err(CoreError::InvalidPack(
                            "ReceiptPayload started_ms precedes DispatchStatefulJob".into(),
                        ));
                    }
                }

                // Resolve & validate EnvFingerprint (kind = 12) + optional SaltedEnvMap (kind = 3).
                let efp_raw = resolve_member_checked(
                    store,
                    live_red,
                    repo,
                    repo_alg,
                    &rp_efp,
                    MemberKind::EnvFingerprint,
                    ord,
                    vis_pks,
                    false,
                    false,
                )?
                .ok_or_else(|| CoreError::InvalidPack("missing EnvFingerprint member".into()))?;
                let env_val = cbor_decode(&efp_raw)?;
                validate_env_fp_obj(&env_val)?;
                let env_arr = env_val.as_array()?;
                if cspec[1].as_text()? != rp_chk || cspec[2] != env_arr[1] {
                    return Err(CoreError::InvalidPack(
                        "Receipt check_id / CheckSpec.command_argv / EnvFingerprint.expanded_argv mismatch"
                            .into(),
                    ));
                }
                if !env_arr[2].is_null() {
                    let eb_dig = Digest::from_cbor(&env_arr[2])?;
                    if let Some(eb_raw) = resolve_member_checked(
                        store,
                        live_red,
                        repo,
                        repo_alg,
                        &eb_dig,
                        MemberKind::WholeBlob,
                        ord,
                        vis_pks,
                        true,
                        false,
                    )? {
                        let eb_val = cbor_decode(&eb_raw)?;
                        let _ = validate_salted_env_map(&eb_val)?;
                    }
                }

                // Verify artifact & log blob closures and enforce MAX_ARTIFACT_MEMBERS = 4,096.
                let mut art_members: PackMemberSet = BTreeSet::new();
                let mut art_blob_ids: BTreeSet<Vec<u8>> = BTreeSet::new();
                for (k_val, adesc) in rp_arts {
                    validate_repo_path(k_val.as_text()?)?;
                    validate_artifact_descriptor(adesc)?;
                    let aa = adesc.as_array()?;
                    if aa[0].as_u64()? == 0 {
                        let ab = aa[1].as_array()?;
                        let abid = Digest::from_cbor(&ab[0])?;
                        let arid = Digest::from_cbor(&ab[1])?;
                        let achk = ab[2].as_bool()?;
                        let asz = ab[3].as_u64()?;
                        let (m_used, _) = verify_blob_closure(
                            store, live_red, repo, repo_alg, &abid, &arid, achk, asz, ord, vis_pks,
                            true, false, false,
                        )?;
                        art_members.extend(m_used);
                        art_blob_ids.insert(abid.bytes().to_vec());
                    }
                }
                if let Some(ref log_dig) = rp_log {
                    let (log_m, log_b, _) = resolve_whole_or_chunked_blob(
                        store, live_red, repo, repo_alg, log_dig, ord, vis_pks, true, false,
                    )?;
                    art_members.extend(log_m);
                    art_blob_ids.extend(log_b);
                }
                if art_members.len() > MAX_ARTIFACT_MEMBERS {
                    return Err(CoreError::InvalidPack(
                        "Receipt exceeds MAX_ARTIFACT_MEMBERS = 4,096".into(),
                    ));
                }
                verified_receipt = Some((r_pay_val, art_blob_ids));
            }
            1 => {
                let f_pay = outcome[1].as_array()?;
                if f_pay.len() != 12 || f_pay[0].as_u64()? != 1 {
                    return Err(CoreError::InvalidPack(
                        "FailureReportPayload must be 12-field v1 array".into(),
                    ));
                }
                let fp_cand = Digest::from_cbor(&f_pay[1])?;
                if !f_pay[2].is_null() {
                    let _ = Digest::from_cbor(&f_pay[2])?;
                }
                let fp_cspec = Digest::from_cbor(&f_pay[3])?;
                let fp_sdig = Digest::from_cbor(&f_pay[4])?;
                if !f_pay[5].is_null() {
                    validate_queue_target(&f_pay[5], repo)?;
                }
                let fp_exit = f_pay[6].as_u64()?;
                if fp_exit == 0 || fp_exit > u64::from(u32::MAX) {
                    return Err(CoreError::InvalidPack(
                        "FailureReportPayload.exit_code out of 1..=u32::MAX".into(),
                    ));
                }
                let _ = f_pay[7].as_bool()?;
                let _ = f_pay[8].as_bool()?;
                if f_pay[9].as_u64()? > 1 {
                    return Err(CoreError::InvalidPack(
                        "FailureReportPayload.failure_class outside 0..=1".into(),
                    ));
                }
                if fp_cand != li_cand
                    || &f_pay[2] != li_base
                    || fp_cspec != li_cspec_dig
                    || fp_sdig != li_sdig
                    || &f_pay[5] != li_qt
                {
                    return Err(CoreError::InvalidPack(
                        "FailureReportPayload disagrees with SignedJobSettlement lease_inputs"
                            .into(),
                    ));
                }
                if !f_pay[10].is_null() {
                    let log_dig = Digest::from_cbor(&f_pay[10])?;
                    let _ = resolve_whole_or_chunked_blob(
                        store, live_red, repo, repo_alg, &log_dig, ord, vis_pks, true, false,
                    )?;
                }
                if !f_pay[11].is_null() {
                    let diag_dig = Digest::from_cbor(&f_pay[11])?;
                    if let Some(diag_raw) = resolve_member_checked(
                        store,
                        live_red,
                        repo,
                        repo_alg,
                        &diag_dig,
                        MemberKind::WholeBlob,
                        ord,
                        vis_pks,
                        true,
                        false,
                    )? {
                        let d_val = cbor_decode(&diag_raw)?;
                        diag_text = Some(validate_salted_text_blob(&d_val, 16_384)?);
                    }
                }
            }
            2 => {
                let c_pay = outcome[1].as_array()?;
                if c_pay.len() != 3 || c_pay[0].as_u64()? != 1 {
                    return Err(CoreError::InvalidPack(
                        "malformed Cancelled settlement payload".into(),
                    ));
                }
                let _ = c_pay[1].as_bool()?;
                let reason = c_pay[2].as_text()?;
                if reason.len() > 4096 {
                    return Err(CoreError::InvalidPack(
                        "Cancelled.reason exceeds 4096 UTF-8 bytes".into(),
                    ));
                }
            }
            3 => {
                let ns_pay = outcome[1].as_array()?;
                if ns_pay.len() != 3 || ns_pay[0].as_u64()? != 1 {
                    return Err(CoreError::InvalidPack(
                        "malformed NeverStarted settlement payload".into(),
                    ));
                }
                let ts = ns_pay[1].as_u64()?;
                let tomb = ns_pay[2].as_bool()?;
                if ts > h_clock.saturating_add(MAX_RUNNER_CLOCK_SKEW_MS) || !tomb {
                    return Err(CoreError::InvalidPack(
                        "NeverStarted settlement requires valid timestamp and tombstoned_in_local_ledger == true"
                            .into(),
                    ));
                }
            }
            _ => unreachable!(),
        }

        // 6. Commit state updates with UndoLog coverage.
        self.settled_attempts.insert(jkey.clone());
        undo.push(UndoOp::SettledAttempt(jkey.clone(), false));
        if let Some(dj) = self.dispatched_jobs.get_mut(&jkey) {
            undo.push(UndoOp::DispatchedJob(jkey.clone(), Some(dj.clone())));
            dj.terminal_kind = Some(tkind);
        }
        if let (Some(receipt_id), Some((r_pay_val, art_blob_ids))) = (&rid, verified_receipt) {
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
                    payload_cbor: Some(r_pay_val),
                    check_spec_cbor: Some(cspec_val.clone()),
                    artifact_blob_ids: art_blob_ids,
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
                payload_cbor: Some(s_pay_val),
                check_spec_cbor: Some(cspec_val),
                diag_text,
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
        members: Option<&dyn MemberStore>,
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

            // Full Pass 2 3-cut semantic verification (`PS-MUT-CHK-01`).
            if let Some(store) = members {
                let rs_pay = r_strict
                    .payload_cbor
                    .as_ref()
                    .and_then(|v| v.as_array().ok())
                    .ok_or_else(|| {
                        CoreError::InvalidFrame(
                            "QualifyScope strict receipt payload missing".into(),
                        )
                    })?;
                let rw_pay = r_whole
                    .payload_cbor
                    .as_ref()
                    .and_then(|v| v.as_array().ok())
                    .ok_or_else(|| {
                        CoreError::InvalidFrame("QualifyScope whole receipt payload missing".into())
                    })?;
                let sn_pay = s_neg
                    .payload_cbor
                    .as_ref()
                    .and_then(|v| v.as_array().ok())
                    .ok_or_else(|| {
                        CoreError::InvalidFrame(
                            "QualifyScope negative settlement payload missing".into(),
                        )
                    })?;

                let ttree_cbor = ttree.to_cbor();
                let cspec_cbor = cspec.to_cbor();
                let neg_tree_cbor = neg_tree.to_cbor();
                if rs_pay[3].as_text()? != chk
                    || rw_pay[3].as_text()? != chk
                    || sn_pay[1].as_array()?[2].as_text()? != chk
                    || !rs_pay[11].as_bool()?
                    || rw_pay[11].as_bool()?
                    || rs_pay[8] != ttree_cbor
                    || rw_pay[8] != ttree_cbor
                    || rs_pay[4] != cspec_cbor
                    || rw_pay[4] != cspec_cbor
                    || !sn_pay[2].as_array()?[5].as_bool()?
                {
                    return Err(CoreError::InvalidFrame(
                        "QualifyScope parity/negative-control check_id/strict_inputs/tree/cspec mismatch"
                            .into(),
                    ));
                }
                let neg_out = sn_pay[3].as_array()?;
                let neg_fp = neg_out[1].as_array()?;
                if neg_out[0].as_u64()? != 1
                    || neg_fp[1] != neg_tree_cbor
                    || neg_fp[3] != cspec_cbor
                {
                    return Err(CoreError::InvalidFrame(
                        "QualifyScope negative settlement tree/check_spec mismatch".into(),
                    ));
                }
                if neg_fp[11].is_null() {
                    return Err(CoreError::InvalidFrame(
                        "QualifyScope negative settlement missing diagnostic_blob".into(),
                    ));
                }
                let neg_diag_dig = Digest::from_cbor(&neg_fp[11])?;
                if let Some(ref dtxt) = s_neg.diag_text {
                    if !dtxt.contains(sub_str) {
                        return Err(CoreError::InvalidFrame(
                            "QualifyScope expected_diag_substring missing from diagnostic_blob"
                                .into(),
                        ));
                    }
                } else {
                    let red_ord = store.redacted_at_ordinal(repo, neg_diag_dig.bytes());
                    if !red_ord.is_some_and(|ro| ro > ord) {
                        return Err(CoreError::InvalidFrame(
                            "QualifyScope diagnostic_blob missing or already redacted at qualification cut"
                                .into(),
                        ));
                    }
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
            let signers_3 = vec![
                (r_strict.runner_key_id.clone(), r_strict.runner_id.clone()),
                (r_whole.runner_key_id.clone(), r_whole.runner_id.clone()),
                (s_neg.runner_key_id.clone(), s_neg.runner_id.clone()),
            ];
            let prev_sq = self.scope_quals.insert(
                qkey.clone(),
                ScopeQualRecord {
                    repo_taint_at_qual: taint_now,
                    signers: signers_3,
                },
            );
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
