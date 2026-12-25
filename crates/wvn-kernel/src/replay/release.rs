//! Release lifecycle (`tag = 18`) and sequence / irreversible effect (`tag = 19`) handlers,
//! including full Pass 2 `PublishRelease` and `PromoteOrFailRelease` verification via shared
//! 11-condition `CheckSatisfied`.

use wvn_cas::MemberKind;
use wvn_core::bounds::PositiveSqlInt;
use wvn_core::cbor::{CborValue, decode as cbor_decode};
use wvn_core::crypto::{Digest, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, validate_scoped_id, validate_segment_id, validate_slash_id};
use wvn_core::unicode17::validate_repo_path;

use crate::auth::{OperationKind, VerifiedCallerAuth, operation_permission, verify_caller_auth};
use crate::content::{
    MemberStore, compute_scope_digest_for_tree, resolve_member_checked,
    validate_artifact_descriptor, validate_provenance_record,
};
use crate::evidence::{CheckEvalCtx, check_satisfied_11};
use crate::policy::{
    bootstrap_policy_digest, bootstrap_policy_obj, cbor_text_map, effective_policy_from_tree,
};

use super::undo::{UndoLog, UndoOp};
use super::{FramePackOverlay, JournalReplayState, ReplayRelease};

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_release_lifecycle(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        frame_packs: &FramePackOverlay,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<()> {
        let repo = scope_repo.ok_or_else(|| {
            CoreError::InvalidFrame("ReleaseLifecycle requires scope_repo".into())
        })?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let bp_dig = bootstrap_policy_digest(repo_alg);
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
                if self.identity.revoked_principals.contains(sponsor) {
                    return Err(CoreError::InvalidSignature(
                        "PublishRelease sponsor revoked".into(),
                    ));
                }
                let idem_k = sub[4].as_text()?;
                let rhash = self.check_idem_and_req_hash(
                    undo,
                    Some(repo),
                    18,
                    body,
                    actor,
                    idem_k,
                    &sub[5],
                )?;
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
                let tok_thread = match &auth {
                    VerifiedCallerAuth::DelegatedToken(t) => Some(t.thread_id.clone()),
                    _ => None,
                };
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
                if self.seen_release_ids.contains(rel_id.as_str())
                    || self
                        .releases
                        .contains_key(&(repo.to_owned(), rel_id.as_str().to_owned()))
                {
                    return Err(CoreError::InvalidFrame("duplicate release_id".into()));
                }
                let track = b[3].as_text()?;
                validate_segment_id(track)?;
                let rev_id = Digest::from_cbor(&b[4])?;
                let tree_id = Digest::from_cbor(&b[5])?;
                let pol_dig = Digest::from_cbor(&b[6])?;
                let build_rid = Digest::from_cbor(&b[7])?;
                let befp = Digest::from_cbor(&b[8])?;
                for (vmk, vmv) in b[9].as_map()? {
                    validate_segment_id(vmk.as_text()?)?;
                    if vmv.as_text()?.len() > 4096 {
                        return Err(CoreError::InvalidFrame(
                            "ReleaseBundle.version_meta value exceeds 4096 B".into(),
                        ));
                    }
                }
                validate_provenance_record(
                    &b[10],
                    Some(actor),
                    Some(sponsor),
                    self.identity.principal_kind.get(sponsor).copied(),
                    tok_thread.as_deref(),
                )?;
                let barts_map = b[11].as_map()?;
                for (ak_p, ak_d) in barts_map {
                    validate_repo_path(ak_p.as_text()?)?;
                    validate_artifact_descriptor(ak_d)?;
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

                if filter_repo.is_none_or(|f| f == repo) {
                    if let Some(store) = members {
                        let vis_pks = self.pre_frame_pack_cut(repo, frame_packs, &[]);
                        let live_red = self.live_redacted_by_repo.get(repo);
                        let rev_r = self
                            .revisions
                            .get(&(repo.to_owned(), rev_id.clone()))
                            .ok_or_else(|| {
                                CoreError::InvalidFrame("PublishRelease revision unknown".into())
                            })?;
                        if rev_r.tree_id != tree_id {
                            return Err(CoreError::InvalidFrame(
                                "PublishRelease tree_id disagrees with revision".into(),
                            ));
                        }
                        let (tree_pol_dig, pol_obj) = effective_policy_from_tree(
                            store,
                            live_red,
                            repo,
                            repo_alg,
                            &rev_r.flat_files,
                            ord,
                            &vis_pks,
                            false,
                            false,
                        )?
                        .ok_or_else(|| {
                            CoreError::InvalidPack("PublishRelease missing Tree policy".into())
                        })?;
                        if pol_dig != tree_pol_dig {
                            return Err(CoreError::InvalidFrame(
                                "ReleaseBundle.policy_digest disagrees with released Tree policy"
                                    .into(),
                            ));
                        }
                        let pol_arr = pol_obj.as_array()?;
                        let tracks_map = cbor_text_map(&pol_arr[8])?;
                        let pchecks_map = cbor_text_map(&pol_arr[5])?;
                        let tr_entry = tracks_map.get(track).ok_or_else(|| {
                            CoreError::InvalidFrame(
                                "PublishRelease unknown release track in PolicyConfig".into(),
                            )
                        })?;
                        let tr_arr = tr_entry.as_array()?;
                        let src_branches = tr_arr[0].as_array()?;
                        let want_build_chk = tr_arr[1].as_text()?;
                        let mut pol_rel_chks = Vec::new();
                        for rc in tr_arr[2].as_array()? {
                            pol_rel_chks.push(rc.as_text()?.to_owned());
                        }
                        if required_release_checks != pol_rel_chks {
                            return Err(CoreError::InvalidFrame(
                                "ReleaseBundle.required_release_checks disagrees with PolicyConfig track"
                                    .into(),
                            ));
                        }
                        let landed_on_src = src_branches.iter().any(|sb| {
                            sb.as_text().is_ok_and(|sb_s| {
                                self.train
                                    .landed_on_branch
                                    .get(&(repo.to_owned(), sb_s.to_owned()))
                                    .is_some_and(|s| s.contains(&rev_id))
                            })
                        });
                        if !landed_on_src {
                            return Err(CoreError::InvalidFrame(
                                "PublishRelease revision_id is not landed on track.source_branches"
                                    .into(),
                            ));
                        }
                        let brec = self
                            .receipts
                            .get(&(repo.to_owned(), build_rid.clone()))
                            .ok_or_else(|| {
                                CoreError::InvalidFrame(
                                    "PublishRelease build_receipt_id unknown".into(),
                                )
                            })?;
                        let pchk = pchecks_map.get(want_build_chk).ok_or_else(|| {
                            CoreError::InvalidFrame(
                                "PublishRelease track.build_check_id missing from PolicyConfig"
                                    .into(),
                            )
                        })?;
                        let ctx = CheckEvalCtx {
                            repo_id: repo,
                            repo_alg,
                            base_tree: None,
                            base_flat: None,
                            base_dirs: 1,
                            cand_tree: &tree_id,
                            cand_flat: &rev_r.flat_files,
                            cand_dirs: rev_r.total_dirs,
                            check_id: want_build_chk,
                            pol_chk: pchk,
                            rec_entry: brec,
                            now_ms: h_clock,
                            expected_upstream_binding: None,
                            min_assurance: 0,
                            ord,
                            vis_pks: &vis_pks,
                        };
                        if !check_satisfied_11(self, store, &ctx)? {
                            return Err(CoreError::InvalidFrame(
                                "PublishRelease build_receipt_id fails CheckSatisfied".into(),
                            ));
                        }
                        let bpay = brec
                            .payload_cbor
                            .as_ref()
                            .and_then(|v| v.as_array().ok())
                            .ok_or_else(|| {
                                CoreError::InvalidFrame("build_receipt payload missing".into())
                            })?;
                        if Digest::from_cbor(&bpay[8])? != tree_id
                            || Digest::from_cbor(&bpay[13])? != befp
                        {
                            return Err(CoreError::InvalidFrame(
                                "PublishRelease tree_id/env_fingerprint disagrees with build receipt"
                                    .into(),
                            ));
                        }
                        let built_arts = cbor_text_map(&bpay[18])?;
                        for (ak_name, ak_desc) in barts_map {
                            let name = ak_name.as_text()?;
                            if built_arts.get(name) != Some(ak_desc) {
                                return Err(CoreError::InvalidFrame(format!(
                                    "PublishRelease artifact {name:?} was NOT produced by build_receipt_id"
                                )));
                            }
                        }
                    } else {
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
                    }
                }

                self.seen_release_ids.insert(rel_id.as_str().to_owned());
                undo.push(UndoOp::SeenReleaseId(rel_id.as_str().to_owned(), false));
                // PS-MUT-REL-01 & ReleaseHistory.lean (`noImplicit`, `empty`):
                // PublishRelease ALWAYS enters `PendingChecks (0)`, even when
                // `required_release_checks` is empty; an explicit `PromoteOrFailRelease(Verified, [])`
                // transition is required to enter `Verified (1)`.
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
                        status: 0,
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
                if ev_ids.len() > 128 {
                    return Err(CoreError::InvalidFrame(
                        "PromoteOrFailRelease evidence_ids exceeds 128".into(),
                    ));
                }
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

                if filter_repo.is_none_or(|f| f == repo) {
                    if let Some(store) = members {
                        let vis_pks = self.pre_frame_pack_cut(repo, frame_packs, &[]);
                        let live_red = self.live_redacted_by_repo.get(repo);
                        let pol_obj = if rel.policy_digest == bp_dig {
                            bootstrap_policy_obj()
                        } else {
                            let raw = resolve_member_checked(
                                store,
                                live_red,
                                repo,
                                repo_alg,
                                &rel.policy_digest,
                                MemberKind::PolicyConfig,
                                ord,
                                &vis_pks,
                                false,
                                false,
                            )?
                            .ok_or_else(|| {
                                CoreError::InvalidPack("missing release PolicyConfig".into())
                            })?;
                            cbor_decode(&raw)?
                        };
                        let pchecks_map = cbor_text_map(&pol_obj.as_array()?[5])?;
                        let rev_r = &self.revisions[&(repo.to_owned(), rel.revision_id.clone())];

                        if new_status == 1 {
                            if ev_ids.len() != rel.required_release_checks.len() {
                                return Err(CoreError::InvalidFrame(
                                    "PromoteOrFailRelease(Verified) evidence count != required_release_checks"
                                        .into(),
                                ));
                            }
                            for (raw_ev, want_chk) in
                                ev_ids.iter().zip(rel.required_release_checks.iter())
                            {
                                let ev_dig = Digest::from_cbor(raw_ev)?;
                                let erec = self
                                    .receipts
                                    .get(&(repo.to_owned(), ev_dig))
                                    .ok_or_else(|| {
                                        CoreError::InvalidFrame(
                                            "PromoteOrFailRelease(Verified) missing receipt".into(),
                                        )
                                    })?;
                                let pchk = pchecks_map.get(want_chk).ok_or_else(|| {
                                    CoreError::InvalidFrame(
                                        "PromoteOrFailRelease missing PolicyCheckEntry".into(),
                                    )
                                })?;
                                let ctx = CheckEvalCtx {
                                    repo_id: repo,
                                    repo_alg,
                                    base_tree: None,
                                    base_flat: None,
                                    base_dirs: 1,
                                    cand_tree: &rel.tree_id,
                                    cand_flat: &rev_r.flat_files,
                                    cand_dirs: rev_r.total_dirs,
                                    check_id: want_chk,
                                    pol_chk: pchk,
                                    rec_entry: erec,
                                    now_ms: h_clock,
                                    expected_upstream_binding: None,
                                    min_assurance: 0,
                                    ord,
                                    vis_pks: &vis_pks,
                                };
                                if !check_satisfied_11(self, store, &ctx)? {
                                    return Err(CoreError::InvalidFrame(format!(
                                        "PromoteOrFailRelease receipt fails CheckSatisfied for {want_chk:?}"
                                    )));
                                }
                            }
                        } else {
                            if ev_ids.is_empty() {
                                return Err(CoreError::InvalidFrame(
                                    "PromoteOrFailRelease(FailedChecks) requires >= 1 failing settlement"
                                        .into(),
                                ));
                            }
                            for raw_ev in ev_ids {
                                let sid = Digest::from_cbor(raw_ev)?;
                                let fset = self
                                    .settlements
                                    .get(&(repo.to_owned(), sid))
                                    .ok_or_else(|| {
                                        CoreError::InvalidFrame(
                                            "PromoteOrFailRelease(FailedChecks) missing settlement"
                                                .into(),
                                        )
                                    })?;
                                let spay = fset
                                    .payload_cbor
                                    .as_ref()
                                    .and_then(|v| v.as_array().ok())
                                    .ok_or_else(|| {
                                        CoreError::InvalidFrame(
                                            "PromoteOrFailRelease settlement payload missing"
                                                .into(),
                                        )
                                    })?;
                                let fcspec = fset.check_spec_cbor.as_ref().ok_or_else(|| {
                                    CoreError::InvalidFrame(
                                        "PromoteOrFailRelease settlement cspec missing".into(),
                                    )
                                })?;
                                let fchk = spay[1].as_array()?[2].as_text()?;
                                if fset.terminal_kind != 1
                                    || spay[3].as_array()?[0].as_u64()? != 1
                                    || !rel.required_release_checks.iter().any(|c| c == fchk)
                                {
                                    return Err(CoreError::InvalidFrame(
                                        "PromoteOrFailRelease(FailedChecks) invalid failing settlement"
                                            .into(),
                                    ));
                                }
                                let pchk = pchecks_map.get(fchk).ok_or_else(|| {
                                    CoreError::InvalidFrame(
                                        "PromoteOrFailRelease(FailedChecks) check missing from PolicyConfig"
                                            .into(),
                                    )
                                })?;
                                let pchk_a = pchk.as_array()?;
                                let want_cspec_d = Digest::from_cbor(&pchk_a[0])?;
                                let want_plat = pchk_a[1].as_text()?;
                                let want_assur =
                                    u8::try_from(pchk_a[2].as_u64()?).unwrap_or(u8::MAX);
                                let fpay = spay[3].as_array()?[1].as_array()?;
                                let want_sdig = compute_scope_digest_for_tree(
                                    repo_alg,
                                    &rel.tree_id,
                                    &rev_r.flat_files,
                                    rev_r.total_dirs,
                                    fcspec,
                                )?;
                                if self.identity.revoked_runners.contains(&fset.runner_id)
                                    || self.identity.revoked_keys.contains(&fset.runner_key_id)
                                    || !self
                                        .identity
                                        .runner_repos
                                        .get(&fset.runner_id)
                                        .is_some_and(|rs| rs.contains(repo))
                                    || self.identity.runner_info.get(&fset.runner_id)
                                        != Some(&(want_plat.to_owned(), want_assur))
                                    || Digest::from_cbor(&fpay[1])? != rel.tree_id
                                    || !fpay[2].is_null()
                                    || Digest::from_cbor(&fpay[3])? != want_cspec_d
                                    || Digest::from_cbor(&fpay[4])? != want_sdig
                                    || fpay[9].as_u64()? != 0
                                {
                                    return Err(CoreError::InvalidFrame(
                                        "PromoteOrFailRelease(FailedChecks) settlement tree/spec/scope/runner mismatch"
                                            .into(),
                                    ));
                                }
                            }
                        }
                    } else if new_status == 1 {
                        if ev_ids.len() != rel.required_release_checks.len() {
                            return Err(CoreError::InvalidFrame(
                                "PromoteOrFailRelease(Verified) evidence count != required_release_checks"
                                    .into(),
                            ));
                        }
                        for (raw_ev, req_chk) in
                            ev_ids.iter().zip(rel.required_release_checks.iter())
                        {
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
                                    "PromoteOrFailRelease(Verified) receipt check_id mismatch"
                                        .into(),
                                ));
                            }
                        }
                    } else {
                        if ev_ids.is_empty() {
                            return Err(CoreError::InvalidFrame(
                                "PromoteOrFailRelease(FailedChecks) requires >= 1 failing settlement"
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
                            if st.terminal_kind != 1
                                || !rel.required_release_checks.iter().any(|c| c == &st.job_key)
                            {
                                return Err(CoreError::InvalidFrame(
                                    "PromoteOrFailRelease(FailedChecks) requires failing settlement for a required release check"
                                        .into(),
                                ));
                            }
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
                let rhash = self.check_idem_and_req_hash(
                    undo,
                    Some(repo),
                    19,
                    body,
                    actor,
                    idem_k,
                    &sub[5],
                )?;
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
                let rhash = self.check_idem_and_req_hash(
                    undo,
                    Some(repo),
                    19,
                    body,
                    actor,
                    idem_k,
                    &sub[7],
                )?;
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
                if self.identity.revoked_principals.contains(sponsor)
                    || self.irreversible_states.contains_key(&ikey)
                {
                    return Err(CoreError::InvalidFrame(
                        "duplicate IrreversibleStateKey or revoked sponsor".into(),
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
