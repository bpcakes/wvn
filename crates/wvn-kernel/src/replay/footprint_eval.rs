//! Complete `PS-MUT-00` entry footprint derivation matching `FrameSelectors.lean`,
//! `WorkAccess.lean`, `JobAccess.lean`, and `ControlAccess.lean`.

use std::collections::BTreeSet;

use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::Digest;
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, RoleId};

use crate::auth::{
    IdentityState, ROLE_PERMS_APPROVE_LOG, ROLE_PERMS_LAND, ROLE_PERMS_MODULE, ROLE_PERMS_QUALIFY,
    ROLE_PERMS_QUEUE, ROLE_PERMS_RELEASE_AND_SEQ, ROLE_PERMS_SUBMIT,
};
use crate::footprint::{
    EntryFootprint, FootprintKey, TokenChainGrantLink, delegated_caller_grant_reads,
    direct_caller_grant_reads,
};
use crate::frame::parse_log_entry_envelope;

use super::JournalReplayState;
use super::settlement::parse_job_origin_key;

const ALL_ROLE_IDS: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::HumanReviewer,
    RoleId::PolicyOwner,
    RoleId::ReleaseOwner,
];

pub(super) fn caller_auth_reads(
    state: &JournalReplayState,
    cauth: &CborValue,
    actor: &str,
    sponsor: &str,
    scope_repo: &str,
    req_roles: &[RoleId],
) -> Result<Vec<FootprintKey>> {
    let arr = cauth.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidFrame("malformed CallerAuth".into()));
    }
    match arr[0].as_u64()? {
        0 => {
            let pair = arr[1].as_array()?;
            if pair.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "malformed DirectPrincipal CallerAuth".into(),
                ));
            }
            let kid = Digest::from_cbor(&pair[0])?;
            Ok(direct_caller_grant_reads(
                Some(scope_repo),
                actor,
                &kid,
                req_roles,
            ))
        }
        1 => {
            let triple = arr[1].as_array()?;
            if triple.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "malformed DelegatedToken CallerAuth".into(),
                ));
            }
            let links = extract_token_grant_links(&state.identity, triple[0].as_array()?)?;
            delegated_caller_grant_reads(Some(scope_repo), sponsor, req_roles, &links)
        }
        2 => Ok(Vec::new()),
        _ => Err(CoreError::InvalidFrame("unknown CallerAuth variant".into())),
    }
}

pub(super) fn extract_token_grant_links(
    id_state: &IdentityState,
    tchain: &[CborValue],
) -> Result<Vec<TokenChainGrantLink>> {
    let mut links = Vec::with_capacity(tchain.len());
    for st in tchain {
        let claims_val = cbor_decode(st.as_array()?[0].as_bytes()?)?;
        let claims = claims_val.as_array()?;
        if claims.len() != 14 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims must have 14 fields".into(),
            ));
        }
        let token_id: [u8; 16] = claims[1]
            .as_bytes()?
            .try_into()
            .map_err(|_| CoreError::InvalidSignature("token_id must be 16 bytes".into()))?;
        let mut ancestor_token_ids = Vec::new();
        for a in claims[2].as_array()? {
            let aid: [u8; 16] = a.as_bytes()?.try_into().map_err(|_| {
                CoreError::InvalidSignature("ancestor_token_id must be 16 bytes".into())
            })?;
            ancestor_token_ids.push(aid);
        }
        let issuer_key_id = Digest::from_cbor(&claims[3])?;
        let enrolled_issuer_id = id_state
            .issuer_owner_of_key(&issuer_key_id)
            .map(str::to_owned);
        let holder_key_id = if claims[4].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&claims[4].as_array()?[0])?)
        };
        let actor_id = claims[5].as_text()?.to_owned();
        links.push(TokenChainGrantLink {
            token_id,
            ancestor_token_ids,
            actor_id,
            issuer_key_id,
            enrolled_issuer_id,
            holder_key_id,
        });
    }
    Ok(links)
}

pub(super) fn runner_evidence_reads(
    repo: &str,
    runner_id: &str,
    runner_key_id: &Digest,
) -> [FootprintKey; 4] {
    [
        FootprintKey::Runner(runner_id.to_owned()),
        FootprintKey::KeyOwner(2, runner_id.to_owned()),
        FootprintKey::RunnerRepo(repo.to_owned(), runner_id.to_owned()),
        FootprintKey::GlobalKey(runner_key_id.clone()),
    ]
}

fn add_evidence_reads(
    state: &JournalReplayState,
    fp: &mut EntryFootprint,
    repo: &str,
    dig: &Digest,
    is_failure: bool,
) {
    fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
    fp.read(if is_failure {
        FootprintKey::RepoSettlement(repo.to_owned(), dig.clone())
    } else {
        FootprintKey::RepoReceipt(repo.to_owned(), Some(dig.clone()))
    });
    if let Some((rn, rk)) = state.evidence_signers.get(&(repo.to_owned(), dig.clone())) {
        for k in runner_evidence_reads(repo, rn, rk) {
            fp.read(k);
        }
    }
}

fn add_active_qual_reads(state: &JournalReplayState, fp: &mut EntryFootprint, repo: &str) {
    for ((r, _, _, _, _), (qkey, deps)) in &state.scope_qual_footprints {
        if r == repo {
            fp.read(qkey.clone());
            for k in deps {
                fp.read(k.clone());
            }
        }
    }
}

fn add_all_receipt_scan_reads(state: &JournalReplayState, fp: &mut EntryFootprint, repo: &str) {
    fp.read(FootprintKey::RepoReceipt(repo.to_owned(), None));
    for ((r, rid), rec) in &state.receipts {
        if r == repo {
            fp.read(FootprintKey::RepoReceipt(
                repo.to_owned(),
                Some(rid.clone()),
            ));
            for k in runner_evidence_reads(repo, &rec.runner_id, &rec.runner_key_id) {
                fp.read(k);
            }
        }
    }
}

fn add_role_reads(
    fp: &mut EntryFootprint,
    scope_repo: Option<&str>,
    principal: &str,
    roles: &[RoleId],
) {
    fp.read(FootprintKey::Role(
        None,
        principal.to_owned(),
        RoleId::GlobalAdmin as u8,
    ));
    for &r in roles {
        fp.read(FootprintKey::Role(
            scope_repo.map(str::to_owned),
            principal.to_owned(),
            r as u8,
        ));
    }
}

/// Derive the complete `PS-MUT-00` `(reads, writes, coland_groups)` footprint for one log entry
/// against frozen pre-frame `state`.
pub(super) fn derive_entry_footprint(
    state: &JournalReplayState,
    entry: &CborValue,
    frame_node: &str,
) -> Result<EntryFootprint> {
    let (scope_repo, tag, body_val) = parse_log_entry_envelope(entry)?;
    let mut fp = EntryFootprint::new();
    let body = body_val.as_array()?;

    if matches!(tag, 0 | 1 | 20) {
        fp.read(FootprintKey::EpochFenceAll);
        fp.write(FootprintKey::EpochFenceAll);
        return Ok(fp);
    }

    fp.read(FootprintKey::GlobalAdminSet);

    if (2..=8).contains(&tag) {
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "control entry expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let signed_cmd = body[0].as_array()?;
        let cmd_val = cbor_decode(signed_cmd[0].as_bytes()?)?;
        let cmd = cmd_val.as_array()?;
        let sponsor = cmd[2].as_text()?;
        let idem = cmd[3].as_text()?;
        let kid = Digest::from_cbor(&signed_cmd[1])?;
        let ctag = cmd[6].as_array()?[0].as_u64()?;
        let cbody = cmd[6].as_array()?[1].as_array()?;

        fp.read(FootprintKey::Principal(sponsor.to_owned()));
        fp.read(FootprintKey::KeyOwner(0, sponsor.to_owned()));
        fp.read(FootprintKey::GlobalKey(kid));
        fp.read(FootprintKey::Role(
            None,
            sponsor.to_owned(),
            RoleId::GlobalAdmin as u8,
        ));
        if let Some(sr) = scope_repo {
            fp.read(FootprintKey::Role(
                Some(sr.to_owned()),
                sponsor.to_owned(),
                RoleId::RepoAdmin as u8,
            ));
        }
        fp.write(FootprintKey::Idem(
            scope_repo.map(str::to_owned),
            sponsor.to_owned(),
            idem.to_owned(),
        ));

        match ctag {
            2 => {
                let rid = cbody[0].as_text()?;
                fp.write(FootprintKey::GlobalId(rid.to_owned()));
                fp.write(FootprintKey::RepoRoster(rid.to_owned()));
            }
            3 => {
                let pid = cbody[0].as_text()?;
                let sp = cbody[2].as_text()?;
                fp.read(FootprintKey::Principal(sp.to_owned()));
                fp.write(FootprintKey::GlobalId(pid.to_owned()));
                fp.write(FootprintKey::Principal(pid.to_owned()));
                fp.write(FootprintKey::KeyOwner(0, pid.to_owned()));
                if !cbody[3].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(
                        &cbody[3].as_array()?[0],
                    )?));
                }
            }
            4 => {
                let subj = cbody[0].as_array()?;
                let sk = u8::try_from(subj[0].as_u64()?)
                    .map_err(|_| CoreError::InvalidFrame("invalid subject_kind".into()))?;
                let sid = subj[1].as_text()?;
                fp.read(FootprintKey::KeyOwner(sk, sid.to_owned()));
                fp.write(FootprintKey::KeyOwner(sk, sid.to_owned()));
                if !cbody[1].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(
                        &cbody[1].as_array()?[0],
                    )?));
                }
                if !cbody[2].is_null() {
                    fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&cbody[2])?));
                }
            }
            5 => {
                let sk = cbody[0].as_u64()?;
                let sb = cbody[1].as_array()?;
                let eid = sb[0].as_text()?;
                let okind = if sk == 0 { 1 } else { 3 };
                fp.write(FootprintKey::GlobalId(eid.to_owned()));
                fp.write(FootprintKey::KeyOwner(okind, eid.to_owned()));
                fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&sb[1])?));
            }
            6 => {
                let run_id = cbody[0].as_text()?;
                fp.write(FootprintKey::GlobalId(run_id.to_owned()));
                fp.write(FootprintKey::Runner(run_id.to_owned()));
                fp.write(FootprintKey::KeyOwner(2, run_id.to_owned()));
                fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&cbody[1])?));
            }
            7 => {
                let gk = cbody[0].as_u64()?;
                let gb = cbody[1].as_array()?;
                match gk {
                    0 => {
                        let target_repo = if gb[1].is_null() {
                            None
                        } else {
                            Some(gb[1].as_text()?.to_owned())
                        };
                        let pid = gb[2].as_text()?.to_owned();
                        let role = u8::try_from(gb[3].as_u64()?)
                            .map_err(|_| CoreError::InvalidFrame("RoleId invalid".into()))?;
                        if let Some(ref r) = target_repo {
                            fp.read(FootprintKey::RepoRoster(r.clone()));
                        }
                        fp.read(FootprintKey::Principal(pid.clone()));
                        fp.write(FootprintKey::Role(target_repo.clone(), pid, role));
                        if target_repo.is_none() && role == 0 {
                            fp.write(FootprintKey::GlobalAdminSet);
                        }
                    }
                    1 => {
                        let rrepo = gb[1].as_text()?.to_owned();
                        let run_id = gb[2].as_text()?.to_owned();
                        fp.read(FootprintKey::RepoRoster(rrepo.clone()));
                        fp.read(FootprintKey::Runner(run_id.clone()));
                        fp.write(FootprintKey::RunnerRepo(rrepo, run_id));
                    }
                    2 => {
                        let rrepo = gb[0].as_text()?.to_owned();
                        let pbr = gb[1].as_text()?.to_owned();
                        fp.read(FootprintKey::RepoRoster(rrepo.clone()));
                        fp.read(FootprintKey::RepoBranchTip(rrepo.clone(), Some(pbr)));
                        fp.write(FootprintKey::RepoBranchTip(rrepo, None));
                    }
                    _ => {}
                }
            }
            8 => {
                let subj = cbody[0].as_array()?;
                match subj[0].as_u64()? {
                    0 => {
                        fp.write(FootprintKey::GlobalKey(Digest::from_cbor(&subj[1])?));
                    }
                    1 => {
                        fp.write(FootprintKey::Principal(subj[1].as_text()?.to_owned()));
                        fp.write(FootprintKey::GlobalAdminSet);
                    }
                    2 => {
                        let r = subj[1].as_array()?[0].as_text()?.to_owned();
                        fp.write(FootprintKey::Runner(r.clone()));
                        fp.write(FootprintKey::KeyOwner(2, r));
                    }
                    3 => {
                        let tid: [u8; 16] = subj[1].as_bytes()?.try_into().map_err(|_| {
                            CoreError::InvalidFrame("token_id must be 16 bytes".into())
                        })?;
                        fp.write(FootprintKey::TokenChain(tid));
                    }
                    4 => {
                        fp.write(FootprintKey::KeyOwner(1, subj[1].as_text()?.to_owned()));
                    }
                    5 => {
                        fp.write(FootprintKey::KeyOwner(3, subj[1].as_text()?.to_owned()));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        return Ok(fp);
    }

    match tag {
        9 => {
            if body.len() == 6 && !body[5].as_array()?.is_empty() {
                fp.read(FootprintKey::EpochFenceAll);
                fp.write(FootprintKey::EpochFenceAll);
            } else {
                fp.write(FootprintKey::Checkpoint(body[0].as_u64()?));
            }
        }
        10 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("PublishRevision missing scope_repo".into())
            })?;
            let chg = body[0].as_text()?;
            let actor = body[8].as_text()?;
            let sponsor = body[9].as_text()?;
            let idem = body[10].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            for k in caller_auth_reads(state, &body[12], actor, sponsor, repo, ROLE_PERMS_SUBMIT)? {
                fp.read(k);
            }
            fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
            for pm in body[7].as_array()? {
                fp.write(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
        }
        11 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ChangeLifecycle missing scope_repo".into())
            })?;
            let chg = body[0].as_text()?;
            let act = body[1].as_u64()?;
            let actor = body[2].as_text()?;
            let sponsor = body[3].as_text()?;
            let idem = body[4].as_text()?;
            let req_roles = if act == 2 {
                ROLE_PERMS_APPROVE_LOG
            } else {
                ROLE_PERMS_SUBMIT
            };
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            if act == 1 || act == 2 {
                fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            }
            for k in caller_auth_reads(state, &body[6], actor, sponsor, repo, req_roles)? {
                fp.read(k);
            }
            fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            if act == 2 {
                fp.write(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
            }
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        12 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ApproveRevision missing scope_repo".into())
            })?;
            let s_app = body[0].as_array()?;
            let app = cbor_decode(s_app[0].as_bytes()?)?;
            let app_arr = app.as_array()?;
            let chg = app_arr[2].as_text()?;
            let actor = app_arr[7].as_text()?;
            let sponsor = app_arr[8].as_text()?;
            let idem = body[1].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::KeyOwner(0, sponsor.to_owned()));
            add_role_reads(&mut fp, Some(repo), sponsor, ROLE_PERMS_APPROVE_LOG);
            let auth = s_app[1].as_array()?;
            if auth[0].as_u64()? == 0 {
                fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&auth[1])?));
            } else if auth[0].as_u64()? == 1 {
                let links =
                    extract_token_grant_links(&state.identity, auth[1].as_array()?[0].as_array()?)?;
                for k in delegated_caller_grant_reads(
                    Some(repo),
                    sponsor,
                    ROLE_PERMS_APPROVE_LOG,
                    &links,
                )? {
                    fp.read(k);
                }
            }
            fp.write(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        13 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("DispatchStatefulJob missing scope_repo".into())
            })?;
            let origin = parse_job_origin_key(&body[0])?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Runner(origin.runner_id.clone()));
            fp.read(FootprintKey::KeyOwner(2, origin.runner_id.clone()));
            fp.read(FootprintKey::RunnerRepo(
                repo.to_owned(),
                origin.runner_id.clone(),
            ));
            fp.read(FootprintKey::GlobalKey(origin.runner_key_id));
            fp.write(FootprintKey::RepoJob(
                repo.to_owned(),
                origin.job_kind,
                origin.job_key,
                origin.attempt_id,
            ));
            let li = body[1].as_array()?;
            if origin.job_kind == 3 || (li.len() >= 9 && !li[8].is_null()) {
                let ext = if li.len() >= 9 && !li[8].is_null() {
                    Some(Digest::from_cbor(&li[8])?)
                } else {
                    None
                };
                fp.write(FootprintKey::RepoExternalOp(repo.to_owned(), ext));
            }
        }
        14 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("RecordSettlement missing scope_repo".into())
            })?;
            let sid = Digest::from_cbor(&body[0])?;
            let origin = parse_job_origin_key(&body[1])?;
            let tkind = body[2].as_u64()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Runner(origin.runner_id.clone()));
            fp.read(FootprintKey::KeyOwner(2, origin.runner_id.clone()));
            fp.read(FootprintKey::RunnerRepo(
                repo.to_owned(),
                origin.runner_id.clone(),
            ));
            fp.read(FootprintKey::GlobalKey(origin.runner_key_id));
            fp.write(FootprintKey::RepoJob(
                repo.to_owned(),
                origin.job_kind,
                origin.job_key.clone(),
                origin.attempt_id,
            ));
            fp.write(FootprintKey::RepoSettlement(repo.to_owned(), sid));
            if origin.job_kind == 3 {
                let ext = state
                    .dispatched_jobs
                    .get(&(repo.to_owned(), 3, origin.job_key, origin.attempt_id))
                    .and_then(|d| d.external_op_id.clone());
                fp.write(FootprintKey::RepoExternalOp(repo.to_owned(), ext));
            }
            if tkind == 0 || !body[3].is_null() {
                let rid = if body[3].is_null() {
                    None
                } else {
                    Some(Digest::from_cbor(&body[3])?)
                };
                fp.write(FootprintKey::RepoReceipt(repo.to_owned(), rid));
            }
            for pm in body[5].as_array()? {
                fp.write(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
        }
        15 => {
            let repo = scope_repo
                .ok_or_else(|| CoreError::InvalidFrame("QualifyScope missing scope_repo".into()))?;
            let chk = body[0].as_text()?;
            let cspec = Digest::from_cbor(&body[1])?;
            let plat = body[2].as_text()?;
            let assur = u8::try_from(body[3].as_u64()?)
                .map_err(|_| CoreError::InvalidFrame("assurance invalid".into()))?;
            let sr = Digest::from_cbor(&body[6])?;
            let wr = Digest::from_cbor(&body[7])?;
            let ns = Digest::from_cbor(&body[8])?;
            let actor = body[12].as_text()?;
            let sponsor = body[13].as_text()?;
            let idem = body[14].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            add_active_qual_reads(state, &mut fp, repo);
            add_evidence_reads(state, &mut fp, repo, &sr, false);
            add_evidence_reads(state, &mut fp, repo, &wr, false);
            add_evidence_reads(state, &mut fp, repo, &ns, true);
            for k in caller_auth_reads(state, &body[16], actor, sponsor, repo, ROLE_PERMS_QUALIFY)?
            {
                fp.read(k);
            }
            for pm in body[11].as_array()? {
                fp.read(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
            fp.write(FootprintKey::RepoScopeQual(
                repo.to_owned(),
                chk.to_owned(),
                cspec,
                plat.to_owned(),
                assur,
            ));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        16 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("QueueTransition missing scope_repo".into())
            })?;
            let op = body[0].as_array()?;
            let op_kind = op[0].as_u64()?;
            let op_args = op[1].as_array()?;
            let actor = body[1].as_text()?;
            let sponsor = body[2].as_text()?;
            let idem = body[3].as_text()?;
            let branch = if op_kind == 0 {
                op_args[1].as_text()?
            } else {
                op_args[0].as_text()?
            };
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            for k in caller_auth_reads(state, &body[5], actor, sponsor, repo, ROLE_PERMS_QUEUE)? {
                fp.read(k);
            }
            match op_kind {
                0 => {
                    let chg = op_args[2].as_text()?;
                    fp.read(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
                    if !op_args[4].is_null() {
                        fp.read(FootprintKey::RepoChange(
                            repo.to_owned(),
                            op_args[4].as_text()?.to_owned(),
                        ));
                    }
                    if !op_args[5].is_null() {
                        let gid = FixedUlid::parse(op_args[5].as_array()?[0].as_text()?)?;
                        fp.enqueued_coland_groups.push(gid);
                    }
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                    fp.write(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                }
                1 => {
                    let chg = op_args[1].as_text()?;
                    fp.read(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                    fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                }
                2 => {
                    if op_args.len() != 4 {
                        return Err(CoreError::InvalidFrame(
                            "QueueOp::EvictToNeedsRepair expects 4 args".into(),
                        ));
                    }
                    let chg = op_args[1].as_text()?;
                    fp.read(FootprintKey::RepoBranchTip(
                        repo.to_owned(),
                        Some(branch.to_owned()),
                    ));
                    fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
                    fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
                    add_active_qual_reads(state, &mut fp, repo);
                    let why = op_args[3].as_array()?;
                    if why.len() == 2 && why[0].as_u64()? == 1 {
                        let details = why[1].as_array()?;
                        if details.len() != 5 {
                            return Err(CoreError::InvalidFrame(
                                "EvictReason::CheckFailed expects 5 fields".into(),
                            ));
                        }
                        add_all_receipt_scan_reads(state, &mut fp, repo);
                        for sid_ev in details[4].as_array()? {
                            let sid = Digest::from_cbor(sid_ev)?;
                            add_evidence_reads(state, &mut fp, repo, &sid, true);
                        }
                    }
                    fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                    fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
                }
                _ => {}
            }
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
        }
        17 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("CommitLanding missing scope_repo".into())
            })?;
            let win = body[1].as_array()?;
            let branch = win[1].as_text()?;
            let actor = body[2].as_text()?;
            let sponsor = body[3].as_text()?;
            let idem = body[4].as_text()?;
            fp.read(FootprintKey::RepoRoster(repo.to_owned()));
            fp.read(FootprintKey::Principal(sponsor.to_owned()));
            fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
            fp.read(FootprintKey::RepoQueueSeq(repo.to_owned()));
            add_active_qual_reads(state, &mut fp, repo);
            for k in caller_auth_reads(state, &body[6], actor, sponsor, repo, ROLE_PERMS_LAND)? {
                fp.read(k);
            }
            for er in win[6].as_array()? {
                let d = Digest::from_cbor(er)?;
                add_evidence_reads(state, &mut fp, repo, &d, false);
            }
            let mut co_cons_set = BTreeSet::new();
            for cc in win[8].as_array()? {
                let ca = cc.as_array()?;
                if ca.len() == 2 {
                    co_cons_set.insert((ca[0].as_text()?.to_owned(), ca[1].as_text()?.to_owned()));
                }
            }
            for cr_item in win[7].as_array()? {
                let ca = cr_item.as_array()?;
                if ca.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "consumer_receipt_ids entry must be 4-tuple".into(),
                    ));
                }
                let cr_repo = ca[0].as_text()?;
                let cr_br = ca[1].as_text()?;
                let cr_rid = Digest::from_cbor(&ca[2])?;
                if !co_cons_set.contains(&(cr_repo.to_owned(), cr_br.to_owned())) {
                    fp.read(FootprintKey::RepoBranchTip(
                        cr_repo.to_owned(),
                        Some(cr_br.to_owned()),
                    ));
                }
                add_evidence_reads(state, &mut fp, cr_repo, &cr_rid, false);
                add_active_qual_reads(state, &mut fp, cr_repo);
            }
            if win[2].is_null() {
                fp.read(FootprintKey::RepoBranchTip(repo.to_owned(), None));
            }
            for pm in win[9].as_array()? {
                fp.read(FootprintKey::RepoPack(
                    repo.to_owned(),
                    pm.as_array()?[0].as_text()?.to_owned(),
                ));
            }
            fp.write(FootprintKey::RepoBranchTip(
                repo.to_owned(),
                Some(branch.to_owned()),
            ));
            fp.write(FootprintKey::RepoQueue(repo.to_owned(), branch.to_owned()));
            fp.write(FootprintKey::Idem(
                Some(repo.to_owned()),
                actor.to_owned(),
                idem.to_owned(),
            ));
            if !win[10].is_null() {
                let po = win[10].as_array()?;
                if po.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "PolicyOverrideRecord must have 4 fields".into(),
                    ));
                }
                for vcmd in po[2].as_array()? {
                    let va = vcmd.as_array()?;
                    let vobj = cbor_decode(va[0].as_bytes()?)?;
                    let vfields = vobj.as_array()?;
                    let vsp = vfields[2].as_text()?;
                    let videm = vfields[3].as_text()?;
                    fp.read(FootprintKey::Principal(vsp.to_owned()));
                    fp.read(FootprintKey::KeyOwner(0, vsp.to_owned()));
                    fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&va[1])?));
                    add_role_reads(&mut fp, Some(repo), vsp, ALL_ROLE_IDS);
                    fp.write(FootprintKey::Idem(
                        Some(repo.to_owned()),
                        vsp.to_owned(),
                        videm.to_owned(),
                    ));
                }
            }
            if !win[11].is_null() {
                fp.write(FootprintKey::RepoTaint(repo.to_owned(), None));
                for aff in win[11].as_array()?[2].as_array()? {
                    fp.write(FootprintKey::RepoTaint(
                        repo.to_owned(),
                        Some(Digest::from_cbor(aff)?),
                    ));
                }
            }
            let is_auto_land = body[6]
                .as_array()
                .is_ok_and(|a| a.len() == 2 && a[0].as_u64() == Ok(2));
            for raw_it in win[5].as_array()? {
                let it = raw_it.as_array()?;
                if it.len() != 9 {
                    return Err(CoreError::InvalidFrame(
                        "CommitLanding item expects 9 fields".into(),
                    ));
                }
                let chg = it[0].as_text()?;
                fp.read(FootprintKey::RepoApproval(repo.to_owned(), chg.to_owned()));
                fp.write(FootprintKey::RepoChange(repo.to_owned(), chg.to_owned()));
                if is_auto_land {
                    if let Some(qreads) = state.queue_caller_reads.get(&(
                        repo.to_owned(),
                        branch.to_owned(),
                        chg.to_owned(),
                    )) {
                        for k in qreads {
                            fp.read(k.clone());
                        }
                    }
                }
                if !it[5].is_null() {
                    fp.read(FootprintKey::RepoTier3Wildcard(repo.to_owned()));
                }
                let s_app = it[1].as_array()?;
                let app_val = cbor_decode(s_app[0].as_bytes()?)?;
                let app_arr = app_val.as_array()?;
                let it_sp = app_arr[8].as_text()?;
                fp.read(FootprintKey::Principal(it_sp.to_owned()));
                fp.read(FootprintKey::KeyOwner(0, it_sp.to_owned()));
                add_role_reads(&mut fp, Some(repo), it_sp, ALL_ROLE_IDS);
                let aauth = s_app[1].as_array()?;
                if aauth[0].as_u64()? == 0 {
                    fp.read(FootprintKey::GlobalKey(Digest::from_cbor(&aauth[1])?));
                } else if aauth[0].as_u64()? == 1 {
                    let links = extract_token_grant_links(
                        &state.identity,
                        aauth[1].as_array()?[0].as_array()?,
                    )?;
                    for k in delegated_caller_grant_reads(Some(repo), it_sp, ALL_ROLE_IDS, &links)?
                    {
                        fp.read(k);
                    }
                }
                if let Some(qe) = state.train.queue_entries.get(&(
                    repo.to_owned(),
                    branch.to_owned(),
                    chg.to_owned(),
                )) {
                    if let Some(ref grp) = qe.co_land_group {
                        fp.consumed_coland_groups.push(grp.group_id.clone());
                    }
                }
            }
        }
        18 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("ReleaseLifecycle missing scope_repo".into())
            })?;
            let sub = body[1].as_array()?;
            if body[0].as_u64()? == 0 {
                let b = sub[0].as_array()?;
                let rel_id = b[2].as_text()?;
                let build_rid = Digest::from_cbor(&b[7])?;
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem = sub[4].as_text()?;
                fp.read(FootprintKey::RepoRoster(repo.to_owned()));
                fp.read(FootprintKey::Principal(sponsor.to_owned()));
                add_evidence_reads(state, &mut fp, repo, &build_rid, false);
                add_active_qual_reads(state, &mut fp, repo);
                for k in caller_auth_reads(
                    state,
                    &sub[6],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                for pm in sub[1].as_array()? {
                    fp.read(FootprintKey::RepoPack(
                        repo.to_owned(),
                        pm.as_array()?[0].as_text()?.to_owned(),
                    ));
                }
                fp.write(FootprintKey::RepoRelease(
                    repo.to_owned(),
                    rel_id.to_owned(),
                ));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            } else {
                let rel_id = sub[0].as_text()?;
                let new_status = sub[1].as_u64()?;
                fp.read(FootprintKey::RepoRoster(repo.to_owned()));
                fp.read(FootprintKey::RepoTaint(repo.to_owned(), None));
                add_active_qual_reads(state, &mut fp, repo);
                for ev in sub[2].as_array()? {
                    let d = Digest::from_cbor(ev)?;
                    add_evidence_reads(state, &mut fp, repo, &d, new_status == 2);
                }
                fp.write(FootprintKey::RepoRelease(
                    repo.to_owned(),
                    rel_id.to_owned(),
                ));
                if new_status == 1 {
                    if let Some(rel) = state.releases.get(&(repo.to_owned(), rel_id.to_owned())) {
                        fp.write(FootprintKey::RepoTrackVerified(
                            repo.to_owned(),
                            rel.track.clone(),
                        ));
                    }
                }
            }
        }
        19 => {
            let repo = scope_repo.ok_or_else(|| {
                CoreError::InvalidFrame("SequenceEvent missing scope_repo".into())
            })?;
            let sub = body[1].as_array()?;
            if body[0].as_u64()? == 0 {
                let sname = sub[0].as_text()?;
                let actor = sub[2].as_text()?;
                let sponsor = sub[3].as_text()?;
                let idem = sub[4].as_text()?;
                for k in caller_auth_reads(
                    state,
                    &sub[6],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                fp.write(FootprintKey::RepoSeq(repo.to_owned(), sname.to_owned()));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            } else {
                let ikey_enc = cbor_encode(&sub[0])?;
                let actor = sub[4].as_text()?;
                let sponsor = sub[5].as_text()?;
                let idem = sub[6].as_text()?;
                for k in caller_auth_reads(
                    state,
                    &sub[8],
                    actor,
                    sponsor,
                    repo,
                    ROLE_PERMS_RELEASE_AND_SEQ,
                )? {
                    fp.read(k);
                }
                if !sub[2].is_null() {
                    fp.read(FootprintKey::RepoRelease(
                        repo.to_owned(),
                        sub[2].as_text()?.to_owned(),
                    ));
                }
                fp.write(FootprintKey::RepoIrreversible(
                    repo.to_owned(),
                    Some(ikey_enc),
                ));
                fp.write(FootprintKey::Idem(
                    Some(repo.to_owned()),
                    actor.to_owned(),
                    idem.to_owned(),
                ));
            }
        }
        21 => {
            let ns = body[0].as_text()?;
            let ek = body[2].as_text()?;
            let idem = body[6].as_text()?;
            let mut actor_idem = frame_node.to_owned();
            if !body[7].is_null() {
                let tchain = body[7].as_array()?[0].as_array()?;
                let links = extract_token_grant_links(&state.identity, tchain)?;
                let leaf_claims = cbor_decode(tchain[tchain.len() - 1].as_array()?[0].as_bytes()?)?;
                let lc = leaf_claims.as_array()?;
                actor_idem = lc[5].as_text()?.to_owned();
                let sp = lc[7].as_text()?;
                for k in delegated_caller_grant_reads(scope_repo, sp, ROLE_PERMS_MODULE, &links)? {
                    fp.read(k);
                }
            }
            fp.write(FootprintKey::RepoModule(
                scope_repo.map(str::to_owned),
                ns.to_owned(),
                ek.to_owned(),
            ));
            fp.write(FootprintKey::Idem(
                scope_repo.map(str::to_owned),
                actor_idem,
                idem.to_owned(),
            ));
            if let Some(r) = scope_repo {
                for pm in body[4].as_array()? {
                    fp.write(FootprintKey::RepoPack(
                        r.to_owned(),
                        pm.as_array()?[0].as_text()?.to_owned(),
                    ));
                }
                for rr in body[5].as_array()? {
                    fp.write(FootprintKey::RepoPack(
                        r.to_owned(),
                        rr.as_array()?[1].as_text()?.to_owned(),
                    ));
                }
            }
        }
        _ => {}
    }

    Ok(fp)
}
