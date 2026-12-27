//! Control/admin entries (`tags 2..=9`, `21`) and shared idempotency / pack registration helpers.

use std::collections::BTreeSet;

use wvn_cas::{CatalogedPackMeta, parse_pack_physical_key};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{
    Digest, HashAlg, PqcVerifier, Signature, VerifyingKey, domain_digest, domains,
};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{RoleId, validate_segment_id, validate_slash_id};

use crate::auth::{
    OperationKind, SelfRotationSubject, VerifiedCallerAuth, compute_logged_request_hash,
    operation_permission, verify_signed_admin_cmd, verify_token_chain,
};
use crate::content::MemberStore;

use super::redaction::verify_pack_rewrite_closure;
use super::undo::{UndoLog, UndoOp};
use super::{
    FramePackOverlay, JournalReplayState, ModuleEventKey, ReplayCheckpoint, ReplayRequest,
};

pub(super) enum ModuleAuth<'a> {
    ConsolidatePacks,
    Delegated {
        repo: &'a str,
        chain: &'a [CborValue],
        rules: &'a [CborValue],
        signature: &'a CborValue,
    },
}

/// PS-WIRE-LOG-06 uses the namespace to select the wire variant. Both the
/// footprint and the fold must agree on who owns the idempotency key.
pub(super) fn module_auth<'a>(
    scope_repo: Option<&'a str>,
    body: &'a [CborValue],
) -> Result<ModuleAuth<'a>> {
    let [ns, version, _, payload, added, retired, _, auth] = body else {
        return Err(CoreError::InvalidFrame(
            "ModuleEvent expects 8 fields".into(),
        ));
    };
    if ns.as_text()? == "sys.packs" {
        if version.as_u64()? != 1 || !payload.as_bytes()?.is_empty() || !auth.is_null() {
            return Err(CoreError::InvalidFrame(
                "sys.packs requires schema_ver == 1, empty payload and null auth".into(),
            ));
        }
        if scope_repo.is_none()
            && (!added.as_array()?.is_empty() || !retired.as_array()?.is_empty())
        {
            return Err(CoreError::InvalidFrame(
                "global ModuleEvent cannot attach or retire packs".into(),
            ));
        }
        return Ok(ModuleAuth::ConsolidatePacks);
    }

    let repo = scope_repo.ok_or_else(|| {
        CoreError::InvalidFrame("authenticated ModuleEvent requires scope_repo".into())
    })?;
    if !retired.as_array()?.is_empty() {
        return Err(CoreError::InvalidFrame(
            "only sys.packs ModuleEvent may retire packs".into(),
        ));
    }
    let CborValue::Array(fields) = auth else {
        return Err(CoreError::InvalidSignature(
            "non-sys.packs ModuleEvent requires authenticated token signature".into(),
        ));
    };
    let [chain, rules, signature] = fields.as_slice() else {
        return Err(CoreError::InvalidSignature(
            "ModuleEvent auth expects [token_chain, opened_rules, sig]".into(),
        ));
    };
    Ok(ModuleAuth::Delegated {
        repo,
        chain: chain.as_array()?,
        rules: rules.as_array()?,
        signature,
    })
}

impl JournalReplayState {
    pub(super) fn record_idem(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        actor: &str,
        idem_key: &str,
        req_hash: Digest,
    ) -> Result<&mut ReplayRequest> {
        let key = (
            scope_repo.map(str::to_owned),
            actor.to_owned(),
            idem_key.to_owned(),
        );
        let std::collections::btree_map::Entry::Vacant(slot) = self.idem_table.entry(key.clone())
        else {
            return Err(CoreError::protocol(
                "ERR_DUPLICATE_IDEM_KEY",
                format!("duplicate idempotency key {key:?}"),
            ));
        };
        undo.push(UndoOp::Idem(key));
        Ok(slot.insert(ReplayRequest {
            req_hash,
            position: undo.position,
            issued_sequence: None,
        }))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_idem_and_req_hash(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        tag: u8,
        body: &[CborValue],
        actor: &str,
        idem_key: &str,
        rhash_val: &CborValue,
    ) -> Result<Digest> {
        let rhash = Digest::from_cbor(rhash_val)?;
        let want_alg = match scope_repo {
            Some(r) => *self
                .repo_hash_algs
                .get(r)
                .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {r:?}")))?,
            None => rhash.alg(),
        };
        if rhash.alg() != want_alg {
            return Err(CoreError::InvalidFrame(
                "req_hash HashAlg disagrees with repository default_hash_alg".into(),
            ));
        }
        let expected = compute_logged_request_hash(want_alg, scope_repo, tag, body)?;
        if rhash != expected {
            return Err(CoreError::InvalidFrame(format!(
                "LoggedRequestPreimage req_hash mismatch on tag {tag}"
            )));
        }
        let record = self.record_idem(undo, scope_repo, actor, idem_key, rhash.clone())?;
        // compute_logged_request_hash validated the variant and tuple widths.
        if tag == 19 && body[0].as_u64()? == 0 {
            record.issued_sequence = Some(body[1].as_array()?[1].as_u64()?);
        }
        Ok(rhash)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn register_added_packs(
        &mut self,
        undo: &mut UndoLog,
        repo_id: &str,
        added: &[CborValue],
        frame_epoch: u64,
        ord: u64,
        filter_repo: Option<&str>,
        frame_packs: &mut FramePackOverlay,
        members: Option<&dyn MemberStore>,
    ) -> Result<Vec<String>> {
        // Parse the whole entry before checking any dependency. A dictionary
        // can be later in this entry, but never in a sibling slot.
        let metas = added
            .iter()
            .map(CatalogedPackMeta::from_cbor)
            .collect::<Result<Vec<_>>>()?;
        let own: Vec<_> = metas.iter().map(|m| m.physical_key.clone()).collect();
        let store = members.filter(|_| filter_repo.is_none_or(|f| f == repo_id));
        for pm in metas {
            self.register_added_pack(
                undo,
                repo_id,
                pm,
                frame_epoch,
                ord,
                frame_packs,
                store,
                &own,
            )?;
        }
        Ok(own)
    }

    #[allow(clippy::too_many_arguments)]
    fn register_added_pack(
        &mut self,
        undo: &mut UndoLog,
        repo_id: &str,
        pm: CatalogedPackMeta,
        frame_epoch: u64,
        ord: u64,
        frame_packs: &mut FramePackOverlay,
        members: Option<&dyn MemberStore>,
        own: &[String],
    ) -> Result<()> {
        let repo_alg = *self
            .repo_hash_algs
            .get(repo_id)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo_id:?}")))?;
        if pm.repo_id.as_str() != repo_id || pm.hash_alg != repo_alg {
            return Err(CoreError::InvalidPack(
                "CatalogedPackMeta repo_id or hash_alg mismatch".into(),
            ));
        }
        let mut p_b3 = [0u8; 32];
        p_b3.copy_from_slice(pm.pack_digest.bytes());
        let (ulid, u_ep, _) =
            parse_pack_physical_key(&pm.physical_key, repo_id, pm.pack_kind, &p_b3)?;
        if u_ep != frame_epoch {
            return Err(CoreError::InvalidPack(format!(
                "pack incarnation_ulid epoch {u_ep} != frame writer_epoch {frame_epoch}"
            )));
        }
        if !self.seen_pack_ulids.insert(ulid.clone()) {
            return Err(CoreError::InvalidPack(
                "duplicate pack incarnation_ulid".into(),
            ));
        }
        undo.push(UndoOp::SeenPackUlid(ulid, false));
        if let Some(store) = members {
            let visible = self.pre_frame_pack_cut(repo_id, frame_packs, own);
            let mset = store.verify_registered_pack(repo_id, &pm, ord, &visible)?;
            if let Some(already_red) = self.live_redacted_by_repo.get(repo_id) {
                for (mid, _) in &mset {
                    if already_red.contains(mid) {
                        return Err(CoreError::protocol(
                            "ERR_REDACTED_CONTENT_REINTRODUCED",
                            "pack contains previously redacted digest",
                        ));
                    }
                }
            }
        }
        let prev = self
            .active_packs
            .entry(repo_id.to_owned())
            .or_default()
            .insert(pm.physical_key.clone(), pm.clone());
        undo.push(UndoOp::ActivePack(
            repo_id.to_owned(),
            pm.physical_key.clone(),
            prev,
        ));
        frame_packs
            .added_by_repo
            .entry(repo_id.to_owned())
            .or_default()
            .insert(pm.physical_key);
        Ok(())
    }

    pub(super) fn verify_pinned_packs(
        &self,
        repo_id: &str,
        pinned_val: &CborValue,
        max_count: usize,
        filter_repo: Option<&str>,
    ) -> Result<()> {
        let pinned = pinned_val.as_array()?;
        if pinned.is_empty() || pinned.len() > max_count {
            return Err(CoreError::InvalidPack(format!(
                "pinned_pack_keys count {} outside 1..={max_count}",
                pinned.len()
            )));
        }
        if filter_repo.is_some_and(|r| r != repo_id) {
            return Ok(());
        }
        let ap_map = self.active_packs.get(repo_id);
        let mut seen = BTreeSet::new();
        for item in pinned {
            let pm = CatalogedPackMeta::from_cbor(item)?;
            if !seen.insert(pm.physical_key.clone()) {
                return Err(CoreError::InvalidPack(
                    "duplicate pack key in pinned_pack_keys".into(),
                ));
            }
            if ap_map.and_then(|m| m.get(&pm.physical_key)) != Some(&pm) {
                return Err(CoreError::InvalidPack(format!(
                    "pinned_pack_keys entry {:?} not present in active_packs",
                    pm.physical_key
                )));
            }
        }
        Ok(())
    }

    pub(super) fn record_presented_tokens(
        &mut self,
        undo: &mut UndoLog,
        auth: &VerifiedCallerAuth,
    ) {
        if let VerifiedCallerAuth::DelegatedToken(tok) = auth {
            for (tid, bytes) in &tok.presented_tokens {
                let prev = self
                    .identity
                    .seen_presented_tokens
                    .insert(*tid, bytes.clone());
                undo.push(UndoOp::PresentedToken(*tid, prev));
            }
        }
    }

    pub(super) fn apply_create_repo(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "CreateRepository expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            2,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "CreateRepository command body expects 3 fields".into(),
            ));
        }
        let rid = cb[0].as_text()?;
        validate_segment_id(rid)?;
        let halg = HashAlg::from_u8(
            u8::try_from(cb[1].as_u64()?)
                .map_err(|_| CoreError::InvalidFrame("invalid HashAlg".into()))?,
        )?;
        let seed: [u8; 32] = cb[2]
            .as_bytes()?
            .try_into()
            .map_err(|_| CoreError::InvalidFrame("repo_scope_seed must be 32 bytes".into()))?;
        if scope_repo != Some(rid)
            || self.repos.contains(rid)
            || self.identity.seen_global_ids.contains(rid)
        {
            return Err(CoreError::InvalidFrame(
                "CreateRepository scope mismatch or duplicate global id".into(),
            ));
        }
        self.identity.seen_global_ids.insert(rid.to_owned());
        undo.push(UndoOp::SeenGlobalId(rid.to_owned(), false));
        self.repos.insert(rid.to_owned());
        undo.push(UndoOp::Repo(rid.to_owned(), false));
        undo.push(UndoOp::RepoHashAlg(
            rid.to_owned(),
            self.repo_hash_algs.insert(rid.to_owned(), halg),
        ));
        undo.push(UndoOp::RepoSeed(
            rid.to_owned(),
            self.repo_seeds.insert(rid.to_owned(), seed),
        ));
        if !self.active_packs.contains_key(rid) {
            self.active_packs.insert(rid.to_owned(), Default::default());
            undo.push(UndoOp::ActivePackRepoCreated(rid.to_owned()));
        }
        undo.push(UndoOp::RepoTaintEpoch(
            rid.to_owned(),
            self.repo_taint_epoch.insert(rid.to_owned(), 0),
        ));
        undo.push(UndoOp::TrainNextQadmId(
            rid.to_owned(),
            self.train.next_qadm_id.insert(rid.to_owned(), 1),
        ));
        Ok(())
    }

    pub(super) fn apply_enroll_principal(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            3,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 4 {
            return Err(CoreError::InvalidFrame(
                "EnrollPrincipal command body expects 4 fields".into(),
            ));
        }
        let pid = cb[0].as_text()?;
        validate_segment_id(pid)?;
        let akind = u8::try_from(cb[1].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid principal kind".into()))?;
        if akind > 2 {
            return Err(CoreError::InvalidFrame(
                "principal kind outside 0..=2".into(),
            ));
        }
        let root_sp = cb[2].as_text()?;
        validate_segment_id(root_sp)?;
        if self.identity.principal_kind.contains_key(pid)
            || self.identity.seen_global_ids.contains(pid)
        {
            return Err(CoreError::InvalidFrame(
                "duplicate Principal global ID".into(),
            ));
        }
        undo.snapshot_identity_once(self);
        self.identity.seen_global_ids.insert(pid.to_owned());
        if akind <= 1 {
            if root_sp != pid || cb[3].is_null() {
                return Err(CoreError::InvalidFrame(
                    "Human/Fleet principal must self-sponsor with initial_key".into(),
                ));
            }
            let kp = cb[3].as_array()?;
            if kp.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "initial_key must be [KeyId, VerifyingKey]".into(),
                ));
            }
            let kid = Digest::from_cbor(&kp[0])?;
            let vk = VerifyingKey::from_cbor(&kp[1])?;
            self.identity.register_key(&kid, vk)?;
            self.identity
                .principal_keys
                .entry(pid.to_owned())
                .or_default()
                .insert(kid);
        } else {
            if !matches!(self.identity.principal_kind.get(root_sp), Some(0 | 1))
                || self.identity.revoked_principals.contains(root_sp)
                || !cb[3].is_null()
            {
                return Err(CoreError::InvalidFrame(
                    "AgentActor must name live Human|Fleet sponsor and null initial_key".into(),
                ));
            }
            self.identity
                .principal_keys
                .entry(pid.to_owned())
                .or_default();
        }
        self.identity.principal_kind.insert(pid.to_owned(), akind);
        self.identity
            .principal_sponsor
            .insert(pid.to_owned(), root_sp.to_owned());
        Ok(())
    }

    pub(super) fn apply_rotate_key(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "RotateKey must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "RotateKey expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let outer = body[0].as_array()?;
        if outer.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "malformed RotateKey command".into(),
            ));
        }
        let inner_val = cbor_decode(outer[0].as_bytes()?)?;
        let inner_arr = inner_val.as_array()?;
        if inner_arr.len() != 7 {
            return Err(CoreError::InvalidFrame("malformed RotateKey inner".into()));
        }
        let op_pair = super::cbor_arr_exact(&inner_arr[6], 2, "RotateKey op")?;
        let op_body = super::cbor_arr_exact(&op_pair[1], 3, "RotateKey body")?;
        let sub_pair = super::cbor_arr_exact(&op_body[0], 2, "RotateKey subject")?;
        let sub_kind = u8::try_from(sub_pair[0].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid RotateKey subject_kind".into()))?;
        let sub_id = sub_pair[1].as_text()?;
        validate_segment_id(sub_id)?;
        if sub_kind > 3 {
            return Err(CoreError::InvalidFrame(
                "RotateKey subject_kind outside 0..=3".into(),
            ));
        }

        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            4,
            h_ep,
            h_clock,
            None,
            Some(SelfRotationSubject {
                owner_kind: sub_kind,
                owner_id: sub_id,
            }),
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "RotateKey body expects 3 fields".into(),
            ));
        }
        let add_pair = if cb[1].is_null() {
            None
        } else {
            let p = cb[1].as_array()?;
            if p.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "RotateKey add_key must be [KeyId, VerifyingKey]".into(),
                ));
            }
            Some((Digest::from_cbor(&p[0])?, VerifyingKey::from_cbor(&p[1])?))
        };
        let rev_kid = if cb[2].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&cb[2])?)
        };

        undo.snapshot_identity_once(self);
        if let Some((ref kid, ref vk)) = add_pair {
            self.identity.register_key(kid, vk.clone())?;
        }
        let target_set = match sub_kind {
            0 => self.identity.principal_keys.get_mut(sub_id),
            1 => self.identity.issuer_keys.get_mut(sub_id),
            2 => self.identity.runner_keys.get_mut(sub_id),
            3 => self.identity.node_keys.get_mut(sub_id),
            _ => unreachable!(),
        }
        .ok_or_else(|| CoreError::InvalidFrame("RotateKey unknown subject".into()))?;

        if let Some((kid, _)) = add_pair {
            target_set.insert(kid);
        }
        if let Some(rk) = rev_kid {
            if !target_set.contains(&rk) {
                return Err(CoreError::InvalidFrame(
                    "RotateKey revoking key not owned by subject".into(),
                ));
            }
            self.identity.revoked_keys.insert(rk);
        }
        let live_cnt = match sub_kind {
            0 => &self.identity.principal_keys[sub_id],
            1 => &self.identity.issuer_keys[sub_id],
            2 => &self.identity.runner_keys[sub_id],
            3 => &self.identity.node_keys[sub_id],
            _ => unreachable!(),
        }
        .iter()
        .filter(|k| !self.identity.revoked_keys.contains(*k))
        .count();
        if !(1..=8).contains(&live_cnt) {
            return Err(CoreError::InvalidFrame(
                "RotateKey must preserve 1..=8 active keys".into(),
            ));
        }
        Ok(())
    }

    pub(super) fn apply_enroll_issuer_or_node(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            5,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode body expects [kind, [id, kid, vk]]".into(),
            ));
        }
        let sk = cb[0].as_u64()?;
        let sb = cb[1].as_array()?;
        if sb.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "EnrollIssuerOrNode inner expects 3 fields".into(),
            ));
        }
        let eid = sb[0].as_text()?;
        validate_segment_id(eid)?;
        let kid = Digest::from_cbor(&sb[1])?;
        let vk = VerifyingKey::from_cbor(&sb[2])?;
        if self.identity.seen_global_ids.contains(eid) {
            return Err(CoreError::InvalidFrame(
                "duplicate EnrollIssuerOrNode global ID".into(),
            ));
        }
        undo.snapshot_identity_once(self);
        self.identity.seen_global_ids.insert(eid.to_owned());
        self.identity.register_key(&kid, vk)?;
        match sk {
            0 => {
                self.identity
                    .issuer_keys
                    .entry(eid.to_owned())
                    .or_default()
                    .insert(kid);
            }
            1 => {
                self.identity
                    .node_keys
                    .entry(eid.to_owned())
                    .or_default()
                    .insert(kid);
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown EnrollIssuerOrNode kind {sk}"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn apply_enroll_runner(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            6,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 5 {
            return Err(CoreError::InvalidFrame(
                "EnrollRunnerSigner body expects 5 fields".into(),
            ));
        }
        let run_id = cb[0].as_text()?;
        validate_segment_id(run_id)?;
        let rkid = Digest::from_cbor(&cb[1])?;
        let rvk = VerifyingKey::from_cbor(&cb[2])?;
        let plat = cb[3].as_text()?;
        validate_segment_id(plat)?;
        let assur = u8::try_from(cb[4].as_u64()?)
            .map_err(|_| CoreError::InvalidFrame("invalid assurance tier".into()))?;
        if assur > 1 || self.identity.seen_global_ids.contains(run_id) {
            return Err(CoreError::InvalidFrame(
                "invalid or duplicate EnrollRunnerSigner".into(),
            ));
        }
        undo.snapshot_identity_once(self);
        self.identity.seen_global_ids.insert(run_id.to_owned());
        self.identity.register_key(&rkid, rvk)?;
        self.identity
            .runner_keys
            .entry(run_id.to_owned())
            .or_default()
            .insert(rkid);
        self.identity
            .runner_info
            .insert(run_id.to_owned(), (plat.to_owned(), assur));
        self.identity
            .runner_repos
            .entry(run_id.to_owned())
            .or_default();
        Ok(())
    }

    pub(super) fn apply_set_access_grant(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "SetAccessGrant expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let outer = body[0].as_array()?;
        if outer.len() != 3 {
            return Err(CoreError::InvalidFrame(
                "malformed SetAccessGrant command".into(),
            ));
        }
        let inner_val = cbor_decode(outer[0].as_bytes()?)?;
        let inner_arr = super::cbor_arr_exact(&inner_val, 7, "SetAccessGrant inner")?;
        let op_pair = super::cbor_arr_exact(&inner_arr[6], 2, "SetAccessGrant op")?;
        let grant_pair = super::cbor_arr_exact(&op_pair[1], 2, "SetAccessGrant payload")?;
        let gk = grant_pair[0].as_u64()?;
        let gb = grant_pair[1].as_array()?;

        match gk {
            0 => {
                if gb.len() != 4 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetRole expects 4 fields".into(),
                    ));
                }
                let grant = gb[0].as_bool()?;
                let target_repo = if gb[1].is_null() {
                    None
                } else {
                    let r = gb[1].as_text()?;
                    validate_segment_id(r)?;
                    Some(r)
                };
                let pid = gb[2].as_text()?;
                validate_segment_id(pid)?;
                let role = RoleId::from_u8(
                    u8::try_from(gb[3].as_u64()?)
                        .map_err(|_| CoreError::InvalidFrame("RoleId out of range".into()))?,
                )?;
                if scope_repo != target_repo {
                    return Err(CoreError::InvalidFrame(
                        "SetRole scope_repo mismatch".into(),
                    ));
                }
                let allow_ra = if (role as u8) >= 2 { target_repo } else { None };
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    allow_ra,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(undo, scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.identity.principal_kind.contains_key(pid) {
                    return Err(CoreError::InvalidFrame("SetRole unknown principal".into()));
                }
                if let Some(r) = target_repo {
                    if !self.repos.contains(r) {
                        return Err(CoreError::InvalidFrame("SetRole unknown repo".into()));
                    }
                }
                undo.snapshot_identity_once(self);
                let set = self
                    .identity
                    .roles
                    .entry((target_repo.map(str::to_owned), pid.to_owned()))
                    .or_default();
                if grant {
                    set.insert(role as u8);
                } else {
                    set.remove(&(role as u8));
                    if target_repo.is_none()
                        && role == RoleId::GlobalAdmin
                        && self.identity.live_global_admins().is_empty()
                    {
                        return Err(CoreError::InvalidFrame(
                            "cannot remove last live GlobalAdmin".into(),
                        ));
                    }
                }
            }
            1 => {
                if gb.len() != 3 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetRunnerRepo expects 3 fields".into(),
                    ));
                }
                let allow = gb[0].as_bool()?;
                let rrepo = gb[1].as_text()?;
                validate_segment_id(rrepo)?;
                let run_id = gb[2].as_text()?;
                validate_segment_id(run_id)?;
                if scope_repo != Some(rrepo) {
                    return Err(CoreError::InvalidFrame(
                        "SetRunnerRepo scope_repo mismatch".into(),
                    ));
                }
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    Some(rrepo),
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(undo, scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.repos.contains(rrepo) || !self.identity.runner_keys.contains_key(run_id) {
                    return Err(CoreError::InvalidFrame(
                        "SetRunnerRepo unknown repo or runner".into(),
                    ));
                }
                undo.snapshot_identity_once(self);
                let set = self
                    .identity
                    .runner_repos
                    .entry(run_id.to_owned())
                    .or_default();
                if allow {
                    set.insert(rrepo.to_owned());
                } else {
                    set.remove(rrepo);
                }
            }
            2 => {
                if gb.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "SetAccessGrant::SetPrimaryBranch expects 2 fields".into(),
                    ));
                }
                let p_repo = gb[0].as_text()?;
                validate_segment_id(p_repo)?;
                let p_br = gb[1].as_text()?;
                validate_slash_id(p_br)?;
                if scope_repo != Some(p_repo) {
                    return Err(CoreError::InvalidFrame(
                        "SetPrimaryBranch scope_repo mismatch".into(),
                    ));
                }
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    &body[0],
                    7,
                    h_ep,
                    h_clock,
                    None,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(undo, scope_repo, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                if !self.repos.contains(p_repo)
                    || !self
                        .branch_tips
                        .contains_key(&(p_repo.to_owned(), p_br.to_owned()))
                {
                    return Err(CoreError::InvalidFrame(
                        "SetPrimaryBranch requires an existing landed branch".into(),
                    ));
                }
                let prev = self
                    .repo_primary_branch
                    .insert(p_repo.to_owned(), p_br.to_owned());
                undo.push(UndoOp::PrimaryBranch(p_repo.to_owned(), prev));
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown SetAccessGrant kind {gk}"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn apply_revoke_identity(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 1 {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity expects 1 SignedRootOperatorCommand".into(),
            ));
        }
        let cmd = verify_signed_admin_cmd(
            &self.identity,
            &body[0],
            8,
            h_ep,
            h_clock,
            None,
            None,
            verifier,
        )?;
        let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
        self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;

        let cb = cmd.cmd_body.as_array()?;
        if cb.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity body expects [subject, reason]".into(),
            ));
        }
        let reason = cb[1].as_text()?;
        if !(1..=1024).contains(&reason.len()) {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity reason must be 1..=1024 UTF-8 bytes".into(),
            ));
        }
        let subj = cb[0].as_array()?;
        if subj.len() != 2 {
            return Err(CoreError::InvalidFrame(
                "RevokeSubject expects [kind, target]".into(),
            ));
        }
        undo.snapshot_identity_once(self);
        match subj[0].as_u64()? {
            0 => {
                self.identity
                    .revoked_keys
                    .insert(Digest::from_cbor(&subj[1])?);
            }
            1 => {
                let p = subj[1].as_text()?;
                validate_segment_id(p)?;
                self.identity.revoked_principals.insert(p.to_owned());
            }
            2 => {
                let pair = subj[1].as_array()?;
                if pair.len() != 2 {
                    return Err(CoreError::InvalidFrame(
                        "RevokeIdentity Runner subject must be [runner_id, confirm_terminated]"
                            .into(),
                    ));
                }
                let r = pair[0].as_text()?;
                validate_segment_id(r)?;
                let _ = pair[1].as_bool()?;
                self.identity.revoked_runners.insert(r.to_owned());
            }
            3 => {
                let tid: [u8; 16] = subj[1].as_bytes()?.try_into().map_err(|_| {
                    CoreError::InvalidFrame("RevokeIdentity token_id must be 16 bytes".into())
                })?;
                self.identity.revoked_tokens.insert(tid);
            }
            4 => {
                let iss = subj[1].as_text()?;
                validate_segment_id(iss)?;
                self.identity.revoked_issuers.insert(iss.to_owned());
            }
            5 => {
                let node = subj[1].as_text()?;
                validate_segment_id(node)?;
                self.identity.revoked_nodes.insert(node.to_owned());
            }
            k => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown RevokeSubject kind {k}"
                )));
            }
        }
        if self.identity.live_global_admins().is_empty() {
            return Err(CoreError::InvalidFrame(
                "RevokeIdentity must preserve >= 1 live GlobalAdmin".into(),
            ));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_publish_checkpoint(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        verifier: &dyn PqcVerifier,
    ) -> Result<(u64, ReplayCheckpoint)> {
        if scope_repo.is_some() {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint must have scope_repo == null".into(),
            ));
        }
        let body = body_val.as_array()?;
        if body.len() != 6 {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint expects 6 fields".into(),
            ));
        }
        let cov_len = body[0].as_u64()?;
        if !(1..=ord).contains(&cov_len) {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint covered_log_len out of bounds".into(),
            ));
        }
        let tip_dig = Digest::from_cbor(&body[1])?;
        let compressed_digest = Digest::from_cbor(&body[2])?;
        let uncompressed_digest = Digest::from_cbor(&body[3])?;
        let cat_ms = body[4].as_u64()?;
        if cat_ms > h_clock {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint created_at_ms > frame journal_clock_ms".into(),
            ));
        }
        if self.frame_digests[(cov_len - 1) as usize] != tip_dig {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint tip_frame_digest mismatch".into(),
            ));
        }
        let adv_votes = body[5].as_array()?;
        if adv_votes.len() > 64 {
            return Err(CoreError::InvalidFrame(
                "PublishCheckpoint advance_votes exceeds 64".into(),
            ));
        }
        if !adv_votes.is_empty() {
            let need = self.identity.live_global_admins().len().clamp(1, 2);
            let mut voters = BTreeSet::new();
            for vcmd in adv_votes {
                let cmd = verify_signed_admin_cmd(
                    &self.identity,
                    vcmd,
                    9,
                    h_ep,
                    h_clock,
                    None,
                    None,
                    verifier,
                )?;
                let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
                self.record_idem(undo, None, &cmd.sponsor_id, &cmd.idem_key, req_h)?;
                let vc = cmd.cmd_body.as_array()?;
                if vc.len() != 2 || vc[0].as_u64()? != h_clock {
                    return Err(CoreError::InvalidFrame(
                        "AdvanceClock target_clock_ms mismatch".into(),
                    ));
                }
                let reason = vc[1].as_text()?;
                if !(1..=1024).contains(&reason.len()) {
                    return Err(CoreError::InvalidFrame(
                        "AdvanceClock reason must be 1..=1024 UTF-8 bytes".into(),
                    ));
                }
                voters.insert(cmd.sponsor_id);
            }
            if voters.len() < need {
                return Err(CoreError::InvalidSignature(
                    "AdvanceClock GlobalAdmin quorum not met".into(),
                ));
            }
        }
        Ok((
            cov_len,
            ReplayCheckpoint {
                position: undo.position,
                tip_frame_digest: tip_dig,
                compressed_digest,
                uncompressed_digest,
                created_at_ms: cat_ms,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_module_event(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_ep: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        frame_packs: &mut FramePackOverlay,
        verifier: &dyn PqcVerifier,
        members: Option<&dyn MemberStore>,
    ) -> Result<ModuleEventKey> {
        let body = body_val.as_array()?;
        let auth = module_auth(scope_repo, body)?;
        let m_ns = body[0].as_text()?;
        validate_segment_id(m_ns)?;
        let m_ver = body[1].as_u64()?;
        if m_ver > 65_535 {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent schema_ver exceeds u16".into(),
            ));
        }
        let m_key = body[2].as_text()?;
        validate_slash_id(m_key)?;
        let m_pay = body[3].as_bytes()?;
        if m_pay.len() > 65_536 {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent payload exceeds 64 KiB".into(),
            ));
        }
        if !m_pay.is_empty() {
            let _ = cbor_decode(m_pay)?;
        }
        let m_added = body[4].as_array()?;
        let m_retired = body[5].as_array()?;
        if m_added.len() > 128 || m_retired.len() > 256 {
            return Err(CoreError::InvalidPack(
                "ModuleEvent pack/retirement bounds violation".into(),
            ));
        }
        let m_idem = body[6].as_text()?;
        if !(1..=256).contains(&m_idem.len()) {
            return Err(CoreError::InvalidFrame(
                "ModuleEvent idem_key length out of bounds".into(),
            ));
        }
        if let ModuleAuth::Delegated {
            repo,
            chain,
            rules,
            signature,
        } = auth
        {
            let repo_alg = *self
                .repo_hash_algs
                .get(repo)
                .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
            let repo_seed = self.repo_seeds[repo];
            let sig = Signature::from_cbor(signature)?;
            let (req_verb, req_roles) = operation_permission(OperationKind::ModuleEvent);
            let verified = verify_token_chain(
                &self.identity,
                chain,
                rules,
                repo,
                &repo_seed,
                repo_alg,
                h_clock,
                Some(req_verb),
                verifier,
            )?;
            if !self
                .identity
                .has_any_role(Some(repo), &verified.sponsor_id, req_roles)
            {
                return Err(CoreError::InvalidSignature(
                    "ModuleEvent token sponsor lacks module role".into(),
                ));
            }
            let (_, holder_vk) = verified.leaf_holder.as_ref().ok_or_else(|| {
                CoreError::InvalidSignature("ModuleEvent leaf token missing holder_key".into())
            })?;
            let preimage = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Text(repo.to_owned()),
                body[0].clone(),
                body[1].clone(),
                body[2].clone(),
                body[3].clone(),
                body[4].clone(),
                body[5].clone(),
                body[6].clone(),
            ]))?;
            verifier.verify(holder_vk, domains::MOD_AUTH, &preimage, &sig)?;
            let req_h = domain_digest(repo_alg, domains::REQ, &preimage);
            self.record_idem(undo, Some(repo), &verified.actor_id, m_idem, req_h)?;
            for (tid, bytes) in verified.presented_tokens {
                let prev = self.identity.seen_presented_tokens.insert(tid, bytes);
                undo.push(UndoOp::PresentedToken(tid, prev));
            }
        } else {
            let pre = cbor_encode(&CborValue::Array(vec![
                CborValue::Uint(1),
                scope_repo.map_or(CborValue::Null, |r| CborValue::Text(r.to_owned())),
                body[0].clone(),
                body[2].clone(),
                body[6].clone(),
            ]))?;
            let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &pre);
            self.record_idem(undo, scope_repo, h_node, m_idem, req_h)?;
        }

        if let Some(repo) = scope_repo {
            if !self.repos.contains(repo) {
                return Err(CoreError::InvalidFrame(format!("unknown repo {repo:?}")));
            }
            let in_scope = filter_repo.is_none_or(|f| f == repo);
            let (parsed_rrefs, all_retired_members) = if !m_retired.is_empty() {
                self.validate_retired_pack_refs(
                    repo,
                    m_retired,
                    in_scope,
                    members,
                    "ConsolidatePacks",
                )?
            } else {
                (Vec::new(), BTreeSet::new())
            };

            if m_ns == "sys.packs"
                && !m_added.is_empty()
                && m_retired.is_empty()
                && (!self
                    .seed_volumes
                    .get(repo)
                    .is_some_and(|meter| meter.eligible())
                    || !frame_packs.seeds.insert(repo.to_owned()))
            {
                return Err(CoreError::InvalidPack(
                    "SeedPack requires 100 landings and 64 MiB of L0 since the previous seed"
                        .into(),
                ));
            }
            let own_added = self.register_added_packs(
                undo,
                repo,
                m_added,
                h_ep,
                ord,
                filter_repo,
                frame_packs,
                members,
            )?;

            if !parsed_rrefs.is_empty() {
                undo.push(UndoOp::TruncateRetiredRefs(self.retired_refs.len()));
                for rr in &parsed_rrefs {
                    let prev = self
                        .active_packs
                        .get_mut(repo)
                        .expect("exists")
                        .remove(&rr.physical_key);
                    undo.push(UndoOp::ActivePack(
                        repo.to_owned(),
                        rr.physical_key.clone(),
                        prev,
                    ));
                    let prev_ord = self.retired_at_ordinal.insert(rr.physical_key.clone(), ord);
                    undo.push(UndoOp::RetiredAtOrdinal(rr.physical_key.clone(), prev_ord));
                    self.retired_refs.push(rr.clone());
                }

                if in_scope {
                    if let Some(store) = members {
                        // This entry's retirements have left the active map but are
                        // not yet in the overlay. Restore only sibling retirements
                        // and hide sibling additions for the isolated closure check.
                        let isolated = self.pre_frame_pack_cut(repo, frame_packs, &own_added);
                        let empty_red = BTreeSet::new();
                        let excluded = self.live_redacted_by_repo.get(repo).unwrap_or(&empty_red);
                        verify_pack_rewrite_closure(
                            store,
                            repo,
                            ord,
                            &parsed_rrefs,
                            &all_retired_members,
                            excluded,
                            &isolated,
                            "ConsolidatePacks",
                        )?;
                        if frame_packs.retired_by_repo.contains_key(repo) {
                            frame_packs.multiple_rewrites.insert(repo.to_owned());
                        }
                    }
                }
                frame_packs
                    .retired_by_repo
                    .entry(repo.to_owned())
                    .or_default()
                    .extend(parsed_rrefs.into_iter().map(|rr| rr.physical_key));
            }
        }
        Ok((
            scope_repo.map(str::to_owned),
            m_ns.to_owned(),
            m_key.to_owned(),
        ))
    }
}
