//! `RedactContent` (`tag = 20`) replay handler, including full Pass 2 `RetiredWidx` persistence,
//! redactable-kind enforcement, landed `.wvn/policy.cbor` protection, surviving-pack erasure
//! proof, and 100% non-redacted member survival verification (`PS-MUT-GC-01`).

use std::collections::BTreeSet;

use wvn_cas::{MemberKind, RedactedDigestEntry, RetiredPackRef};
use wvn_core::bounds::BoundedSqlInt;
use wvn_core::cbor::{CborValue, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::SegmentId;

use crate::auth::verify_signed_admin_cmd;
use crate::content::{FlatEntry, MemberStore, PackCut, PackMemberSet, is_redactable_kind};

use super::undo::{UndoLog, UndoOp};
use super::{FramePackOverlay, JournalReplayState};

/// Shared historical pack-rewrite closure validator used by both `RedactContent` (`tag = 20`)
/// and `ModuleEvent("sys.packs", "ConsolidatePacks")` (`tag = 21`) (`PS-MUT-GC-01`, `PS-WIRE-MOD-01`).
///
/// Enforces:
/// 1. Every `RetiredWidx` (`kind = 16`) for every retired pack is persisted in `cur_active` at `ord`.
/// 2. 100% of retired members NOT in `excluded_digests` survive in `cur_active` at `ord`.
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_pack_rewrite_closure(
    store: &dyn MemberStore,
    repo: &str,
    ord: u64,
    retired_refs: &[RetiredPackRef],
    retired_members: &PackMemberSet,
    excluded_digests: &BTreeSet<Vec<u8>>,
    cur_active: &PackCut<'_>,
    op_label: &str,
) -> Result<()> {
    for rr in retired_refs {
        if !store.member_in_cut(
            repo,
            rr.widx_digest.bytes(),
            MemberKind::RetiredWidx,
            ord,
            cur_active,
        ) {
            return Err(CoreError::InvalidPack(format!(
                "{op_label} failed to persist RetiredWidx (kind=16) in active TreePack"
            )));
        }
    }
    for (m_r, k_r) in retired_members {
        if excluded_digests.contains(m_r) {
            continue;
        }
        if !store.member_in_cut(repo, m_r, *k_r, ord, cur_active) {
            return Err(CoreError::InvalidPack(format!(
                "{op_label} dropped live non-redacted member from active closure"
            )));
        }
    }
    Ok(())
}

impl JournalReplayState {
    /// Validate every `RetiredPackRef` against currently active packs and (in Pass 2) check its
    /// archived `RetiredWidx` member count and collect the union of all retired members.
    pub(super) fn validate_retired_pack_refs(
        &self,
        repo: &str,
        ret_refs: &[CborValue],
        in_scope: bool,
        members: Option<&dyn MemberStore>,
        op_label: &str,
    ) -> Result<(Vec<RetiredPackRef>, PackMemberSet)> {
        let mut parsed_rrefs = Vec::with_capacity(ret_refs.len());
        let mut all_retired_members: PackMemberSet = BTreeSet::new();
        let mut seen_keys = BTreeSet::new();
        for rr_val in ret_refs {
            let rr = RetiredPackRef::from_cbor(rr_val)?;
            if rr.repo_id.as_str() != repo {
                return Err(CoreError::InvalidPack(format!(
                    "{op_label} RetiredPackRef cross-repo mismatch"
                )));
            }
            if !seen_keys.insert(rr.physical_key.clone()) {
                return Err(CoreError::InvalidPack(format!(
                    "{op_label} duplicate RetiredPackRef {:?}",
                    rr.physical_key
                )));
            }
            let apm = self
                .active_packs
                .get(repo)
                .and_then(|m| m.get(&rr.physical_key))
                .ok_or_else(|| {
                    CoreError::InvalidPack(format!(
                        "{op_label} retiring non-active pack {:?}",
                        rr.physical_key
                    ))
                })?;
            if (rr.pack_kind, rr.hash_alg, &rr.widx_digest)
                != (apm.pack_kind, apm.hash_alg, &apm.widx_digest)
            {
                return Err(CoreError::InvalidPack(format!(
                    "{op_label} RetiredPackRef widx_digest disagrees with CatalogedPackMeta"
                )));
            }
            if in_scope {
                if let Some(store) = members {
                    if let Some(st_mset) = store.pack_member_set(repo, &rr.physical_key)? {
                        if st_mset.len() != apm.entry_count as usize {
                            return Err(CoreError::InvalidPack(format!(
                                "{op_label} RetiredWidx entry_count mismatch"
                            )));
                        }
                        all_retired_members.extend(st_mset);
                    } else {
                        return Err(CoreError::InvalidPack(format!(
                            "{op_label} missing RetiredWidx member set for retired pack {:?}",
                            rr.physical_key
                        )));
                    }
                }
            }
            parsed_rrefs.push(rr);
        }
        Ok((parsed_rrefs, all_retired_members))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_redact_content(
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
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("RedactContent requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let body = body_val.as_array()?;
        if body.len() != 5 {
            return Err(CoreError::InvalidFrame(
                "RedactContent expects 5 fields".into(),
            ));
        }
        let t_mids = body[0].as_array()?;
        let rep_packs = body[1].as_array()?;
        let ret_refs = body[2].as_array()?;
        let rcode = body[3].as_u64()?;
        let votes = body[4].as_array()?;
        if rcode > 3
            || !(1..=256).contains(&t_mids.len())
            || !(1..=64).contains(&rep_packs.len())
            || !(1..=256).contains(&ret_refs.len())
            || !(1..=64).contains(&votes.len())
        {
            return Err(CoreError::InvalidFrame(
                "RedactContent bounds violation".into(),
            ));
        }
        let expected_vote_body = cbor_encode(&CborValue::Array(vec![
            CborValue::Text(repo.to_owned()),
            body[0].clone(),
            body[1].clone(),
            body[2].clone(),
            body[3].clone(),
        ]))?;
        let need = self.identity.live_global_admins().len().clamp(1, 2);
        let mut voters = BTreeSet::new();
        for vcmd in votes {
            let cmd = verify_signed_admin_cmd(
                &self.identity,
                vcmd,
                20,
                h_ep,
                h_clock,
                None,
                None,
                verifier,
            )?;
            if cbor_encode(&cmd.cmd_body)? != expected_vote_body {
                return Err(CoreError::InvalidSignature(
                    "RedactContent vote payload mismatch".into(),
                ));
            }
            let req_h = domain_digest(HashAlg::Blake3_256, domains::REQ, &cmd.cmd_cbor);
            self.record_idem(undo, Some(repo), &cmd.sponsor_id, &cmd.idem_key, req_h)?;
            voters.insert(cmd.sponsor_id);
        }
        if voters.len() < need {
            return Err(CoreError::InvalidSignature(
                "RedactContent GlobalAdmin quorum not met".into(),
            ));
        }

        let mut parsed_targets: Vec<Digest> = Vec::with_capacity(t_mids.len());
        let mut red_bytes_set: BTreeSet<Vec<u8>> = BTreeSet::new();
        for tm_val in t_mids {
            let tm = Digest::from_cbor(tm_val)?;
            if tm.alg() != repo_alg {
                return Err(CoreError::InvalidPack(
                    "RedactContent target HashAlg mismatch".into(),
                ));
            }
            red_bytes_set.insert(tm.bytes().to_vec());
            parsed_targets.push(tm);
        }

        let in_scope = filter_repo.is_none_or(|f| f == repo);
        let (parsed_rrefs, all_retired_members) =
            self.validate_retired_pack_refs(repo, ret_refs, in_scope, members, "RedactContent")?;

        for pm_val in rep_packs {
            let pm = self.register_added_pack(
                undo,
                repo,
                pm_val,
                h_ep,
                ord,
                filter_repo,
                frame_packs,
                members,
            )?;
            if in_scope {
                if let Some(store) = members {
                    if let Some(rep_mset) = store.pack_member_set(repo, &pm.physical_key)? {
                        for (mid, _) in &rep_mset {
                            if red_bytes_set.contains(mid) {
                                return Err(CoreError::InvalidPack(
                                    "replacement pack still contains redacted target".into(),
                                ));
                            }
                        }
                    }
                }
            }
        }

        undo.push(UndoOp::TruncateRetiredRefs(self.retired_refs.len()));
        for rr in &parsed_rrefs {
            if let Some(m) = self.active_packs.get_mut(repo) {
                let prev = m.remove(&rr.physical_key);
                undo.push(UndoOp::ActivePack(
                    repo.to_owned(),
                    rr.physical_key.clone(),
                    prev,
                ));
            }
            frame_packs
                .retired_by_repo
                .entry(repo.to_owned())
                .or_default()
                .insert(rr.physical_key.clone());
            let prev_ord = self.retired_at_ordinal.insert(rr.physical_key.clone(), ord);
            undo.push(UndoOp::RetiredAtOrdinal(rr.physical_key.clone(), prev_ord));
            self.retired_refs.push(rr.clone());
        }

        // Full Pass 2 RedactContent surviving-closure & RetiredWidx verification (`PS-MUT-GC-01`).
        if in_scope {
            if let Some(store) = members {
                let cur_active = PackCut::from_active_map(self.active_packs.get(repo));

                // 1 & 3. Shared RetiredWidx persistence + 100% non-redacted survival check.
                let mut excluded = red_bytes_set.clone();
                if let Some(prev_red) = self.live_redacted_by_repo.get(repo) {
                    excluded.extend(prev_red.iter().cloned());
                }
                verify_pack_rewrite_closure(
                    store,
                    repo,
                    ord,
                    &parsed_rrefs,
                    &all_retired_members,
                    &excluded,
                    &cur_active,
                    "RedactContent",
                )?;

                // 2. Verify every target digest: present in retired packs, strictly DataPack kind,
                //    not landed `.wvn/policy.cbor`, absent from every surviving/active pack.
                for tm in &parsed_targets {
                    let tb = tm.bytes();
                    let mut hit_any = false;
                    for (m_r, k_r) in &all_retired_members {
                        if m_r.as_slice() == tb {
                            hit_any = true;
                            if !is_redactable_kind(*k_r) {
                                return Err(CoreError::InvalidPack(format!(
                                    "RedactContent forbidden on non-DataPack kind {:?}",
                                    k_r
                                )));
                            }
                        }
                    }
                    if !hit_any {
                        return Err(CoreError::InvalidPack(
                            "RedactContent target absent from retired packs".into(),
                        ));
                    }
                    if let Some(landed_revs) = self.all_landed_in_repo.get(repo) {
                        for b_rev in landed_revs {
                            if let Some(rev) = self.revisions.get(&(repo.to_owned(), b_rev.clone()))
                            {
                                if let Some(FlatEntry::File(pf)) =
                                    rev.flat_files.get(".wvn/policy.cbor")
                                {
                                    if pf.blob_id.bytes() == tb {
                                        return Err(CoreError::InvalidPack(
                                            "RedactContent forbidden on landed .wvn/policy.cbor"
                                                .into(),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    if let Some(active_map) = self.active_packs.get(repo) {
                        for pk in active_map.keys() {
                            if let Some(pmset) = store.pack_member_set(repo, pk)? {
                                for (m_s, k_s) in &pmset {
                                    if m_s.as_slice() == tb {
                                        if !is_redactable_kind(*k_s) {
                                            return Err(CoreError::InvalidPack(format!(
                                                "RedactContent forbidden on protected kind {:?}",
                                                k_s
                                            )));
                                        }
                                        return Err(CoreError::InvalidPack(
                                            "redacted target still physically present in surviving pack"
                                                .into(),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let repo_seg = SegmentId::parse(repo)?;
        let ord_sql = BoundedSqlInt::new(ord)?;
        undo.push(UndoOp::TruncateRedactedLog(self.redacted_log.len()));
        for tm in parsed_targets {
            if self.revisions.contains_key(&(repo.to_owned(), tm.clone()))
                || self
                    .settlements
                    .contains_key(&(repo.to_owned(), tm.clone()))
                || self.receipts.contains_key(&(repo.to_owned(), tm.clone()))
            {
                return Err(CoreError::InvalidPack(
                    "RedactContent forbidden on RevisionHeader, Settlement, or Receipt".into(),
                ));
            }
            let tb = tm.bytes().to_vec();
            let existed = !self
                .live_redacted_by_repo
                .entry(repo.to_owned())
                .or_default()
                .insert(tb.clone());
            undo.push(UndoOp::LiveRedacted(repo.to_owned(), tb, existed));
            self.redacted_log.push(RedactedDigestEntry {
                repo_id: repo_seg.clone(),
                digest: tm,
                redacted_at_ordinal: ord_sql,
            });
        }
        let prev_taint = self.repo_taint_epoch.get(repo).copied();
        let next_taint = prev_taint.unwrap_or(0) + 1;
        self.repo_taint_epoch.insert(repo.to_owned(), next_taint);
        undo.push(UndoOp::RepoTaintEpoch(repo.to_owned(), prev_taint));
        Ok(())
    }
}
