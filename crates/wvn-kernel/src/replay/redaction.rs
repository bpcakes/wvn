//! `RedactContent` (`tag = 20`) replay handler, including full Pass 2 `RetiredWidx` persistence,
//! redactable-kind enforcement, landed `.wvn/policy.cbor` protection, surviving-pack erasure
//! proof, and 100% non-redacted member survival verification (`PS-MUT-GC-01`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::{MemberKind, RedactedDigestEntry, RetiredPackRef};
use wvn_core::bounds::BoundedSqlInt;
use wvn_core::cbor::{CborValue, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::SegmentId;

use crate::auth::verify_signed_admin_cmd;
use crate::content::{FlatEntry, MemberStore, PackMemberSet, is_redactable_kind};

use super::JournalReplayState;
use super::undo::{UndoLog, UndoOp};

impl JournalReplayState {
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
        _pre_pack_keys: &BTreeMap<String, BTreeSet<String>>,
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
        let mut parsed_rrefs = Vec::with_capacity(ret_refs.len());
        let mut all_retired_members: PackMemberSet = BTreeSet::new();
        for rr_val in ret_refs {
            let rr = RetiredPackRef::from_cbor(rr_val)?;
            if rr.repo_id.as_str() != repo {
                return Err(CoreError::InvalidPack(
                    "RedactContent RetiredPackRef cross-repo mismatch".into(),
                ));
            }
            let apm = self
                .active_packs
                .get(repo)
                .and_then(|m| m.get(&rr.physical_key))
                .ok_or_else(|| {
                    CoreError::InvalidPack(format!(
                        "RedactContent retiring non-active pack {:?}",
                        rr.physical_key
                    ))
                })?;
            if (rr.pack_kind, rr.hash_alg, &rr.widx_digest)
                != (apm.pack_kind, apm.hash_alg, &apm.widx_digest)
            {
                return Err(CoreError::InvalidPack(
                    "RedactContent RetiredPackRef widx_digest disagrees with CatalogedPackMeta"
                        .into(),
                ));
            }
            if in_scope {
                if let Some(store) = members {
                    if let Some(st_mset) = store.pack_member_set(repo, &rr.physical_key)? {
                        if st_mset.len() != apm.entry_count as usize {
                            return Err(CoreError::InvalidPack(
                                "RedactContent RetiredWidx entry_count mismatch".into(),
                            ));
                        }
                        all_retired_members.extend(st_mset);
                    } else {
                        return Err(CoreError::InvalidPack(format!(
                            "RedactContent missing RetiredWidx member set for retired pack {:?}",
                            rr.physical_key
                        )));
                    }
                }
            }
            parsed_rrefs.push(rr);
        }

        for pm_val in rep_packs {
            self.register_added_pack(undo, repo, pm_val, h_ep)?;
            if in_scope {
                if let Some(store) = members {
                    let pk = pm_val.as_array()?[0].as_text()?;
                    if let Some(rep_mset) = store.pack_member_set(repo, pk)? {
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
            let prev_ord = self.retired_at_ordinal.insert(rr.physical_key.clone(), ord);
            undo.push(UndoOp::RetiredAtOrdinal(rr.physical_key.clone(), prev_ord));
            self.retired_refs.push(rr.clone());
        }

        // Full Pass 2 RedactContent surviving-closure & RetiredWidx verification (`PS-MUT-GC-01`).
        if in_scope {
            if let Some(store) = members {
                let cur_active_keys: BTreeSet<String> = self
                    .active_packs
                    .get(repo)
                    .map(|m| m.keys().cloned().collect())
                    .unwrap_or_default();

                // 1. Every RetiredWidx (kind = 16) MUST be persisted in `cur_active_keys`.
                for rr in &parsed_rrefs {
                    if !store.member_in_cut(
                        repo,
                        rr.widx_digest.bytes(),
                        MemberKind::RetiredWidx,
                        ord,
                        &cur_active_keys,
                    ) {
                        return Err(CoreError::InvalidPack(
                            "RedactContent failed to persist RetiredWidx (kind=16) in active TreePack"
                                .into(),
                        ));
                    }
                }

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
                    for pk in &cur_active_keys {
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

                // 3. Verify 100% of non-redacted members from retired packs survive in `cur_active_keys`.
                for (m_r, k_r) in &all_retired_members {
                    if red_bytes_set.contains(m_r) {
                        continue;
                    }
                    if !store.member_in_cut(repo, m_r, *k_r, ord, &cur_active_keys) {
                        return Err(CoreError::InvalidPack(
                            "RedactContent dropped non-redacted member from active closure".into(),
                        ));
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
