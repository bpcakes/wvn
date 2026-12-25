//! Revision publication (`tag = 10`) and Change lifecycle (`tag = 11`) handlers,
//! including full Pass 2 `PS-CORE-05` tree/blob/FileChangeSet/policy/write-lane/autonomous
//! content verification.

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::MemberKind;
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, PqcVerifier};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{CapabilityVerb, validate_segment_id, validate_slash_id};
use wvn_core::merge::clean_auto_restack_3way;

use crate::auth::{
    OperationKind, VerifiedCallerAuth, leaf_token_has_verb, operation_permission, path_rule_prefix,
    verify_caller_auth,
};
use crate::content::{
    FlatEntry, MemberStore, PackCut, apply_file_changes, decode_file_change_set,
    resolve_flat_file_bytes, resolve_member_checked, resolve_whole_or_chunked_blob, seg_glob_match,
    validate_intent_prose, validate_provenance_record, validate_salted_bytes_blob,
    validate_salted_text_blob, verify_tree_closure,
};
use crate::evidence::{CheckEvalCtx, check_satisfied_11};
use crate::policy::{cbor_text_map, effective_policy_from_tree};
use crate::train::{ChangeRecord, ChangeStatus};

use super::undo::{UndoLog, UndoOp};
use super::{ChangeAuthorSet, FramePackOverlay, JournalReplayState, ReplayRevision};

impl JournalReplayState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_publish_revision(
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
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("PublishRevision requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 13 {
            return Err(CoreError::InvalidFrame(
                "PublishRevision expects 13 fields".into(),
            ));
        }
        let chg = body[0].as_text()?;
        validate_segment_id(chg)?;
        let rev_id = Digest::from_cbor(&body[1])?;
        let tree_id = Digest::from_cbor(&body[2])?;
        let intent_id = Digest::from_cbor(&body[3])?;
        if rev_id.alg() != repo_alg || tree_id.alg() != repo_alg || intent_id.alg() != repo_alg {
            return Err(CoreError::InvalidFrame(
                "PublishRevision digest HashAlg disagrees with repository".into(),
            ));
        }
        let mut exp_heads = Vec::new();
        for h in body[4].as_array()? {
            exp_heads.push(Digest::from_cbor(h)?);
        }
        let mut new_heads = Vec::new();
        for h in body[5].as_array()? {
            new_heads.push(Digest::from_cbor(h)?);
        }
        if !(1..=16).contains(&new_heads.len()) {
            return Err(CoreError::InvalidFrame(
                "PublishRevision new_heads out of 1..=16".into(),
            ));
        }
        let new_st_u64 = body[6].as_u64()?;
        let new_st = parse_change_status(new_st_u64)?;
        if new_heads.len() > 1 {
            if !matches!(
                new_st,
                ChangeStatus::Wip | ChangeStatus::Ready | ChangeStatus::Divergent
            ) {
                return Err(CoreError::InvalidFrame(
                    "PublishRevision with > 1 head must have new_status in {Wip, Ready, Divergent}"
                        .into(),
                ));
            }
        } else if !matches!(new_st, ChangeStatus::Wip | ChangeStatus::Ready) {
            return Err(CoreError::InvalidFrame(
                "PublishRevision with 1 head must have new_status in {Wip, Ready}".into(),
            ));
        }
        let added = body[7].as_array()?;
        if !(1..=256).contains(&added.len()) {
            return Err(CoreError::InvalidPack(
                "PublishRevision added_packs must contain 1..=256 packs".into(),
            ));
        }
        let actor = body[8].as_text()?;
        let sponsor = body[9].as_text()?;
        validate_segment_id(actor)?;
        validate_segment_id(sponsor)?;
        if self.identity.revoked_principals.contains(sponsor) && sponsor != h_node {
            return Err(CoreError::InvalidSignature(
                "PublishRevision sponsor revoked".into(),
            ));
        }
        let idem_k = body[10].as_text()?;
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 10, body, actor, idem_k, &body[11])?;

        // Register entry's added packs in `frame_packs` so sibling entries stay isolated while
        // this entry sees `pre_frame_active_packs ∪ own_added`.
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
            let is_cauth_auto = body[12]
                .as_array()
                .is_ok_and(|a| a.first().and_then(|v| v.as_u64().ok()) == Some(2));
            let (req_verb, req_roles) = operation_permission(OperationKind::PublishRevision {
                is_reconcile: false,
            });
            let auth = verify_caller_auth(
                &self.identity,
                repo,
                &repo_seed,
                repo_alg,
                10,
                actor,
                sponsor,
                idem_k,
                &rhash,
                &body[12],
                h_clock,
                req_verb,
                req_roles,
                is_cauth_auto,
                h_node,
                verifier,
            )?;
            self.record_presented_tokens(undo, &auth);
            return Ok(());
        }

        // Full content-aware Pass 2 verification when `MemberStore` is provided.
        if let Some(store) = members {
            return self.apply_publish_revision_full(
                undo,
                repo,
                repo_alg,
                &repo_seed,
                chg,
                rev_id,
                tree_id,
                intent_id,
                &exp_heads,
                new_heads,
                new_st,
                actor,
                sponsor,
                idem_k,
                &rhash,
                &body[12],
                ord,
                h_clock,
                h_node,
                frame_packs,
                &own_added,
                verifier,
                store,
            );
        }

        // Pass 1 structural-only path (no `MemberStore`).
        let is_reconcile = exp_heads.len() >= 2 && new_heads.len() == 1;
        let (req_verb, req_roles) =
            operation_permission(OperationKind::PublishRevision { is_reconcile });
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            10,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[12],
            h_clock,
            req_verb,
            req_roles,
            true,
            h_node,
            verifier,
        )?;
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        self.record_presented_tokens(undo, &auth);

        undo.snapshot_train_change(self, repo, chg);
        self.train
            .on_publish_revision(repo, chg, &exp_heads, new_heads, new_st, is_writer_auto)?;
        if !is_writer_auto {
            self.queue_caller_reads
                .retain(|(r, _, c), _| !(r == repo && c == chg));
            self.record_change_author(undo, repo, chg, actor, sponsor, "", &auth);
        }
        let rkey = (repo.to_owned(), rev_id.clone());
        let prev_rev = self.revisions.insert(
            rkey.clone(),
            ReplayRevision {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                base_revision: None,
                base_tree: None,
                parent_revisions: Vec::new(),
                tree_id,
                flat_files: BTreeMap::new(),
                intent_id,
                description_blob: None,
                origin: 1,
                has_conflicts: false,
                total_dirs: 1,
                actor_id: actor.to_owned(),
                sponsor_id: sponsor.to_owned(),
                thread_id: String::new(),
                created_at_ms: h_clock,
                published_ordinal: ord,
            },
        );
        undo.push(UndoOp::Revision(rkey, prev_rev));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_publish_revision_full(
        &mut self,
        undo: &mut UndoLog,
        repo: &str,
        repo_alg: HashAlg,
        repo_seed: &[u8; 32],
        chg: &str,
        rev_id: Digest,
        tree_id: Digest,
        intent_id: Digest,
        exp_heads: &[Digest],
        new_heads: Vec<Digest>,
        new_st: ChangeStatus,
        actor: &str,
        sponsor: &str,
        idem_k: &str,
        rhash: &Digest,
        cauth_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        frame_packs: &FramePackOverlay,
        own_added: &[String],
        verifier: &dyn PqcVerifier,
        store: &dyn MemberStore,
    ) -> Result<()> {
        let existing_chg = self.train.changes.get(&(repo.to_owned(), chg.to_owned()));
        let cur_heads = existing_chg.map_or(&[][..], |c| c.heads.as_slice());
        if exp_heads != cur_heads {
            return Err(CoreError::protocol(
                "ERR_EXPECTED_HEADS_MISMATCH",
                "PublishRevision expected_heads mismatch",
            ));
        }

        let vis_pks = self.pre_frame_pack_cut(repo, frame_packs, own_added);
        let live_red = self.live_redacted_by_repo.get(repo);
        let rev_raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &rev_id,
            MemberKind::RevisionHeader,
            ord,
            &vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing RevisionHeader member".into()))?;
        let rev_val = cbor_decode(&rev_raw)?;
        let rev_hdr = rev_val.as_array()?;
        if rev_hdr.len() != 13 {
            return Err(CoreError::InvalidPack(
                "RevisionHeader must have 13 fields".into(),
            ));
        }
        if rev_hdr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack(
                "RevisionHeader.version must be 1".into(),
            ));
        }
        let r_repo = rev_hdr[1].as_text()?;
        let r_chg = rev_hdr[2].as_text()?;
        let r_base = if rev_hdr[3].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&rev_hdr[3])?)
        };
        let mut r_parents = Vec::new();
        for pr in rev_hdr[4].as_array()? {
            r_parents.push(Digest::from_cbor(pr)?);
        }
        let r_fcset = &rev_hdr[5];
        let r_tree = Digest::from_cbor(&rev_hdr[6])?;
        let r_intent = Digest::from_cbor(&rev_hdr[7])?;
        let _r_is_btip = rev_hdr[8].as_bool()?;
        let r_orig = u8::try_from(rev_hdr[9].as_u64()?)
            .map_err(|_| CoreError::InvalidPack("invalid RevisionHeader.origin".into()))?;
        if r_orig > 6 {
            return Err(CoreError::InvalidPack(
                "RevisionHeader.origin outside 0..=6".into(),
            ));
        }
        let r_desc_blob = if rev_hdr[10].is_null() {
            None
        } else {
            Some(Digest::from_cbor(&rev_hdr[10])?)
        };
        let r_prov_val = &rev_hdr[11];
        let r_prov = r_prov_val.as_array()?;
        let r_cat = rev_hdr[12].as_u64()?;
        if !(1..=h_clock).contains(&r_cat) {
            return Err(CoreError::InvalidPack(
                "RevisionHeader.created_at_ms outside 1..=journal_clock_ms".into(),
            ));
        }
        if r_repo != repo
            || r_chg != chg
            || r_tree != tree_id
            || r_intent != intent_id
            || r_prov.len() != 8
            || r_prov[0].as_text()? != actor
            || r_prov[2].as_text()? != sponsor
        {
            return Err(CoreError::InvalidPack(
                "RevisionHeader disagrees with PublishRevision log entry".into(),
            ));
        }

        let allow_pub_auto = matches!(r_orig, 3 | 5)
            && existing_chg.is_some_and(|c| {
                exp_heads.len() == 1
                    && !matches!(c.status, ChangeStatus::Landed | ChangeStatus::Abandoned)
            });
        let is_cauth_auto = cauth_val
            .as_array()
            .is_ok_and(|a| a.first().and_then(|v| v.as_u64().ok()) == Some(2));
        let want_sp_kind = if is_cauth_auto && allow_pub_auto {
            None
        } else {
            self.identity.principal_kind.get(sponsor).copied()
        };
        validate_provenance_record(r_prov_val, Some(actor), Some(sponsor), want_sp_kind, None)?;
        let r_thread = r_prov[5].as_text()?;

        for pr in &r_parents {
            if !self.revisions.contains_key(&(repo.to_owned(), pr.clone())) {
                return Err(CoreError::InvalidPack(
                    "RevisionHeader.parent_revisions references unknown Revision".into(),
                ));
            }
        }
        let parent_set: BTreeSet<&Digest> = r_parents.iter().collect();
        let exp_set: BTreeSet<&Digest> = exp_heads.iter().collect();
        if r_orig == 4 {
            if exp_heads.len() < 2
                || !exp_set.is_subset(&parent_set)
                || new_heads.len() != 1
                || new_heads[0] != rev_id
            {
                return Err(CoreError::InvalidPack(
                    "HeadReconcile must consume all >= 2 live heads into sole [revision_id]".into(),
                ));
            }
        } else {
            let replaced_cnt = exp_set.intersection(&parent_set).count();
            if replaced_cnt > 1 {
                return Err(CoreError::InvalidPack(
                    "replacing > 1 live head requires RevisionOrigin::HeadReconcile (origin == 4)"
                        .into(),
                ));
            }
            let mut surviving: Vec<Digest> = exp_heads
                .iter()
                .filter(|eh| !parent_set.contains(eh))
                .cloned()
                .collect();
            surviving.push(rev_id.clone());
            let mut keyed: Vec<(Vec<u8>, Digest)> = Vec::with_capacity(surviving.len());
            for h in surviving {
                keyed.push((cbor_encode(&h.to_cbor())?, h));
            }
            keyed.sort_by(|a, b| a.0.cmp(&b.0));
            let mut dedup: Vec<Digest> = Vec::with_capacity(keyed.len());
            let mut prev_enc: Option<Vec<u8>> = None;
            for (enc, h) in keyed {
                if prev_enc.as_ref() != Some(&enc) {
                    prev_enc = Some(enc);
                    dedup.push(h);
                }
            }
            if new_heads != dedup {
                return Err(CoreError::InvalidPack(
                    "PublishRevision new_heads dropped concurrent head without HeadReconcile"
                        .into(),
                ));
            }
        }

        let (req_verb, req_roles) = operation_permission(OperationKind::PublishRevision {
            is_reconcile: r_orig == 4,
        });
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            repo_seed,
            repo_alg,
            10,
            actor,
            sponsor,
            idem_k,
            rhash,
            cauth_val,
            h_clock,
            req_verb,
            req_roles,
            allow_pub_auto,
            h_node,
            verifier,
        )?;
        if let VerifiedCallerAuth::DelegatedToken(ref tok) = auth {
            if r_thread != tok.thread_id {
                return Err(CoreError::InvalidSignature(
                    "RevisionHeader.provenance.thread_id disagrees with capability token thread_id"
                        .into(),
                ));
            }
        }
        self.record_presented_tokens(undo, &auth);
        let vis_pks = &self.pre_frame_pack_cut(repo, frame_packs, own_added);
        let live_red = self.live_redacted_by_repo.get(repo);

        // Decode FileChangeSet (inline or paged kind = 15) and verify full Tree closure + delta.
        let fc_pairs =
            decode_file_change_set(store, live_red, repo, repo_alg, r_fcset, ord, vis_pks)?;
        let (base_tree_id, base_flat) = if let Some(ref b_rev) = r_base {
            let brec = self
                .revisions
                .get(&(repo.to_owned(), b_rev.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidPack("RevisionHeader.base_revision unknown".into())
                })?;
            (Some(brec.tree_id.clone()), brec.flat_files.clone())
        } else {
            (None, BTreeMap::new())
        };

        let closure = verify_tree_closure(
            store, live_red, repo, repo_alg, &tree_id, ord, vis_pks, true, false,
        )?;
        let (expected_flat, touched_paths) = apply_file_changes(
            store,
            live_red,
            repo,
            repo_alg,
            &base_flat,
            &fc_pairs,
            ord,
            vis_pks,
            |from_rev: &Digest, from_path: &str| {
                self.revisions
                    .get(&(repo.to_owned(), from_rev.clone()))
                    .is_some_and(|r| r.flat_files.contains_key(from_path))
            },
        )?;
        if expected_flat != closure.flat_files {
            return Err(CoreError::InvalidPack(
                "ApplyFileChanges(base_tree, file_changes) disagrees with RevisionHeader.tree_id"
                    .into(),
            ));
        }

        // Validate `.wvn/policy.cbor` (and `.wvn/policy.toml` unless Wip checkpoint) at publication.
        let _ = effective_policy_from_tree(
            store,
            live_red,
            repo,
            repo_alg,
            &closure.flat_files,
            ord,
            vis_pks,
            true,
            r_orig == 0 && new_st == ChangeStatus::Wip,
        )?;

        // Delegated token write-lane out-of-lane 3-way preservation (`PS-MUT-PUB-01`).
        if let VerifiedCallerAuth::DelegatedToken(ref tok) = auth {
            self.verify_delegated_write_lane(
                store,
                repo,
                repo_alg,
                &tok.allow_paths,
                &tok.deny_paths,
                exp_heads,
                &r_parents,
                &touched_paths,
                &base_flat,
                &closure.flat_files,
                ord,
                vis_pks,
            )?;
        }

        // Server-autonomous (`WriterAutonomous`) AutoRestack (3) / Regenerate (5) verification.
        let is_writer_auto = matches!(auth, VerifiedCallerAuth::WriterAutonomous);
        if is_writer_auto {
            self.verify_writer_autonomous_publish(
                repo,
                repo_alg,
                &rev_id,
                exp_heads,
                &new_heads,
                &r_parents,
                r_orig,
                &r_base,
                &r_intent,
                &r_desc_blob,
                r_prov_val,
                &closure.flat_files,
                closure.has_conflicts,
                ord,
                h_clock,
                h_node,
                vis_pks,
                store,
            )?;
        }

        // Optional SaltedTextBlob description_blob (`<= 65_536 B`).
        if let Some(ref db_dig) = r_desc_blob {
            if let Some(db_raw) = resolve_member_checked(
                store,
                live_red,
                repo,
                repo_alg,
                db_dig,
                MemberKind::WholeBlob,
                ord,
                vis_pks,
                true,
                false,
            )? {
                let d_val = cbor_decode(&db_raw)?;
                let _ = validate_salted_text_blob(&d_val, 65_536)?;
            }
        }

        // Mandatory IntentRecord (kind = 7) + IntentProse (kind = 3) + optional session_trace_blob.
        let int_raw = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &intent_id,
            MemberKind::IntentRecord,
            ord,
            vis_pks,
            false,
            false,
        )?
        .ok_or_else(|| CoreError::InvalidPack("missing IntentRecord member".into()))?;
        let int_val = cbor_decode(&int_raw)?;
        let int_arr = int_val.as_array()?;
        if int_arr.len() != 4 || int_arr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidPack("malformed IntentRecord".into()));
        }
        let prose_dig = Digest::from_cbor(&int_arr[1])?;
        let task_refs = int_arr[2].as_array()?;
        if task_refs.len() > 64 {
            return Err(CoreError::InvalidPack(
                "IntentRecord.task_refs exceeds 64".into(),
            ));
        }
        for tr in task_refs {
            let pair = tr.as_array()?;
            if pair.len() != 2 {
                return Err(CoreError::InvalidPack("malformed TaskRef".into()));
            }
            validate_segment_id(pair[0].as_text()?)?;
            validate_slash_id(pair[1].as_text()?)?;
        }
        if let VerifiedCallerAuth::DelegatedToken(ref tok) = auth {
            if !task_refs.is_empty() && !CapabilityVerb::TaskRefBind.is_present_in(tok.verbs_mask) {
                return Err(CoreError::InvalidSignature(
                    "delegated Submit binding non-empty task_refs requires TaskRefBind verb".into(),
                ));
            }
        }
        if let Some(prose_raw) = resolve_member_checked(
            store,
            live_red,
            repo,
            repo_alg,
            &prose_dig,
            MemberKind::WholeBlob,
            ord,
            vis_pks,
            true,
            false,
        )? {
            let p_val = cbor_decode(&prose_raw)?;
            validate_intent_prose(&p_val)?;
        }
        if !int_arr[3].is_null() {
            let trace_dig = Digest::from_cbor(&int_arr[3])?;
            let (_, _, tr_opt) = resolve_whole_or_chunked_blob(
                store, live_red, repo, repo_alg, &trace_dig, ord, vis_pks, true, true,
            )?;
            if let Some(tr_raw) = tr_opt {
                let tr_val = cbor_decode(&tr_raw)?;
                validate_salted_bytes_blob(&tr_val)?;
            }
        }

        // Commit state updates with UndoLog coverage.
        undo.snapshot_train_change(self, repo, chg);
        self.train
            .on_publish_revision(repo, chg, exp_heads, new_heads, new_st, is_writer_auto)?;
        if !is_writer_auto {
            self.queue_caller_reads
                .retain(|(r, _, c), _| !(r == repo && c == chg));
            self.record_change_author(undo, repo, chg, actor, sponsor, r_thread, &auth);
        }
        let rkey = (repo.to_owned(), rev_id.clone());
        let prev_rev = self.revisions.insert(
            rkey.clone(),
            ReplayRevision {
                change_id: chg.to_owned(),
                revision_id: rev_id,
                base_revision: r_base,
                base_tree: base_tree_id,
                parent_revisions: r_parents,
                tree_id,
                flat_files: closure.flat_files,
                intent_id,
                description_blob: r_desc_blob,
                origin: r_orig,
                has_conflicts: closure.has_conflicts,
                total_dirs: closure.total_dirs,
                actor_id: actor.to_owned(),
                sponsor_id: sponsor.to_owned(),
                thread_id: r_thread.to_owned(),
                created_at_ms: r_cat,
                published_ordinal: ord,
            },
        );
        undo.push(UndoOp::Revision(rkey, prev_rev));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_delegated_write_lane(
        &self,
        store: &dyn MemberStore,
        repo: &str,
        repo_alg: HashAlg,
        allow_paths: &[Option<String>],
        deny_paths: &[Option<String>],
        exp_heads: &[Digest],
        r_parents: &[Digest],
        touched_paths: &BTreeSet<String>,
        base_flat: &BTreeMap<String, FlatEntry>,
        flat_files: &BTreeMap<String, FlatEntry>,
        ord: u64,
        vis_pks: &PackCut<'_>,
    ) -> Result<()> {
        let in_lane = |p: &str| -> bool {
            let allowed = allow_paths
                .iter()
                .any(|ap| path_rule_prefix(ap.as_deref(), Some(p)));
            let denied = deny_paths
                .iter()
                .any(|dp| path_rule_prefix(dp.as_deref(), Some(p)));
            allowed && !denied
        };

        let live_red = self.live_redacted_by_repo.get(repo);
        let landed_repo = self.all_landed_in_repo.get(repo);
        let replaced_heads: BTreeSet<&Digest> = exp_heads
            .iter()
            .filter(|eh| !landed_repo.is_some_and(|s| s.contains(*eh)))
            .collect();

        let mut all_paths: BTreeSet<&str> = touched_paths.iter().map(String::as_str).collect();
        all_paths.extend(base_flat.keys().map(String::as_str));
        all_paths.extend(flat_files.keys().map(String::as_str));

        type ParentView<'a> = (
            Option<&'a BTreeMap<String, FlatEntry>>,
            &'a BTreeMap<String, FlatEntry>,
        );
        let mut pr_infos: Vec<ParentView<'_>> = Vec::new();
        for pr in r_parents {
            if !replaced_heads.contains(pr) {
                continue;
            }
            let pr_rec = &self.revisions[&(repo.to_owned(), pr.clone())];
            let pr_base = pr_rec
                .base_revision
                .as_ref()
                .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
            if let Some(pb) = pr_base {
                all_paths.extend(pb.flat_files.keys().map(String::as_str));
            }
            all_paths.extend(pr_rec.flat_files.keys().map(String::as_str));
            pr_infos.push((pr_base.map(|b| &b.flat_files), &pr_rec.flat_files));
        }

        for tp in all_paths {
            if in_lane(tp) {
                continue;
            }
            let vt = base_flat.get(tp);
            let vp = flat_files.get(tp);
            let mod_parents: Vec<&ParentView<'_>> = pr_infos
                .iter()
                .filter(|(pbf, pf)| pf.get(tp) != pbf.and_then(|m| m.get(tp)))
                .collect();
            if mod_parents.is_empty() {
                if vp != vt {
                    return Err(CoreError::InvalidSignature(format!(
                        "delegated Submit write lane forbids modifying out-of-lane path {tp:?}"
                    )));
                }
            } else {
                for &(pbf, pf) in &mod_parents {
                    let vb = pbf.and_then(|m| m.get(tp));
                    let va = pf.get(tp);
                    if vt == vb {
                        if vp != va {
                            return Err(CoreError::InvalidSignature(format!(
                                "delegated Submit write lane forbids dropping parent's out-of-lane edit on {tp:?}"
                            )));
                        }
                    } else if va == vt {
                        if vp != va {
                            return Err(CoreError::InvalidSignature(format!(
                                "delegated Submit write lane forbids altering agreed out-of-lane path {tp:?}"
                            )));
                        }
                    } else {
                        verify_clean_3way_path(
                            store,
                            repo,
                            repo_alg,
                            ord,
                            vis_pks,
                            tp,
                            vb,
                            va,
                            vt,
                            vp,
                            live_red,
                            "delegated Submit out-of-lane",
                        )?;
                    }
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_writer_autonomous_publish(
        &self,
        repo: &str,
        repo_alg: HashAlg,
        rev_id: &Digest,
        exp_heads: &[Digest],
        new_heads: &[Digest],
        r_parents: &[Digest],
        r_orig: u8,
        r_base: &Option<Digest>,
        r_intent: &Digest,
        r_desc_blob: &Option<Digest>,
        r_prov_val: &CborValue,
        flat_files: &BTreeMap<String, FlatEntry>,
        has_conflicts: bool,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        vis_pks: &PackCut<'_>,
        store: &dyn MemberStore,
    ) -> Result<()> {
        if exp_heads.len() != 1
            || r_parents != exp_heads
            || new_heads.len() != 1
            || &new_heads[0] != rev_id
            || has_conflicts
        {
            return Err(CoreError::InvalidFrame(
                "WriterAutonomous PublishRevision must cleanly advance sole head [prev_head] -> [revision_id]".into(),
            ));
        }
        let want_prov = CborValue::Array(vec![
            CborValue::Text(h_node.to_owned()),
            CborValue::Uint(1),
            CborValue::Text(h_node.to_owned()),
            CborValue::Null,
            CborValue::Null,
            CborValue::Text(h_node.to_owned()),
            CborValue::Null,
            CborValue::Null,
        ]);
        if r_prov_val != &want_prov {
            return Err(CoreError::protocol(
                "ERR_WRITER_AUTO_PROVENANCE_ALTERED",
                "WriterAutonomous PublishRevision provenance mismatch",
            ));
        }
        let ph_rec = self
            .revisions
            .get(&(repo.to_owned(), exp_heads[0].clone()))
            .ok_or_else(|| CoreError::InvalidFrame("missing parent head revision".into()))?;
        if r_intent != &ph_rec.intent_id || r_desc_blob != &ph_rec.description_blob {
            return Err(CoreError::protocol(
                "ERR_WRITER_AUTO_INTENT_ALTERED",
                "WriterAutonomous PublishRevision must preserve parent intent_id and description_blob",
            ));
        }
        let live_red = self.live_redacted_by_repo.get(repo);

        if r_orig == 3 {
            let b_rev = r_base.as_ref().ok_or_else(|| {
                CoreError::InvalidFrame(
                    "WriterAutonomous AutoRestack requires base_revision".into(),
                )
            })?;
            let tgt_rec = self
                .revisions
                .get(&(repo.to_owned(), b_rev.clone()))
                .ok_or_else(|| {
                    CoreError::InvalidFrame(
                        "WriterAutonomous AutoRestack unknown base_revision".into(),
                    )
                })?;
            let ab_rec = ph_rec
                .base_revision
                .as_ref()
                .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
            let empty_flat: BTreeMap<String, FlatEntry> = BTreeMap::new();
            let ab_flat = ab_rec.map_or(&empty_flat, |r| &r.flat_files);

            let mut all_p: BTreeSet<&str> = ab_flat.keys().map(String::as_str).collect();
            all_p.extend(ph_rec.flat_files.keys().map(String::as_str));
            all_p.extend(tgt_rec.flat_files.keys().map(String::as_str));
            all_p.extend(flat_files.keys().map(String::as_str));
            for p in all_p {
                let vb = ab_flat.get(p);
                let va = ph_rec.flat_files.get(p);
                let vt = tgt_rec.flat_files.get(p);
                let vp = flat_files.get(p);
                if vt == vb {
                    if vp != va {
                        return Err(CoreError::InvalidFrame(format!(
                            "WriterAutonomous AutoRestack altered path {p:?} untouched by target"
                        )));
                    }
                } else if va == vb {
                    if vp != vt {
                        return Err(CoreError::InvalidFrame(format!(
                            "WriterAutonomous AutoRestack altered path {p:?} untouched by author"
                        )));
                    }
                } else if va == vt {
                    if vp != va {
                        return Err(CoreError::InvalidFrame(format!(
                            "WriterAutonomous AutoRestack dropped agreed change on {p:?}"
                        )));
                    }
                } else {
                    verify_clean_3way_path(
                        store,
                        repo,
                        repo_alg,
                        ord,
                        vis_pks,
                        p,
                        vb,
                        va,
                        vt,
                        vp,
                        live_red,
                        "WriterAutonomous AutoRestack",
                    )?;
                }
            }
        } else if r_orig == 5 {
            if r_base != &ph_rec.base_revision {
                return Err(CoreError::InvalidFrame(
                    "WriterAutonomous Regenerate changed base_revision".into(),
                ));
            }
            let mut diff_paths: BTreeSet<&str> = BTreeSet::new();
            for p in ph_rec.flat_files.keys().chain(flat_files.keys()) {
                if ph_rec.flat_files.get(p) != flat_files.get(p) {
                    diff_paths.insert(p.as_str());
                }
            }
            if diff_paths.is_empty() {
                return Err(CoreError::InvalidFrame(
                    "WriterAutonomous Regenerate modified 0 paths".into(),
                ));
            }
            let (_, ph_pol) = effective_policy_from_tree(
                store,
                live_red,
                repo,
                repo_alg,
                &ph_rec.flat_files,
                ord,
                vis_pks,
                true,
                false,
            )?
            .ok_or_else(|| {
                CoreError::InvalidFrame(
                    "WriterAutonomous Regenerate missing base PolicyConfig".into(),
                )
            })?;
            let ph_pol_arr = ph_pol.as_array()?;
            let ph_chks = cbor_text_map(&ph_pol_arr[5])?;
            let ph_regs = cbor_text_map(&ph_pol_arr[6])?;
            let ph_base_rec = r_base
                .as_ref()
                .and_then(|br| self.revisions.get(&(repo.to_owned(), br.clone())));
            let ph_base_tree = ph_base_rec.map(|r| &r.tree_id);
            let ph_base_flat = ph_base_rec.map(|r| &r.flat_files);
            let ph_base_dirs = ph_base_rec.map_or(1, |r| r.total_dirs);

            for dp in diff_paths {
                let c_file = match flat_files.get(dp) {
                    Some(FlatEntry::File(f)) if !f.executable => f,
                    _ => {
                        return Err(CoreError::InvalidFrame(format!(
                            "WriterAutonomous Regenerate illegal file entry on {dp:?}"
                        )));
                    }
                };
                if let Some(p_ent) = ph_rec.flat_files.get(dp) {
                    if !matches!(p_ent, FlatEntry::File(pf) if !pf.executable) {
                        return Err(CoreError::InvalidFrame(format!(
                            "WriterAutonomous Regenerate illegal prior entry on {dp:?}"
                        )));
                    }
                }
                let mut matched_reg = false;
                for rg_val in ph_regs.values() {
                    let rg_arr = rg_val.as_array()?;
                    let rg_cid = rg_arr[1].as_text()?;
                    let rg_globs = rg_arr[2].as_array()?;
                    let glob_hit = rg_globs
                        .iter()
                        .any(|g| g.as_text().is_ok_and(|gp| seg_glob_match(gp, dp)));
                    if !glob_hit {
                        continue;
                    }
                    let Some(pol_chk) = ph_chks.get(rg_cid) else {
                        continue;
                    };
                    if pol_chk.as_array().ok().and_then(|a| a[2].as_u64().ok()) != Some(1) {
                        continue;
                    }
                    for ((rr_k, _), er_r) in &self.receipts {
                        if rr_k != repo || er_r.job_kind != 1 {
                            continue;
                        }
                        let Some(ref rpay_val) = er_r.payload_cbor else {
                            continue;
                        };
                        let rpay = rpay_val.as_array()?;
                        if rpay[5].as_u64().ok() != Some(1)
                            || Digest::from_cbor(&rpay[8]).ok().as_ref() != Some(&ph_rec.tree_id)
                        {
                            continue;
                        }
                        let arts = cbor_text_map(&rpay[18])?;
                        let Some(adesc) = arts.get(dp) else {
                            continue;
                        };
                        let aa = adesc.as_array()?;
                        if aa[0].as_u64().ok() != Some(0) {
                            continue;
                        }
                        let ab = aa[1].as_array()?;
                        if Digest::from_cbor(&ab[0]).ok().as_ref() != Some(&c_file.blob_id)
                            || ab[3].as_u64().ok() != Some(c_file.size_bytes)
                        {
                            continue;
                        }
                        let ctx = CheckEvalCtx {
                            repo_id: repo,
                            repo_alg,
                            base_tree: ph_base_tree,
                            base_flat: ph_base_flat,
                            base_dirs: ph_base_dirs,
                            cand_tree: &ph_rec.tree_id,
                            cand_flat: &ph_rec.flat_files,
                            cand_dirs: ph_rec.total_dirs,
                            check_id: rg_cid,
                            pol_chk,
                            rec_entry: er_r,
                            now_ms: h_clock,
                            expected_upstream_binding: None,
                            min_assurance: 1,
                            ord,
                            vis_pks,
                        };
                        if check_satisfied_11(self, store, &ctx)? {
                            matched_reg = true;
                            break;
                        }
                    }
                    if matched_reg {
                        break;
                    }
                }
                if !matched_reg {
                    return Err(CoreError::InvalidFrame(format!(
                        "WriterAutonomous Regenerate on {dp:?} lacks backing Protected JobKind=1 Regenerate receipt"
                    )));
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn record_change_author(
        &mut self,
        undo: &mut UndoLog,
        repo: &str,
        chg: &str,
        actor: &str,
        sponsor: &str,
        thread: &str,
        auth: &VerifiedCallerAuth,
    ) {
        let key = (repo.to_owned(), chg.to_owned());
        let prev = self.change_authors.get(&key).cloned();
        let entry = self.change_authors.entry(key.clone()).or_default();
        entry.all_actors.insert(actor.to_owned());
        entry.all_sponsors.insert(sponsor.to_owned());
        if !thread.is_empty() {
            entry.all_threads.insert(thread.to_owned());
        }
        match auth {
            VerifiedCallerAuth::DirectPrincipal { signer_key_id } => {
                entry.all_author_keys.insert(signer_key_id.clone());
            }
            VerifiedCallerAuth::DelegatedToken(tok) => {
                entry
                    .all_token_ids
                    .extend(tok.chain_token_ids.iter().copied());
                entry
                    .all_author_keys
                    .extend(tok.chain_holder_keys.iter().cloned());
            }
            VerifiedCallerAuth::WriterAutonomous => {}
        }
        undo.push(UndoOp::ChangeAuthors(key, prev));
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_change_lifecycle(
        &mut self,
        undo: &mut UndoLog,
        scope_repo: Option<&str>,
        body_val: &CborValue,
        ord: u64,
        h_clock: u64,
        h_node: &str,
        filter_repo: Option<&str>,
        verifier: &dyn PqcVerifier,
    ) -> Result<()> {
        let repo = scope_repo
            .ok_or_else(|| CoreError::InvalidFrame("ChangeLifecycle requires scope_repo".into()))?;
        let repo_alg = *self
            .repo_hash_algs
            .get(repo)
            .ok_or_else(|| CoreError::InvalidFrame(format!("unknown repo {repo:?}")))?;
        let repo_seed = self.repo_seeds[repo];
        let body = body_val.as_array()?;
        if body.len() != 7 {
            return Err(CoreError::InvalidFrame(
                "ChangeLifecycle expects 7 fields".into(),
            ));
        }
        let chg = body[0].as_text()?;
        validate_segment_id(chg)?;
        let action = body[1].as_u64()?;
        let actor = body[2].as_text()?;
        let sponsor = body[3].as_text()?;
        validate_segment_id(actor)?;
        validate_segment_id(sponsor)?;
        if self.identity.revoked_principals.contains(sponsor) {
            return Err(CoreError::InvalidSignature(
                "ChangeLifecycle sponsor revoked".into(),
            ));
        }
        let idem_k = body[4].as_text()?;
        let rhash =
            self.check_idem_and_req_hash(undo, Some(repo), 11, body, actor, idem_k, &body[5])?;
        let (req_verb, req_roles) = match action {
            0 => operation_permission(OperationKind::CreateWip),
            1 => operation_permission(OperationKind::AbandonChange),
            2 => {
                let is_delegated = body[6]
                    .as_array()
                    .is_ok_and(|a| a.len() == 2 && a[0].as_u64() == Ok(1));
                let delegated_has_approve_verb = if is_delegated {
                    leaf_token_has_verb(&body[6], CapabilityVerb::Approve)?
                } else {
                    true
                };
                operation_permission(OperationKind::WithdrawApprovals {
                    delegated_has_approve_verb,
                })
            }
            _ => {
                return Err(CoreError::InvalidFrame(format!(
                    "unknown ChangeLifecycle action {action}"
                )));
            }
        };
        let auth = verify_caller_auth(
            &self.identity,
            repo,
            &repo_seed,
            repo_alg,
            11,
            actor,
            sponsor,
            idem_k,
            &rhash,
            &body[6],
            h_clock,
            req_verb,
            req_roles,
            false,
            h_node,
            verifier,
        )?;
        self.record_presented_tokens(undo, &auth);

        if filter_repo.is_some_and(|f| f != repo) {
            return Ok(());
        }

        let is_path_restricted = matches!(
            &auth,
            VerifiedCallerAuth::DelegatedToken(tok)
                if tok.allow_paths != [None] || !tok.deny_paths.is_empty()
        );
        let ckey = (repo.to_owned(), chg.to_owned());

        undo.snapshot_train_change(self, repo, chg);
        match action {
            0 => {
                if !self.train.changes.contains_key(&ckey) {
                    self.train
                        .changes
                        .insert(ckey.clone(), ChangeRecord::new_empty_wip());
                    let prev_a = self.change_authors.get(&ckey).cloned();
                    let mut aset = ChangeAuthorSet::default();
                    aset.all_actors.insert(actor.to_owned());
                    aset.all_sponsors.insert(sponsor.to_owned());
                    self.change_authors.insert(ckey, aset);
                    undo.push(UndoOp::ChangeAuthors(
                        (repo.to_owned(), chg.to_owned()),
                        prev_a,
                    ));
                }
            }
            1 => {
                if is_path_restricted {
                    let is_author = self.change_authors.get(&ckey).is_some_and(|a| {
                        a.all_actors.contains(actor) || a.all_sponsors.contains(sponsor)
                    });
                    if !self.train.changes.contains_key(&ckey) || !is_author {
                        return Err(CoreError::InvalidSignature(
                            "path-restricted delegated token cannot abandon another author's Change"
                                .into(),
                        ));
                    }
                }
                self.train.on_abandon(repo, chg)?;
                self.queue_caller_reads
                    .retain(|(r, _, c), _| !(r == repo && c == chg));
                let prev_a = self.change_authors.get(&ckey).cloned();
                let entry = self.change_authors.entry(ckey.clone()).or_default();
                entry.all_actors.insert(actor.to_owned());
                entry.all_sponsors.insert(sponsor.to_owned());
                undo.push(UndoOp::ChangeAuthors(ckey, prev_a));
            }
            2 => {
                if is_path_restricted && req_verb != CapabilityVerb::Approve {
                    let is_author = self.change_authors.get(&ckey).is_some_and(|a| {
                        a.all_actors.contains(actor) || a.all_sponsors.contains(sponsor)
                    });
                    if !is_author {
                        return Err(CoreError::InvalidSignature(
                            "path-restricted non-approver token cannot withdraw approvals on another author's Change"
                                .into(),
                        ));
                    }
                }
                self.train.on_withdraw_approvals(repo, chg, ord, h_clock)?;
                self.queue_caller_reads
                    .retain(|(r, _, c), _| !(r == repo && c == chg));
                let rm_keys: Vec<_> = self
                    .logged_approval_envelopes
                    .keys()
                    .filter(|(r, c, _, _)| r == repo && c == chg)
                    .cloned()
                    .collect();
                for k in rm_keys {
                    let prev = self.logged_approval_envelopes.remove(&k);
                    undo.push(UndoOp::LoggedApprovalEnvelope(k, prev));
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}

/// Shared clean non-overlapping 3-way merge check used by delegated write-lane preservation,
/// `WriterAutonomous AutoRestack`, and `CommitLanding` `CleanAutoRestack3Way` carry-forward.
/// Resolves ONLY the 4 differing file blobs lazily on demand from `MemberStore`.
#[allow(clippy::too_many_arguments)]
pub(super) fn verify_clean_3way_path(
    store: &dyn MemberStore,
    repo: &str,
    repo_alg: HashAlg,
    ord: u64,
    vis_pks: &PackCut<'_>,
    path: &str,
    vb: Option<&FlatEntry>,
    va: Option<&FlatEntry>,
    vt: Option<&FlatEntry>,
    vp: Option<&FlatEntry>,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    label: &str,
) -> Result<()> {
    let (
        Some(FlatEntry::File(fb)),
        Some(FlatEntry::File(fa)),
        Some(FlatEntry::File(ft)),
        Some(FlatEntry::File(fp)),
    ) = (vb, va, vt, vp)
    else {
        return Err(CoreError::InvalidFrame(format!(
            "{label} on {path:?} has non-file or missing entry"
        )));
    };
    if fb.is_chunked || fa.is_chunked || ft.is_chunked || fp.is_chunked {
        return Err(CoreError::InvalidFrame(format!(
            "{label} on {path:?} forbids chunked files"
        )));
    }
    if !(fb.executable == fa.executable
        && fa.executable == ft.executable
        && ft.executable == fp.executable)
    {
        return Err(CoreError::InvalidFrame(format!(
            "{label} on {path:?} executable bit mismatch"
        )));
    }
    if let Some(lr) = live_redacted {
        for f in [fb, fa, ft, fp] {
            if lr.contains(f.blob_id.bytes()) {
                return Err(CoreError::InvalidFrame(format!(
                    "{label} on {path:?} has pre-redacted input"
                )));
            }
        }
    }
    let allow_already = live_redacted.is_none();
    let bb = resolve_flat_file_bytes(
        store,
        live_redacted,
        repo,
        repo_alg,
        vb,
        ord,
        vis_pks,
        true,
        allow_already,
        false,
    )?;
    let ba = resolve_flat_file_bytes(
        store,
        live_redacted,
        repo,
        repo_alg,
        va,
        ord,
        vis_pks,
        true,
        allow_already,
        false,
    )?;
    let bt = resolve_flat_file_bytes(
        store,
        live_redacted,
        repo,
        repo_alg,
        vt,
        ord,
        vis_pks,
        true,
        allow_already,
        false,
    )?;
    let bp = resolve_flat_file_bytes(
        store,
        live_redacted,
        repo,
        repo_alg,
        vp,
        ord,
        vis_pks,
        true,
        allow_already,
        false,
    )?;
    if let (Some(b_bytes), Some(a_bytes), Some(t_bytes), Some(p_bytes)) = (bb, ba, bt, bp) {
        let Some(merged) = clean_auto_restack_3way(&b_bytes, &a_bytes, &t_bytes) else {
            return Err(CoreError::InvalidFrame(format!(
                "{label} on {path:?} has overlapping 3-way conflict"
            )));
        };
        if p_bytes != merged {
            return Err(CoreError::InvalidFrame(format!(
                "{label} on {path:?} disagrees with CleanAutoRestack3Way"
            )));
        }
    }
    Ok(())
}

pub(super) fn parse_change_status(v: u64) -> Result<ChangeStatus> {
    match v {
        0 => Ok(ChangeStatus::Wip),
        1 => Ok(ChangeStatus::Ready),
        2 => Ok(ChangeStatus::Divergent),
        3 => Ok(ChangeStatus::Approved),
        4 => Ok(ChangeStatus::Queued),
        5 => Ok(ChangeStatus::Landed),
        6 => Ok(ChangeStatus::NeedsRepair),
        7 => Ok(ChangeStatus::Abandoned),
        _ => Err(CoreError::InvalidFrame(format!("unknown ChangeStatus {v}"))),
    }
}
