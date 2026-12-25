//! Shared 11-condition `CheckSatisfied` predicate and `EnvFingerprint` matcher
//! (`PS-MUT-CHK-01`, `PS-MUT-LAND-01`, `PS-WIRE-CHK-01..04`).
//!
//! Shared identically across `PublishRevision` (`WriterAutonomous Regenerate`),
//! `QueueTransition` (`EvictToNeedsRepair` veto), `CommitLanding`, and `ReleaseLifecycle`.

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::MemberKind;
use wvn_core::cbor::{CborValue, decode as cbor_decode};
use wvn_core::crypto::{Digest, HashAlg};
use wvn_core::error::Result;

use crate::content::{
    FlatEntry, MemberStore, compute_scope_digest_for_tree, resolve_member_checked,
    validate_env_fp_obj, validate_salted_env_map,
};
use crate::replay::{JournalReplayState, ReplayReceipt};

/// Decoded `EnvFingerprint` fields alongside its optional resolved `SaltedEnvMap`.
pub type ResolvedEnvFp = (Vec<CborValue>, Option<BTreeMap<String, String>>);

/// Resolve `EnvFingerprint` (`kind = 12`) and optional `SaltedEnvMap` (`kind = 3`) strictly from
/// `vis_pks` active at `ord`.
#[allow(clippy::too_many_arguments)]
pub fn lookup_env_fp_rec(
    state: &JournalReplayState,
    store: &dyn MemberStore,
    repo_id: &str,
    repo_alg: HashAlg,
    efp_dig: &Digest,
    ord: u64,
    vis_pks: &BTreeSet<String>,
) -> Option<ResolvedEnvFp> {
    let live_red = state.live_redacted_by_repo.get(repo_id);
    let efp_raw = resolve_member_checked(
        store,
        live_red,
        repo_id,
        repo_alg,
        efp_dig,
        MemberKind::EnvFingerprint,
        ord,
        vis_pks,
        false,
        false,
    )
    .ok()??;
    let e_val = cbor_decode(&efp_raw).ok()?;
    validate_env_fp_obj(&e_val).ok()?;
    let e_obj = e_val.as_array().ok()?.to_vec();
    if e_obj[2].is_null() {
        return Some((e_obj, Some(BTreeMap::new())));
    }
    let env_dig = Digest::from_cbor(&e_obj[2]).ok()?;
    let eb_raw = resolve_member_checked(
        store,
        live_red,
        repo_id,
        repo_alg,
        &env_dig,
        MemberKind::WholeBlob,
        ord,
        vis_pks,
        true,
        false,
    )
    .ok()?;
    match eb_raw {
        None => Some((e_obj, None)),
        Some(bytes) => {
            let bdec = cbor_decode(&bytes).ok()?;
            let map = validate_salted_env_map(&bdec).ok()?;
            Some((e_obj, Some(map)))
        }
    }
}

/// Verify whether `got_efp_dig` matches any entry in `approved_env_fingerprints` either by exact
/// digest or by canonical `EnvFingerprint` + `SaltedEnvMap` equivalence (including strictly
/// post-ordinal redaction preservation).
#[allow(clippy::too_many_arguments)]
pub fn env_fp_matches_approved(
    state: &JournalReplayState,
    store: &dyn MemberStore,
    repo_id: &str,
    repo_alg: HashAlg,
    got_efp_dig: &Digest,
    app_envs: &[CborValue],
    ord: u64,
    vis_pks: &BTreeSet<String>,
) -> bool {
    let got_cbor = got_efp_dig.to_cbor();
    if app_envs.iter().any(|ae| ae == &got_cbor) {
        return true;
    }
    let Some((got_obj, got_map)) =
        lookup_env_fp_rec(state, store, repo_id, repo_alg, got_efp_dig, ord, vis_pks)
    else {
        return false;
    };
    let live_red = state.live_redacted_by_repo.get(repo_id);
    let got_env_bytes = if got_obj[2].is_null() {
        None
    } else {
        Digest::from_cbor(&got_obj[2])
            .ok()
            .map(|d| d.bytes().to_vec())
    };
    if let Some(ref eb) = got_env_bytes {
        if live_red.is_some_and(|s| s.contains(eb)) {
            return false;
        }
    }
    let got_future_red = got_env_bytes.as_ref().is_some_and(|eb| {
        got_map.is_none()
            && store
                .redacted_at_ordinal(repo_id, eb)
                .is_some_and(|ro| ro > ord)
    });
    if got_map.is_none() && !got_future_red {
        return false;
    }

    for ae_val in app_envs {
        let Ok(ae_dig) = Digest::from_cbor(ae_val) else {
            continue;
        };
        if ae_dig.alg() != got_efp_dig.alg() {
            continue;
        }
        let Some((ae_obj, ae_map)) =
            lookup_env_fp_rec(state, store, repo_id, repo_alg, &ae_dig, ord, vis_pks)
        else {
            continue;
        };
        let ae_env_bytes = if ae_obj[2].is_null() {
            None
        } else {
            Digest::from_cbor(&ae_obj[2])
                .ok()
                .map(|d| d.bytes().to_vec())
        };
        if let Some(ref eb) = ae_env_bytes {
            if live_red.is_some_and(|s| s.contains(eb)) {
                continue;
            }
        }
        if got_obj[1] != ae_obj[1]
            || got_obj[3] != ae_obj[3]
            || got_obj[4] != ae_obj[4]
            || got_obj[5] != ae_obj[5]
        {
            continue;
        }
        if let (Some(gm), Some(am)) = (&got_map, &ae_map) {
            if gm == am {
                return true;
            }
        } else {
            let ae_future_red = ae_env_bytes.as_ref().is_some_and(|eb| {
                ae_map.is_none()
                    && store
                        .redacted_at_ordinal(repo_id, eb)
                        .is_some_and(|ro| ro > ord)
            });
            if got_env_bytes.is_some() == ae_env_bytes.is_some()
                && (got_map.is_some() || got_future_red)
                && (ae_map.is_some() || ae_future_red)
            {
                return true;
            }
        }
    }
    false
}

/// Parameters for evaluating all 11 normative `CheckSatisfied` conditions (`PS-MUT-CHK-01`).
#[derive(Debug)]
pub struct CheckEvalCtx<'a> {
    pub repo_id: &'a str,
    pub repo_alg: HashAlg,
    pub base_tree: Option<&'a Digest>,
    pub base_flat: Option<&'a BTreeMap<String, FlatEntry>>,
    pub base_dirs: u64,
    pub cand_tree: &'a Digest,
    pub cand_flat: &'a BTreeMap<String, FlatEntry>,
    pub cand_dirs: u64,
    pub check_id: &'a str,
    pub pol_chk: &'a CborValue,
    pub rec_entry: &'a ReplayReceipt,
    pub now_ms: u64,
    pub expected_upstream_binding: Option<&'a Digest>,
    pub min_assurance: u8,
    pub ord: u64,
    pub vis_pks: &'a BTreeSet<String>,
}

/// Evaluate all 11 numbered `CheckSatisfied` conditions (`PS-MUT-CHK-01`, `PS-MUT-LAND-01`).
pub fn check_satisfied_11(
    state: &JournalReplayState,
    store: &dyn MemberStore,
    ctx: &CheckEvalCtx<'_>,
) -> Result<bool> {
    let pol = ctx.pol_chk.as_array()?;
    if pol.len() != 7 {
        return Ok(false);
    }
    let cspec_dig = Digest::from_cbor(&pol[0])?;
    let plat = pol[1].as_text()?;
    let assur = u8::try_from(pol[2].as_u64()?).unwrap_or(u8::MAX);
    let variants = pol[3].as_array()?;
    let app_envs = pol[4].as_array()?;
    let max_age = if pol[5].is_null() {
        None
    } else {
        Some(pol[5].as_u64()?)
    };
    let min_tests = if pol[6].is_null() {
        None
    } else {
        Some(pol[6].as_u64()?)
    };

    let (Some(r_val), Some(cs_val)) = (&ctx.rec_entry.payload_cbor, &ctx.rec_entry.check_spec_cbor)
    else {
        return Ok(false);
    };
    let r = r_val.as_array()?;
    let cspec = cs_val.as_array()?;
    if r.len() != 23 || cspec.len() != 11 {
        return Ok(false);
    }

    // Condition 1: repo, check_id, check_spec_digest, platform, assurance, min_assurance,
    // variant, strict_inputs, and upstream_binding exact match.
    let r_assur = u8::try_from(r[5].as_u64()?).unwrap_or(u8::MAX);
    let r_cspec_dig = Digest::from_cbor(&r[4])?;
    let r_upstream = if r[22].is_null() {
        None
    } else {
        Some(Digest::from_cbor(&r[22])?)
    };
    if r[1].as_text()? != ctx.repo_id
        || r[3].as_text()? != ctx.check_id
        || r_cspec_dig != cspec_dig
        || r[6].as_text()? != plat
        || r_assur != assur
        || r_assur < ctx.min_assurance
        || !variants.contains(&r[7])
        || r[11].as_bool()? != cspec[3].as_bool()?
        || r_upstream.as_ref() != ctx.expected_upstream_binding
    {
        return Ok(false);
    }

    // Condition 2: live unrevoked runner, key, and repo authorization.
    let rk = Digest::from_cbor(&r[2])?;
    let run_id = ctx.rec_entry.runner_id.as_str();
    if state.identity.revoked_runners.contains(run_id)
        || state.identity.revoked_keys.contains(&rk)
        || !state
            .identity
            .runner_keys
            .get(run_id)
            .is_some_and(|ks| ks.contains(&rk))
        || !state
            .identity
            .runner_repos
            .get(run_id)
            .is_some_and(|rs| rs.contains(ctx.repo_id))
    {
        return Ok(false);
    }

    // Condition 3: approved EnvFingerprint.
    let r_efp = Digest::from_cbor(&r[13])?;
    if !env_fp_matches_approved(
        state,
        store,
        ctx.repo_id,
        ctx.repo_alg,
        &r_efp,
        app_envs,
        ctx.ord,
        ctx.vis_pks,
    ) {
        return Ok(false);
    }

    // Condition 4: settled_ms <= now_ms and max_age_ms freshness.
    let settled_ms = r[21].as_u64()?;
    if settled_ms > ctx.now_ms {
        return Ok(false);
    }
    if let Some(ma) = max_age {
        if ctx.now_ms - settled_ms > ma {
            return Ok(false);
        }
    }

    // Condition 5: taint_gen == repo_taint_epoch + scope_taint_gen[(repo, scope_digest)].
    let r_sdig = Digest::from_cbor(&r[9])?;
    let want_taint = state
        .repo_taint_epoch
        .get(ctx.repo_id)
        .copied()
        .unwrap_or(0)
        + state
            .scope_taint_gen
            .get(&(ctx.repo_id.to_owned(), r_sdig.bytes().to_vec()))
            .copied()
            .unwrap_or(0);
    if r[12].as_u64()? != want_taint {
        return Ok(false);
    }

    // Condition 6: candidate ScopeDigest exact match.
    let want_sdig = compute_scope_digest_for_tree(
        ctx.repo_alg,
        ctx.cand_tree,
        ctx.cand_flat,
        ctx.cand_dirs,
        cs_val,
    )?;
    if r_sdig != want_sdig {
        return Ok(false);
    }

    // Condition 7: no referenced artifact/log blob is live-redacted.
    if let Some(live_red) = state.live_redacted_by_repo.get(ctx.repo_id) {
        if ctx
            .rec_entry
            .artifact_blob_ids
            .iter()
            .any(|m| live_red.contains(m))
        {
            return Ok(false);
        }
    }

    // Condition 8: diff-relative base_scope_digest binding.
    if cspec[4].as_bool()? {
        let (Some(bt), Some(bf)) = (ctx.base_tree, ctx.base_flat) else {
            return Ok(false);
        };
        if r[10].is_null() {
            return Ok(false);
        }
        let r_base_sdig = Digest::from_cbor(&r[10])?;
        let want_base_sdig =
            compute_scope_digest_for_tree(ctx.repo_alg, bt, bf, ctx.base_dirs, cs_val)?;
        if r_base_sdig != want_base_sdig {
            return Ok(false);
        }
    } else if !r[10].is_null() {
        return Ok(false);
    }

    // Condition 9: discovered_tests >= effective min_tests.
    let cspec_min = if cspec[9].is_null() {
        None
    } else {
        Some(cspec[9].as_u64()?)
    };
    if let Some(eff_min) = min_tests.or(cspec_min) {
        if r[17].as_u64()? < eff_min {
            return Ok(false);
        }
    }

    // Condition 10: exit_code == 0 && cleanup_verified && complete_output.
    if r[14].as_u64()? != 0 || !r[15].as_bool()? || !r[16].as_bool()? {
        return Ok(false);
    }

    // Condition 11: exact root_tree match OR qualified strict_inputs scope with live 3-cut signers.
    let r_root_tree = Digest::from_cbor(&r[8])?;
    if &r_root_tree == ctx.cand_tree {
        return Ok(true);
    }
    if !cspec[3].as_bool()? {
        return Ok(false);
    }
    let qkey = (
        ctx.repo_id.to_owned(),
        ctx.check_id.to_owned(),
        cspec_dig,
        plat.to_owned(),
        assur,
    );
    let Some(sq) = state.scope_quals.get(&qkey) else {
        return Ok(false);
    };
    if sq.signers.iter().any(|(sk, rn)| {
        state.identity.revoked_keys.contains(sk)
            || state.identity.revoked_runners.contains(rn)
            || !state
                .identity
                .runner_repos
                .get(rn)
                .is_some_and(|rs| rs.contains(ctx.repo_id))
    }) {
        return Ok(false);
    }
    let cur_taint = state
        .repo_taint_epoch
        .get(ctx.repo_id)
        .copied()
        .unwrap_or(0);
    Ok(cur_taint == sq.repo_taint_at_qual)
}
