//! Ring 0 `PolicyConfig`, `BootstrapPolicy`, strict `.wvn/policy.toml` ↔ `.wvn/policy.cbor`
//! compilation equivalence, and monotone `PolicyCut` tightening (`PS-WIRE-POL-01..02`, `PS-MUT-LAND-01`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_cas::MemberKind;
use wvn_core::bounds::PositiveSqlInt;
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{Digest, HashAlg, domain_digest, domains};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{validate_scoped_id, validate_segment_id, validate_slash_id};
use wvn_core::unicode17::validate_repo_path;

use crate::content::{
    FlatEntry, MemberStore, PackCut, resolve_flat_file_bytes, resolve_member_checked,
    validate_check_spec_obj,
};
use crate::toml10::{TomlValue, parse_policy_toml};

/// Canonical default `BootstrapPolicy` `CborValue` (`PS-WIRE-POL-02`).
#[must_use]
pub fn bootstrap_policy_obj() -> CborValue {
    CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Array(vec![CborValue::Uint(0)]),
        CborValue::Uint(1),
        CborValue::Array(Vec::new()),
        CborValue::Array(Vec::new()),
        CborValue::Map(Vec::new()),
        CborValue::Map(Vec::new()),
        CborValue::Map(vec![(
            CborValue::Text("main".into()),
            bootstrap_branch_policy_entry(),
        )]),
        CborValue::Map(Vec::new()),
        CborValue::Array(Vec::new()),
        CborValue::Array(Vec::new()),
    ])
}

/// Canonical default `BranchPolicyEntry` inside `BootstrapPolicy`.
#[must_use]
pub fn bootstrap_branch_policy_entry() -> CborValue {
    CborValue::Array(vec![
        CborValue::Bool(false),
        CborValue::Bool(false),
        CborValue::Uint(8),
        CborValue::Uint(4),
        CborValue::Uint(0),
        CborValue::Array(vec![
            CborValue::Uint(0),
            CborValue::Uint(1),
            CborValue::Uint(2),
        ]),
        CborValue::Bool(false),
        CborValue::Bool(false),
        CborValue::Array(Vec::new()),
        CborValue::Array(Vec::new()),
        CborValue::Array(Vec::new()),
    ])
}

/// `BootstrapPolicyDigest(alg) = Digest(alg, "wvn-policy-v1\0" || encode(BootstrapPolicy))`.
#[must_use]
pub fn bootstrap_policy_digest(alg: HashAlg) -> Digest {
    let raw = cbor_encode(&bootstrap_policy_obj()).expect("canonical bootstrap policy");
    domain_digest(alg, domains::POLICY, &raw)
}

/// Extract a text-keyed CBOR map field as `BTreeMap<String, CborValue>`.
pub fn cbor_text_map(val: &CborValue) -> Result<BTreeMap<String, CborValue>> {
    let mut out = BTreeMap::new();
    for (k, v) in val.as_map()? {
        out.insert(k.as_text()?.to_owned(), v.clone());
    }
    Ok(out)
}

/// Enforce every `PS-WIRE-POL-02` type, length, identifier, and cross-reference bound on an
/// 11-field `PolicyConfig`.
pub fn validate_policy_config_bounds(pol_obj: &CborValue) -> Result<()> {
    let arr = pol_obj.as_array()?;
    if arr.len() != 11 || arr[0].as_u64()? != 1 {
        return Err(CoreError::InvalidPack(
            "PolicyConfig must be an 11-element v1 array".into(),
        ));
    }
    let owners = arr[1].as_array()?;
    if !(1..=6).contains(&owners.len()) {
        return Err(CoreError::InvalidPack(
            "PolicyConfig.policy_owners must contain 1..=6 RoleIds".into(),
        ));
    }
    for r in owners {
        if r.as_u64()? > 5 {
            return Err(CoreError::InvalidPack(
                "PolicyConfig.policy_owners RoleId outside 0..=5".into(),
            ));
        }
    }
    let mbg = arr[2].as_u64()?;
    if !(1..=64).contains(&mbg) {
        return Err(CoreError::InvalidPack(
            "PolicyConfig.min_break_glass_owners must be in 1..=64".into(),
        ));
    }
    for plist_val in [&arr[3], &arr[4]] {
        let plist = plist_val.as_array()?;
        if plist.len() > 64 {
            return Err(CoreError::InvalidPack(
                "PolicyConfig slot_preserve_caches/slot_local_projections > 64".into(),
            ));
        }
        for rp in plist {
            validate_repo_path(rp.as_text()?)?;
        }
    }

    let mut chk_keys: BTreeSet<String> = BTreeSet::new();
    for (k, v) in arr[5].as_map()? {
        let cid = k.as_text()?;
        validate_scoped_id(cid)?;
        let pce = v.as_array()?;
        if pce.len() != 7 {
            return Err(CoreError::InvalidPack(
                "PolicyCheckEntry must have 7 fields".into(),
            ));
        }
        let _ = Digest::from_cbor(&pce[0])?;
        validate_segment_id(pce[1].as_text()?)?;
        if pce[2].as_u64()? > 1 {
            return Err(CoreError::InvalidPack(
                "PolicyCheckEntry.assurance must be 0 or 1".into(),
            ));
        }
        let vars = pce[3].as_array()?;
        if !(1..=64).contains(&vars.len()) {
            return Err(CoreError::InvalidPack(
                "PolicyCheckEntry.variants must have 1..=64 SegmentIds".into(),
            ));
        }
        for vr in vars {
            validate_segment_id(vr.as_text()?)?;
        }
        let envs = pce[4].as_array()?;
        if !(1..=64).contains(&envs.len()) {
            return Err(CoreError::InvalidPack(
                "PolicyCheckEntry.approved_env_fingerprints must have 1..=64 Digests".into(),
            ));
        }
        for ed in envs {
            let _ = Digest::from_cbor(ed)?;
        }
        if !pce[5].is_null() {
            let _ = PositiveSqlInt::new(pce[5].as_u64()?)?;
        }
        if !pce[6].is_null() && pce[6].as_u64()? > u64::from(u32::MAX) {
            return Err(CoreError::InvalidPack(
                "PolicyCheckEntry.min_discovered_tests exceeds u32".into(),
            ));
        }
        chk_keys.insert(cid.to_owned());
    }

    let mut reg_keys: BTreeSet<String> = BTreeSet::new();
    for (k, v) in arr[6].as_map()? {
        let rid = k.as_text()?;
        validate_scoped_id(rid)?;
        let rge = v.as_array()?;
        if rge.len() != 4 {
            return Err(CoreError::InvalidPack(
                "RegeneratorEntry must have 4 fields".into(),
            ));
        }
        let tier = rge[0].as_u64()?;
        let rcid = rge[1].as_text()?;
        validate_scoped_id(rcid)?;
        if !(1..=2).contains(&tier) || !chk_keys.contains(rcid) {
            return Err(CoreError::InvalidPack(
                "RegeneratorEntry tier or check_id invalid".into(),
            ));
        }
        let apaths = rge[2].as_array()?;
        if !(1..=64).contains(&apaths.len()) {
            return Err(CoreError::InvalidPack(
                "RegeneratorEntry.allowed_paths outside 1..=64".into(),
            ));
        }
        for g in apaths {
            let gs = g.as_text()?;
            if !(1..=512).contains(&gs.len()) {
                return Err(CoreError::InvalidPack(
                    "RegeneratorEntry.allowed_paths glob length invalid".into(),
                ));
            }
        }
        if !rge[3].is_null() && rge[3].as_u64()? > 1 {
            return Err(CoreError::InvalidPack(
                "RegeneratorEntry.lock_format must be 0 or 1".into(),
            ));
        }
        reg_keys.insert(rid.to_owned());
    }

    for (k, v) in arr[7].as_map()? {
        let bname = k.as_text()?;
        validate_slash_id(bname)?;
        let bpe = v.as_array()?;
        if bpe.len() != 11 {
            return Err(CoreError::InvalidPack(
                "BranchPolicyEntry must have 11 fields".into(),
            ));
        }
        let _ = bpe[0].as_bool()?;
        let _ = bpe[1].as_bool()?;
        let mbs = bpe[2].as_u64()?;
        let mpl = bpe[3].as_u64()?;
        let bass = bpe[4].as_u64()?;
        if !(1..=64).contains(&mbs) || !(1..=16).contains(&mpl) || bass > 1 {
            return Err(CoreError::InvalidPack(
                "BranchPolicyEntry numeric bounds invalid".into(),
            ));
        }
        let aroles = bpe[5].as_array()?;
        if !(1..=6).contains(&aroles.len()) {
            return Err(CoreError::InvalidPack(
                "BranchPolicyEntry.approver_roles outside 1..=6".into(),
            ));
        }
        for r in aroles {
            if r.as_u64()? > 5 {
                return Err(CoreError::InvalidPack(
                    "BranchPolicyEntry.approver_roles RoleId outside 0..=5".into(),
                ));
            }
        }
        let _ = bpe[6].as_bool()?;
        let _ = bpe[7].as_bool()?;
        let rchks = bpe[8].as_array()?;
        let lchks = bpe[9].as_array()?;
        let cfw = bpe[10].as_array()?;
        if rchks.len() > 128 || lchks.len() > 128 || cfw.len() > 32 {
            return Err(CoreError::InvalidPack(
                "BranchPolicyEntry check/carry_forward list bounds invalid".into(),
            ));
        }
        for c_ref in rchks.iter().chain(lchks.iter()) {
            let cs = c_ref.as_text()?;
            validate_scoped_id(cs)?;
            if !chk_keys.contains(cs) {
                return Err(CoreError::InvalidPack(format!(
                    "branch {bname:?} references undefined check {cs:?}"
                )));
            }
        }
        for cf_ref in cfw {
            let cs = cf_ref.as_text()?;
            validate_scoped_id(cs)?;
            if cs != "ast:markdown_docs_only" && !reg_keys.contains(cs) {
                return Err(CoreError::InvalidPack(format!(
                    "branch {bname:?} carry_forward references unknown token {cs:?}"
                )));
            }
        }
    }

    for (k, v) in arr[8].as_map()? {
        validate_segment_id(k.as_text()?)?;
        let rte = v.as_array()?;
        if rte.len() != 4 {
            return Err(CoreError::InvalidPack(
                "ReleaseTrackEntry must have 4 fields".into(),
            ));
        }
        let sbrs = rte[0].as_array()?;
        if !(1..=32).contains(&sbrs.len()) {
            return Err(CoreError::InvalidPack(
                "ReleaseTrackEntry.source_branches outside 1..=32".into(),
            ));
        }
        for sb in sbrs {
            validate_slash_id(sb.as_text()?)?;
        }
        let bcid = rte[1].as_text()?;
        validate_scoped_id(bcid)?;
        let rel_chks = rte[2].as_array()?;
        if !chk_keys.contains(bcid) || rel_chks.len() > 128 {
            return Err(CoreError::InvalidPack(
                "ReleaseTrackEntry check references invalid".into(),
            ));
        }
        for rc in rel_chks {
            if !chk_keys.contains(rc.as_text()?) {
                return Err(CoreError::InvalidPack(
                    "ReleaseTrackEntry release_check undefined".into(),
                ));
            }
        }
        if rte[3].as_u64()? > 1 {
            return Err(CoreError::InvalidPack(
                "ReleaseTrackEntry.on_release_check_failure invalid".into(),
            ));
        }
    }

    let cons = arr[9].as_array()?;
    if cons.len() > 64 {
        return Err(CoreError::InvalidPack("PolicyConfig.consumers > 64".into()));
    }
    for ce_val in cons {
        let ce = ce_val.as_array()?;
        if ce.len() != 4 {
            return Err(CoreError::InvalidPack(
                "consumers entry must have 4 fields".into(),
            ));
        }
        validate_segment_id(ce[0].as_text()?)?;
        validate_slash_id(ce[1].as_text()?)?;
        let cids = ce[2].as_array()?;
        if !(1..=128).contains(&cids.len()) {
            return Err(CoreError::InvalidPack(
                "consumer check_ids outside 1..=128".into(),
            ));
        }
        for c in cids {
            validate_scoped_id(c.as_text()?)?;
        }
        if ce[3].as_u64()? > 1 {
            return Err(CoreError::InvalidPack(
                "consumer mode must be 0 or 1".into(),
            ));
        }
    }

    let exps = arr[10].as_array()?;
    if exps.len() > 256 {
        return Err(CoreError::InvalidPack(
            "PolicyConfig.export_rules > 256".into(),
        ));
    }
    for ex_val in exps {
        let ex = ex_val.as_array()?;
        if ex.len() != 2 || !(1..=512).contains(&ex[0].as_text()?.len()) || ex[1].as_u64()? > 1 {
            return Err(CoreError::InvalidPack("export_rules entry invalid".into()));
        }
    }
    Ok(())
}

/// Derive `(PolicyDigest, PolicyConfig)` directly from `.wvn/policy.cbor` (and cross-check against
/// `.wvn/policy.toml` + `PolicyConfig` `kind = 13`) inside a verified `Tree` closure, resolving
/// policy blobs lazily on demand from `MemberStore`.
#[allow(clippy::too_many_arguments)]
pub fn effective_policy_from_tree(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    flat_files: &BTreeMap<String, FlatEntry>,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
    allow_future_redaction: bool,
    skip_toml_check: bool,
) -> Result<Option<(Digest, CborValue)>> {
    let has_cbor = flat_files.contains_key(".wvn/policy.cbor");
    let has_toml = flat_files.contains_key(".wvn/policy.toml");
    if !has_cbor {
        if has_toml && !skip_toml_check {
            return Err(CoreError::InvalidPack(
                "Tree contains .wvn/policy.toml without compiled .wvn/policy.cbor".into(),
            ));
        }
        return Ok(Some((
            bootstrap_policy_digest(repo_alg),
            bootstrap_policy_obj(),
        )));
    }
    match flat_files.get(".wvn/policy.cbor") {
        Some(FlatEntry::File(f)) if !f.is_chunked && !f.executable => {}
        _ => {
            return Err(CoreError::InvalidPack(
                ".wvn/policy.cbor must be a non-chunked non-executable regular File".into(),
            ));
        }
    }
    let raw_pol_opt = resolve_flat_file_bytes(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        flat_files.get(".wvn/policy.cbor"),
        ordinal,
        visible_packs,
        allow_future_redaction,
        allow_future_redaction,
        false,
    )?;
    let Some(raw_pol) = raw_pol_opt else {
        if allow_future_redaction {
            return Ok(None);
        }
        return Err(CoreError::InvalidPack(
            ".wvn/policy.cbor cannot be redacted".into(),
        ));
    };
    let pol_obj = cbor_decode(&raw_pol)?;
    validate_policy_config_bounds(&pol_obj)?;
    let pol_dig = domain_digest(repo_alg, domains::POLICY, &raw_pol);
    let k13_raw = resolve_member_checked(
        store,
        live_redacted,
        repo_id,
        repo_alg,
        &pol_dig,
        MemberKind::PolicyConfig,
        ordinal,
        visible_packs,
        false,
        false,
    )?;
    if k13_raw.as_deref() != Some(raw_pol.as_slice()) {
        return Err(CoreError::InvalidPack(
            ".wvn/policy.cbor bytes disagree with .widx PolicyConfig (kind=13)".into(),
        ));
    }
    if has_toml && !skip_toml_check {
        match flat_files.get(".wvn/policy.toml") {
            Some(FlatEntry::File(f)) if !f.is_chunked && !f.executable => {}
            _ => {
                return Err(CoreError::InvalidPack(
                    ".wvn/policy.toml must be a non-chunked non-executable regular File".into(),
                ));
            }
        }
        if let Some(raw_toml) = resolve_flat_file_bytes(
            store,
            live_redacted,
            repo_id,
            repo_alg,
            flat_files.get(".wvn/policy.toml"),
            ordinal,
            visible_packs,
            true,
            allow_future_redaction,
            false,
        )? {
            verify_policy_toml_consistency(
                store,
                live_redacted,
                repo_id,
                repo_alg,
                &raw_toml,
                &pol_obj,
                ordinal,
                visible_packs,
            )?;
        }
    }
    Ok(Some((pol_dig, pol_obj)))
}

const BRANCH_TOML_KEYS: &[&str] = &[
    "auto_enqueue",
    "auto_land",
    "max_batch_size",
    "max_parallel_lanes",
    "assurance",
    "approver_roles",
    "require_human_sponsor",
    "independent_sponsor_approval",
    "ready_checks",
    "landing_checks",
    "carry_forward",
    "approval_carry_forward",
];

const CHECK_TOML_KEYS: &[&str] = &[
    "command",
    "command_argv",
    "platform",
    "assurance",
    "variants",
    "max_age_ms",
    "min_discovered_tests",
    "strict_inputs",
    "is_diff_relative",
    "git_bundle_base",
    "idempotent_hermetic_dup_safe",
    "scope_rules",
    "flake_retries",
    "drivers",
    "driver_paths",
    "check_spec_digest",
    "approved_env_fingerprints",
];

const TOP_POLICY_TOML_KEYS: &[&str] = &[
    "policy_owners",
    "min_break_glass_owners",
    "slot_preserve_caches",
    "slot_local_projections",
    "checks",
    "regenerators",
    "branches",
    "releases",
    "release_tracks",
    "consumers",
    "export_rules",
];

fn parse_role_item(v: &TomlValue) -> Result<u64> {
    if let Some(n) = v.as_int() {
        if (0..=5).contains(&n) {
            return Ok(n as u64);
        }
    }
    if let Some(s) = v.as_str() {
        return match s {
            "GlobalAdmin" => Ok(0),
            "RepoAdmin" => Ok(1),
            "Lead" => Ok(2),
            "HumanReviewer" => Ok(3),
            "PolicyOwner" => Ok(4),
            "ReleaseOwner" => Ok(5),
            _ => Err(CoreError::protocol(
                "ERR_POLICY_TOML_INVALID",
                format!("invalid role {s:?}"),
            )),
        };
    }
    Err(CoreError::protocol(
        "ERR_POLICY_TOML_INVALID",
        "invalid role",
    ))
}

fn parse_assurance_item(v: &TomlValue) -> Result<u64> {
    if let Some(n) = v.as_int() {
        if n == 0 || n == 1 {
            return Ok(n as u64);
        }
    }
    if let Some(s) = v.as_str() {
        return match s.to_ascii_lowercase().as_str() {
            "guided" => Ok(0),
            "protected" => Ok(1),
            _ => Err(CoreError::protocol(
                "ERR_POLICY_TOML_INVALID",
                format!("invalid assurance {s:?}"),
            )),
        };
    }
    Err(CoreError::protocol(
        "ERR_POLICY_TOML_INVALID",
        "invalid assurance",
    ))
}

fn toml_str_list(v: &TomlValue) -> Option<Vec<String>> {
    let arr = v.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for x in arr {
        out.push(x.as_str()?.to_owned());
    }
    Some(out)
}

fn cbor_str_list(v: &CborValue) -> Result<Vec<String>> {
    let arr = v.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for x in arr {
        out.push(x.as_text()?.to_owned());
    }
    Ok(out)
}

fn cbor_u64_list(v: &CborValue) -> Result<Vec<u64>> {
    let arr = v.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for x in arr {
        out.push(x.as_u64()?);
    }
    Ok(out)
}

fn check_branch_toml_against_cbor(
    bk: &str,
    bdict: &BTreeMap<String, TomlValue>,
    bpe: &[CborValue],
) -> Result<()> {
    for k in bdict.keys() {
        if !BRANCH_TOML_KEYS.contains(&k.as_str()) {
            return Err(CoreError::protocol(
                "ERR_POLICY_TOML_UNKNOWN_KEY",
                format!("unknown branch key {k:?} on {bk:?}"),
            ));
        }
    }
    if bdict.contains_key("carry_forward") && bdict.contains_key("approval_carry_forward") {
        return Err(CoreError::protocol(
            "ERR_POLICY_TOML_INVALID",
            format!("duplicate carry_forward and approval_carry_forward on {bk:?}"),
        ));
    }
    let mismatch = |f: &str| {
        CoreError::protocol(
            "ERR_POLICY_TOML_CBOR_MISMATCH",
            format!("branch {bk}.{f} disagrees with .wvn/policy.cbor"),
        )
    };

    let check_bool = |name: &str, idx: usize, def: bool| -> Result<()> {
        let want = bpe[idx].as_bool()?;
        match bdict.get(name) {
            Some(v) if v.as_bool() == Some(want) => Ok(()),
            None if want == def => Ok(()),
            _ => Err(mismatch(name)),
        }
    };
    let check_int = |name: &str, idx: usize, def: u64| -> Result<()> {
        let want = bpe[idx].as_u64()?;
        match bdict.get(name) {
            Some(v) if v.as_int().and_then(|n| u64::try_from(n).ok()) == Some(want) => Ok(()),
            None if want == def => Ok(()),
            _ => Err(mismatch(name)),
        }
    };
    let check_slist = |name: &str, idx: usize| -> Result<()> {
        let want = cbor_str_list(&bpe[idx])?;
        match bdict.get(name) {
            Some(v) if toml_str_list(v).as_deref() == Some(want.as_slice()) => Ok(()),
            None if want.is_empty() => Ok(()),
            _ => Err(mismatch(name)),
        }
    };

    check_bool("auto_enqueue", 0, false)?;
    check_bool("auto_land", 1, false)?;
    check_int("max_batch_size", 2, 8)?;
    check_int("max_parallel_lanes", 3, 4)?;
    let want_assur = bpe[4].as_u64()?;
    match bdict.get("assurance") {
        Some(v) if parse_assurance_item(v)? == want_assur => {}
        None if want_assur == 1 => {}
        _ => return Err(mismatch("assurance")),
    }
    let want_roles = cbor_u64_list(&bpe[5])?;
    match bdict.get("approver_roles") {
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| mismatch("approver_roles"))?;
            if arr.is_empty() {
                return Err(mismatch("approver_roles"));
            }
            let got: Vec<u64> = arr.iter().map(parse_role_item).collect::<Result<_>>()?;
            if got != want_roles {
                return Err(mismatch("approver_roles"));
            }
        }
        None => {
            if want_roles != [0, 1, 2] {
                return Err(mismatch("approver_roles"));
            }
        }
    }
    check_bool("require_human_sponsor", 6, false)?;
    check_bool("independent_sponsor_approval", 7, false)?;
    check_slist("ready_checks", 8)?;
    check_slist("landing_checks", 9)?;

    let want_cf = cbor_str_list(&bpe[10])?;
    let cf_val = bdict
        .get("approval_carry_forward")
        .or_else(|| bdict.get("carry_forward"));
    match cf_val {
        Some(v) if toml_str_list(v).as_deref() == Some(want_cf.as_slice()) => Ok(()),
        None if want_cf.is_empty() => Ok(()),
        _ => Err(mismatch("approval_carry_forward")),
    }
}

/// Complete compilation-equivalence check between `.wvn/policy.toml` (strict TOML 1.0.0) and
/// `.wvn/policy.cbor` (`PS-WIRE-POL-02`).
#[allow(clippy::too_many_arguments)]
pub fn verify_policy_toml_consistency(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo_id: &str,
    repo_alg: HashAlg,
    raw_toml: &[u8],
    pol_obj: &CborValue,
    ordinal: u64,
    visible_packs: &PackCut<'_>,
) -> Result<()> {
    let text = std::str::from_utf8(raw_toml).map_err(|e| {
        CoreError::protocol("ERR_POLICY_TOML_INVALID", format!("non-UTF8 toml: {e}"))
    })?;
    let doc = parse_policy_toml(text)?;
    let pol = pol_obj.as_array()?;

    for k in doc.keys() {
        if !TOP_POLICY_TOML_KEYS.contains(&k.as_str()) && !BRANCH_TOML_KEYS.contains(&k.as_str()) {
            return Err(CoreError::protocol(
                "ERR_POLICY_TOML_UNKNOWN_KEY",
                format!("unknown top-level policy key {k:?}"),
            ));
        }
    }
    if doc.contains_key("releases") && doc.contains_key("release_tracks") {
        return Err(CoreError::protocol(
            "ERR_POLICY_TOML_INVALID",
            "duplicate [releases] and [release_tracks]",
        ));
    }

    let mismatch = |msg: &str| CoreError::protocol("ERR_POLICY_TOML_CBOR_MISMATCH", msg);

    // 1. Top-level scalars/lists.
    let want_owners = cbor_u64_list(&pol[1])?;
    match doc.get("policy_owners") {
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| mismatch("policy_owners"))?;
            if arr.is_empty() {
                return Err(mismatch("policy_owners"));
            }
            let got: Vec<u64> = arr.iter().map(parse_role_item).collect::<Result<_>>()?;
            if got != want_owners {
                return Err(mismatch("policy_owners disagrees with .wvn/policy.cbor"));
            }
        }
        None if want_owners != [0] => {
            return Err(mismatch("policy_owners omitted in .wvn/policy.toml"));
        }
        None => {}
    }

    let want_mbg = pol[2].as_u64()?;
    match doc.get("min_break_glass_owners") {
        Some(v) if v.as_int().and_then(|n| u64::try_from(n).ok()) == Some(want_mbg) => {}
        None if want_mbg == 1 => {}
        _ => return Err(mismatch("min_break_glass_owners disagrees")),
    }

    let want_spc = cbor_str_list(&pol[3])?;
    match doc.get("slot_preserve_caches") {
        Some(v) if toml_str_list(v).as_deref() == Some(want_spc.as_slice()) => {}
        None if want_spc.is_empty() => {}
        _ => return Err(mismatch("slot_preserve_caches disagrees")),
    }
    let want_slp = cbor_str_list(&pol[4])?;
    match doc.get("slot_local_projections") {
        Some(v) if toml_str_list(v).as_deref() == Some(want_slp.as_slice()) => {}
        None if want_slp.is_empty() => {}
        _ => return Err(mismatch("slot_local_projections disagrees")),
    }

    // 2. Branches (supporting top-level shorthand for `main` + `[branches.<SlashId>]`).
    let c_brs = cbor_text_map(&pol[7])?;
    let mut shorthand_main: BTreeMap<String, TomlValue> = BTreeMap::new();
    for &k in BRANCH_TOML_KEYS {
        if let Some(v) = doc.get(k) {
            shorthand_main.insert(k.to_owned(), v.clone());
        }
    }
    let mut toml_branches: BTreeMap<String, BTreeMap<String, TomlValue>> = BTreeMap::new();
    if let Some(raw_brs) = doc.get("branches") {
        let bt = raw_brs.as_table().ok_or_else(|| {
            CoreError::protocol("ERR_POLICY_TOML_INVALID", "[branches] must be a table")
        })?;
        for (bk, bv) in bt {
            let sub = bv.as_table().ok_or_else(|| {
                CoreError::protocol(
                    "ERR_POLICY_TOML_INVALID",
                    format!("[branches.{bk}] must be a table"),
                )
            })?;
            toml_branches.insert(bk.clone(), sub.clone());
        }
    }
    if !shorthand_main.is_empty() {
        if let Some(existing) = toml_branches.get_mut("main") {
            for (k, v) in shorthand_main {
                if existing.contains_key(&k) {
                    return Err(CoreError::protocol(
                        "ERR_POLICY_TOML_INVALID",
                        "duplicate top-level and [branches.main] setting",
                    ));
                }
                existing.insert(k, v);
            }
        } else {
            toml_branches.insert("main".to_owned(), shorthand_main);
        }
    }
    if toml_branches.is_empty() && c_brs.len() == 1 && c_brs.contains_key("main") {
        toml_branches.insert("main".to_owned(), BTreeMap::new());
    }
    if toml_branches.len() != c_brs.len() || !toml_branches.keys().all(|k| c_brs.contains_key(k)) {
        return Err(mismatch(
            "branch set in .wvn/policy.toml disagrees with .wvn/policy.cbor",
        ));
    }
    for (bk, bv) in &toml_branches {
        check_branch_toml_against_cbor(bk, bv, c_brs[bk].as_array()?)?;
    }

    // 3. Regenerators.
    let c_regs = cbor_text_map(&pol[6])?;
    match doc.get("regenerators") {
        None => {
            if !c_regs.is_empty() {
                return Err(mismatch("[regenerators] omitted in .wvn/policy.toml"));
            }
        }
        Some(raw_regs) => {
            let rt = raw_regs.as_table().ok_or_else(|| {
                CoreError::protocol("ERR_POLICY_TOML_INVALID", "[regenerators] must be a table")
            })?;
            if rt.len() != c_regs.len() || !rt.keys().all(|k| c_regs.contains_key(k)) {
                return Err(mismatch("[regenerators] keys disagree"));
            }
            for (rk, rv) in rt {
                let rtab = rv.as_table().ok_or_else(|| {
                    CoreError::protocol("ERR_POLICY_TOML_UNKNOWN_KEY", "invalid [regenerators]")
                })?;
                for k in rtab.keys() {
                    if !matches!(
                        k.as_str(),
                        "tier" | "check_id" | "allowed_paths" | "lock_format"
                    ) {
                        return Err(CoreError::protocol(
                            "ERR_POLICY_TOML_UNKNOWN_KEY",
                            format!("unknown key {k:?} in [regenerators.{rk}]"),
                        ));
                    }
                }
                let rge = c_regs[rk].as_array()?;
                if rtab
                    .get("tier")
                    .and_then(TomlValue::as_int)
                    .and_then(|n| u64::try_from(n).ok())
                    != Some(rge[0].as_u64()?)
                {
                    return Err(mismatch("regenerator tier disagrees"));
                }
                if rtab.get("check_id").and_then(TomlValue::as_str) != Some(rge[1].as_text()?) {
                    return Err(mismatch("regenerator check_id disagrees"));
                }
                if rtab.get("allowed_paths").and_then(toml_str_list)
                    != Some(cbor_str_list(&rge[2])?)
                {
                    return Err(mismatch("regenerator allowed_paths disagrees"));
                }
                match rtab.get("lock_format") {
                    Some(lf) => {
                        let got: Option<u64> = if let Some(s) = lf.as_str() {
                            match s.to_ascii_lowercase().as_str() {
                                "cargo" => Some(0),
                                "bun" => Some(1),
                                _ => None,
                            }
                        } else {
                            lf.as_int().and_then(|n| u64::try_from(n).ok())
                        };
                        if rge[3].is_null() || got != Some(rge[3].as_u64()?) {
                            return Err(mismatch("regenerator lock_format disagrees"));
                        }
                    }
                    None if !rge[3].is_null() => {
                        return Err(mismatch("regenerator lock_format omitted"));
                    }
                    None => {}
                }
            }
        }
    }

    // 4. Releases (`[releases]` or `[release_tracks]`).
    let c_rels = cbor_text_map(&pol[8])?;
    let rel_sec = doc.get("release_tracks").or_else(|| doc.get("releases"));
    match rel_sec {
        None => {
            if !c_rels.is_empty() {
                return Err(mismatch("[releases] omitted in .wvn/policy.toml"));
            }
        }
        Some(raw_rels) => {
            let rt = raw_rels.as_table().ok_or_else(|| {
                CoreError::protocol("ERR_POLICY_TOML_INVALID", "[releases] must be a table")
            })?;
            if rt.len() != c_rels.len() || !rt.keys().all(|k| c_rels.contains_key(k)) {
                return Err(mismatch("[releases] keys disagree"));
            }
            for (trk, tv) in rt {
                let ttab = tv.as_table().ok_or_else(|| {
                    CoreError::protocol("ERR_POLICY_TOML_UNKNOWN_KEY", "invalid [releases]")
                })?;
                for k in ttab.keys() {
                    if !matches!(
                        k.as_str(),
                        "source_branches"
                            | "build_check_id"
                            | "release_checks"
                            | "on_release_check_failure"
                    ) {
                        return Err(CoreError::protocol(
                            "ERR_POLICY_TOML_UNKNOWN_KEY",
                            format!("unknown key {k:?} in [releases.{trk}]"),
                        ));
                    }
                }
                let rte = c_rels[trk].as_array()?;
                if ttab.get("source_branches").and_then(toml_str_list)
                    != Some(cbor_str_list(&rte[0])?)
                {
                    return Err(mismatch("release source_branches disagrees"));
                }
                if ttab.get("build_check_id").and_then(TomlValue::as_str) != Some(rte[1].as_text()?)
                {
                    return Err(mismatch("release build_check_id disagrees"));
                }
                let got_rchks = match ttab.get("release_checks") {
                    Some(v) => toml_str_list(v).ok_or_else(|| mismatch("release_checks"))?,
                    None => Vec::new(),
                };
                if got_rchks != cbor_str_list(&rte[2])? {
                    return Err(mismatch("release_checks disagrees"));
                }
                let got_of: Option<u64> = match ttab.get("on_release_check_failure") {
                    None => Some(0),
                    Some(v) => {
                        if let Some(s) = v.as_str() {
                            match s.to_ascii_lowercase().as_str() {
                                "alert_only" => Some(0),
                                "auto_revert" => Some(1),
                                _ => None,
                            }
                        } else {
                            v.as_int().and_then(|n| u64::try_from(n).ok())
                        }
                    }
                };
                if got_of != Some(rte[3].as_u64()?) {
                    return Err(mismatch("on_release_check_failure disagrees"));
                }
            }
        }
    }

    // 5. Consumers & export_rules.
    let c_cons = pol[9].as_array()?;
    match doc.get("consumers") {
        None => {
            if !c_cons.is_empty() {
                return Err(mismatch("[[consumers]] omitted in .wvn/policy.toml"));
            }
        }
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| {
                CoreError::protocol("ERR_POLICY_TOML_INVALID", "[[consumers]] must be array")
            })?;
            if arr.len() != c_cons.len() {
                return Err(mismatch("[[consumers]] length disagrees"));
            }
            for (cv, ce_val) in arr.iter().zip(c_cons.iter()) {
                let ctab = cv.as_table().ok_or_else(|| {
                    CoreError::protocol("ERR_POLICY_TOML_UNKNOWN_KEY", "invalid [[consumers]]")
                })?;
                for k in ctab.keys() {
                    if !matches!(
                        k.as_str(),
                        "downstream_repo" | "downstream_branch" | "check_ids" | "mode"
                    ) {
                        return Err(CoreError::protocol(
                            "ERR_POLICY_TOML_UNKNOWN_KEY",
                            format!("unknown [[consumers]] key {k:?}"),
                        ));
                    }
                }
                let ce = ce_val.as_array()?;
                let cm: Option<u64> = match ctab.get("mode") {
                    None => Some(0),
                    Some(mv) => {
                        if let Some(s) = mv.as_str() {
                            match s.to_ascii_lowercase().as_str() {
                                "required" => Some(0),
                                "advisory" => Some(1),
                                _ => None,
                            }
                        } else {
                            mv.as_int().and_then(|n| u64::try_from(n).ok())
                        }
                    }
                };
                if ctab.get("downstream_repo").and_then(TomlValue::as_str) != Some(ce[0].as_text()?)
                    || ctab.get("downstream_branch").and_then(TomlValue::as_str)
                        != Some(ce[1].as_text()?)
                    || ctab.get("check_ids").and_then(toml_str_list) != Some(cbor_str_list(&ce[2])?)
                    || cm != Some(ce[3].as_u64()?)
                {
                    return Err(mismatch("[[consumers]] disagrees with .wvn/policy.cbor"));
                }
            }
        }
    }

    let c_exps = pol[10].as_array()?;
    match doc.get("export_rules") {
        None => {
            if !c_exps.is_empty() {
                return Err(mismatch("[[export_rules]] omitted in .wvn/policy.toml"));
            }
        }
        Some(v) => {
            let arr = v.as_array().ok_or_else(|| {
                CoreError::protocol("ERR_POLICY_TOML_INVALID", "[[export_rules]] must be array")
            })?;
            if arr.len() != c_exps.len() {
                return Err(mismatch("[[export_rules]] length disagrees"));
            }
            for (ev, ex_val) in arr.iter().zip(c_exps.iter()) {
                let etab = ev.as_table().ok_or_else(|| {
                    CoreError::protocol("ERR_POLICY_TOML_UNKNOWN_KEY", "invalid [[export_rules]]")
                })?;
                for k in etab.keys() {
                    if !matches!(k.as_str(), "glob" | "mode") {
                        return Err(CoreError::protocol(
                            "ERR_POLICY_TOML_UNKNOWN_KEY",
                            format!("unknown [[export_rules]] key {k:?}"),
                        ));
                    }
                }
                let ex = ex_val.as_array()?;
                let em: Option<u64> = match etab.get("mode") {
                    None => Some(0),
                    Some(mv) => {
                        if let Some(s) = mv.as_str() {
                            match s.to_ascii_lowercase().as_str() {
                                "lfs" => Some(0),
                                "skip" => Some(1),
                                _ => None,
                            }
                        } else {
                            mv.as_int().and_then(|n| u64::try_from(n).ok())
                        }
                    }
                };
                if etab.get("glob").and_then(TomlValue::as_str) != Some(ex[0].as_text()?)
                    || em != Some(ex[1].as_u64()?)
                {
                    return Err(mismatch("[[export_rules]] disagrees with .wvn/policy.cbor"));
                }
            }
        }
    }

    // 6. Checks (`[checks.<id>]`).
    let c_chks = cbor_text_map(&pol[5])?;
    let empty_table = BTreeMap::new();
    let toml_chks = match doc.get("checks") {
        None => &empty_table,
        Some(v) => v.as_table().ok_or_else(|| {
            CoreError::protocol("ERR_POLICY_TOML_INVALID", "[checks] must be a table")
        })?,
    };
    if toml_chks.len() != c_chks.len() || !toml_chks.keys().all(|k| c_chks.contains_key(k)) {
        return Err(mismatch(
            "[checks] keys in .wvn/policy.toml disagree with .wvn/policy.cbor",
        ));
    }
    for (cid, pce_val) in &c_chks {
        let pce = pce_val.as_array()?;
        let t_chk = toml_chks[cid].as_table().ok_or_else(|| {
            CoreError::protocol(
                "ERR_POLICY_TOML_UNKNOWN_KEY",
                format!("invalid [checks.{cid}]"),
            )
        })?;
        for k in t_chk.keys() {
            if !CHECK_TOML_KEYS.contains(&k.as_str()) {
                return Err(CoreError::protocol(
                    "ERR_POLICY_TOML_UNKNOWN_KEY",
                    format!("unknown key {k:?} in [checks.{cid}]"),
                ));
            }
        }
        if t_chk.contains_key("command") && t_chk.contains_key("command_argv") {
            return Err(CoreError::protocol(
                "ERR_POLICY_TOML_INVALID",
                "duplicate command and command_argv",
            ));
        }
        if t_chk.contains_key("drivers") && t_chk.contains_key("driver_paths") {
            return Err(CoreError::protocol(
                "ERR_POLICY_TOML_INVALID",
                "duplicate drivers and driver_paths",
            ));
        }
        let got_plat = t_chk
            .get("platform")
            .and_then(TomlValue::as_str)
            .unwrap_or("linux");
        if got_plat != pce[1].as_text()? {
            return Err(mismatch("check platform disagrees"));
        }
        let got_assur = match t_chk.get("assurance") {
            Some(v) => parse_assurance_item(v)?,
            None => 1,
        };
        if got_assur != pce[2].as_u64()? {
            return Err(mismatch("check assurance disagrees"));
        }
        let got_vars = match t_chk.get("variants") {
            Some(v) => toml_str_list(v).ok_or_else(|| mismatch("check variants"))?,
            None => vec!["default".to_owned()],
        };
        if got_vars != cbor_str_list(&pce[3])? {
            return Err(mismatch("check variants disagree"));
        }
        match t_chk.get("max_age_ms") {
            Some(v) => {
                if pce[5].is_null()
                    || v.as_int().and_then(|n| u64::try_from(n).ok()) != Some(pce[5].as_u64()?)
                {
                    return Err(mismatch("check max_age_ms disagrees"));
                }
            }
            None if !pce[5].is_null() => return Err(mismatch("check max_age_ms omitted")),
            None => {}
        }
        match t_chk.get("min_discovered_tests") {
            Some(v) => {
                if pce[6].is_null()
                    || v.as_int().and_then(|n| u64::try_from(n).ok()) != Some(pce[6].as_u64()?)
                {
                    return Err(mismatch("check min_discovered_tests disagrees"));
                }
            }
            None if !pce[6].is_null() => {
                return Err(mismatch("check min_discovered_tests omitted"));
            }
            None => {}
        }
        let t_envs = t_chk
            .get("approved_env_fingerprints")
            .and_then(toml_str_list)
            .ok_or_else(|| mismatch("approved_env_fingerprints required in .wvn/policy.toml"))?;
        let pce_envs = pce[4].as_array()?;
        if t_envs.len() != pce_envs.len() {
            return Err(mismatch("approved_env_fingerprints length mismatch"));
        }
        for (te_s, pe_val) in t_envs.iter().zip(pce_envs.iter()) {
            let pe_d = Digest::from_cbor(pe_val)?;
            let eh = pe_d.to_hex();
            let low = te_s.to_ascii_lowercase();
            if low != eh && low != format!("{}:{eh}", pe_d.alg() as u8) {
                return Err(mismatch("approved_env_fingerprints disagrees"));
            }
        }

        let cs_dig = Digest::from_cbor(&pce[0])?;
        let has_cs_dig = t_chk.contains_key("check_spec_digest");
        let has_cmd = t_chk.contains_key("command") || t_chk.contains_key("command_argv");
        if !(has_cs_dig || has_cmd) {
            return Err(mismatch("check must declare check_spec_digest or command"));
        }
        if let Some(cs_str) = t_chk.get("check_spec_digest") {
            let s = cs_str
                .as_str()
                .ok_or_else(|| mismatch("check_spec_digest must be string"))?
                .to_ascii_lowercase();
            let eh = cs_dig.to_hex();
            if s != eh && s != format!("{}:{eh}", cs_dig.alg() as u8) {
                return Err(mismatch("check_spec_digest disagrees"));
            }
        }

        let cs_fields_used = [
            "command",
            "command_argv",
            "drivers",
            "driver_paths",
            "strict_inputs",
            "is_diff_relative",
            "git_bundle_base",
            "idempotent_hermetic_dup_safe",
            "scope_rules",
            "flake_retries",
        ]
        .iter()
        .any(|&k| t_chk.contains_key(k));

        if !has_cs_dig || cs_fields_used {
            let cs_raw = resolve_member_checked(
                store,
                live_redacted,
                repo_id,
                repo_alg,
                &cs_dig,
                MemberKind::CheckSpec,
                ordinal,
                visible_packs,
                false,
                false,
            )
            .ok()
            .flatten()
            .ok_or_else(|| {
                CoreError::protocol(
                    "ERR_POLICY_CHECKSPEC_UNAVAILABLE",
                    format!(
                        "[checks.{cid}] CheckSpec absent from pack closure at ordinal {ordinal}"
                    ),
                )
            })?;
            let cs_val = cbor_decode(&cs_raw)?;
            validate_check_spec_obj(&cs_val)?;
            let cs_obj = cs_val.as_array()?;
            if cs_obj[1].as_text()? != cid {
                return Err(mismatch("CheckSpec.check_id disagrees"));
            }
            if let Some(cmd_val) = t_chk.get("command").or_else(|| t_chk.get("command_argv")) {
                let got_cmd = toml_str_list(cmd_val).ok_or_else(|| mismatch("command"))?;
                if got_cmd != cbor_str_list(&cs_obj[2])? {
                    return Err(mismatch("command disagrees with CheckSpec"));
                }
            } else if !has_cs_dig {
                return Err(mismatch("command required when check_spec_digest omitted"));
            }

            let want_strict = match t_chk.get("strict_inputs") {
                Some(v) => v.as_bool().ok_or_else(|| mismatch("strict_inputs"))?,
                None => false,
            };
            if cs_obj[3].as_bool()? != want_strict {
                return Err(mismatch("strict_inputs disagrees with CheckSpec"));
            }
            let want_diff = match t_chk.get("is_diff_relative") {
                Some(v) => v.as_bool().ok_or_else(|| mismatch("is_diff_relative"))?,
                None => false,
            };
            if cs_obj[4].as_bool()? != want_diff {
                return Err(mismatch("is_diff_relative disagrees with CheckSpec"));
            }
            let want_gbase = match t_chk.get("git_bundle_base") {
                Some(v) => v.as_bool().ok_or_else(|| mismatch("git_bundle_base"))?,
                None => false,
            };
            if cs_obj[5].as_bool()? != want_gbase {
                return Err(mismatch("git_bundle_base disagrees with CheckSpec"));
            }
            let want_idem = match t_chk.get("idempotent_hermetic_dup_safe") {
                Some(v) => v
                    .as_bool()
                    .ok_or_else(|| mismatch("idempotent_hermetic_dup_safe"))?,
                None => want_strict,
            };
            if cs_obj[6].as_bool()? != want_idem {
                return Err(mismatch("idempotent_hermetic_dup_safe disagrees"));
            }
            let want_rules = match t_chk.get("scope_rules") {
                Some(v) => toml_str_list(v).ok_or_else(|| mismatch("scope_rules"))?,
                None => Vec::new(),
            };
            if cbor_str_list(&cs_obj[8])? != want_rules {
                return Err(mismatch("scope_rules disagrees with CheckSpec"));
            }
            let want_retries = match t_chk.get("flake_retries") {
                Some(v) => v
                    .as_int()
                    .and_then(|n| u64::try_from(n).ok())
                    .ok_or_else(|| mismatch("flake_retries"))?,
                None => 0,
            };
            if cs_obj[10].as_u64()? != want_retries {
                return Err(mismatch("flake_retries disagrees with CheckSpec"));
            }
            if !has_cs_dig && !cs_obj[9].is_null() && cs_obj[9] != pce[6] {
                return Err(mismatch("CheckSpec.min_discovered_tests disagrees"));
            }

            let cs_drv_map = cbor_text_map(&cs_obj[7])?;
            let drv_toml = t_chk.get("drivers").or_else(|| t_chk.get("driver_paths"));
            match drv_toml {
                None => {
                    if !cs_drv_map.is_empty() {
                        return Err(mismatch("drivers omitted in .wvn/policy.toml"));
                    }
                }
                Some(TomlValue::Array(arr)) => {
                    if !has_cs_dig && !arr.is_empty() {
                        return Err(mismatch(
                            "drivers list without check_spec_digest cannot pin driver digests",
                        ));
                    }
                    let mut got_names: Vec<String> = arr
                        .iter()
                        .map(|x| x.as_str().map(str::to_owned))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| mismatch("drivers list must contain strings"))?;
                    got_names.sort();
                    let want_names: Vec<String> = cs_drv_map.keys().cloned().collect();
                    if got_names != want_names {
                        return Err(mismatch("drivers list disagrees with CheckSpec"));
                    }
                }
                Some(TomlValue::Table(dtab)) => {
                    if dtab.len() != cs_drv_map.len()
                        || !dtab.keys().all(|k| cs_drv_map.contains_key(k))
                    {
                        return Err(mismatch("drivers keys disagree with CheckSpec"));
                    }
                    for (dk, dv) in dtab {
                        let pair = cs_drv_map[dk].as_array()?;
                        let drv_dig = Digest::from_cbor(&pair[0])?;
                        let drv_exe = pair[1].as_bool()?;
                        let dh = drv_dig.to_hex();
                        let prefixed = format!("{}:{dh}", drv_dig.alg() as u8);
                        match dv {
                            TomlValue::Str(s) => {
                                let low = s.to_ascii_lowercase();
                                if (low != dh && low != prefixed) || !drv_exe {
                                    return Err(mismatch(
                                        "bare driver digest requires executable=true and matching digest",
                                    ));
                                }
                            }
                            TomlValue::Table(sub) => {
                                if sub.len() != 2
                                    || !sub.contains_key("digest")
                                    || !sub.contains_key("executable")
                                {
                                    return Err(CoreError::protocol(
                                        "ERR_POLICY_TOML_INVALID",
                                        "driver table must specify digest and executable",
                                    ));
                                }
                                let ds = sub["digest"]
                                    .as_str()
                                    .ok_or_else(|| mismatch("driver digest"))?
                                    .to_ascii_lowercase();
                                let de = sub["executable"]
                                    .as_bool()
                                    .ok_or_else(|| mismatch("driver executable"))?;
                                if (ds != dh && ds != prefixed) || de != drv_exe {
                                    return Err(mismatch("driver table disagrees with CheckSpec"));
                                }
                            }
                            _ => {
                                return Err(CoreError::protocol(
                                    "ERR_POLICY_TOML_INVALID",
                                    "invalid driver value type",
                                ));
                            }
                        }
                    }
                }
                Some(_) => {
                    return Err(CoreError::protocol(
                        "ERR_POLICY_TOML_INVALID",
                        "drivers must be list or table",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// `PS-MUT-LAND-01(e)` monotone single policy tightening check:
/// True iff `c_pol` differs from `b_pol` solely by:
/// (i) adding one check to one branch (optionally defining that one new check in `checks`), OR
/// (ii) tightening one existing check's `max_age_ms` (`None -> Some(t)` or `Some(old) -> Some(new < old)`).
#[must_use]
pub fn is_monotone_single_policy_tightening(b_pol: &CborValue, c_pol: &CborValue) -> bool {
    let (Ok(b), Ok(c)) = (b_pol.as_array(), c_pol.as_array()) else {
        return false;
    };
    if b.len() != 11 || c.len() != 11 {
        return false;
    }
    for idx in [0, 1, 2, 3, 4, 6, 8, 9, 10] {
        if b[idx] != c[idx] {
            return false;
        }
    }
    let (Ok(b_chks), Ok(c_chks), Ok(b_brs), Ok(c_brs)) = (
        cbor_text_map(&b[5]),
        cbor_text_map(&c[5]),
        cbor_text_map(&b[7]),
        cbor_text_map(&c[7]),
    ) else {
        return false;
    };
    if b_brs.len() != c_brs.len() || !b_brs.keys().all(|k| c_brs.contains_key(k)) {
        return false;
    }
    if !b_chks.keys().all(|k| c_chks.contains_key(k)) {
        return false;
    }
    let added_chk_defs: BTreeSet<&String> =
        c_chks.keys().filter(|k| !b_chks.contains_key(*k)).collect();
    if added_chk_defs.len() > 1 {
        return false;
    }

    // Case (ii): branches identical, zero added check defs, one check tightened max_age_ms.
    if b_brs == c_brs && added_chk_defs.is_empty() {
        let changed: Vec<&String> = b_chks.keys().filter(|k| b_chks[*k] != c_chks[*k]).collect();
        if changed.len() != 1 {
            return false;
        }
        let k = changed[0];
        let (Ok(bo), Ok(co)) = (b_chks[k].as_array(), c_chks[k].as_array()) else {
            return false;
        };
        if bo.len() != 7 || co.len() != 7 {
            return false;
        }
        if bo[..5] != co[..5] || bo[6] != co[6] || co[5].is_null() {
            return false;
        }
        let Ok(c_age) = co[5].as_u64() else {
            return false;
        };
        if bo[5].is_null() {
            return true;
        }
        return bo[5].as_u64().is_ok_and(|b_age| c_age < b_age);
    }

    // Case (i): all existing checks unchanged, one branch adds 1 new check_id to ready/landing.
    if b_chks.keys().any(|k| b_chks[k] != c_chks[k]) {
        return false;
    }
    let changed_brs: Vec<&String> = b_brs.keys().filter(|k| b_brs[*k] != c_brs[*k]).collect();
    if changed_brs.len() != 1 {
        return false;
    }
    let (Ok(bb), Ok(cb)) = (
        b_brs[changed_brs[0]].as_array(),
        c_brs[changed_brs[0]].as_array(),
    ) else {
        return false;
    };
    if bb.len() != 11 || cb.len() != 11 || bb[..8] != cb[..8] || bb[10] != cb[10] {
        return false;
    }
    let (Ok(br), Ok(cr), Ok(bl), Ok(cl)) = (
        cbor_str_list(&bb[8]),
        cbor_str_list(&cb[8]),
        cbor_str_list(&bb[9]),
        cbor_str_list(&cb[9]),
    ) else {
        return false;
    };
    let br_s: BTreeSet<&String> = br.iter().collect();
    let cr_s: BTreeSet<&String> = cr.iter().collect();
    let bl_s: BTreeSet<&String> = bl.iter().collect();
    let cl_s: BTreeSet<&String> = cl.iter().collect();
    if !br_s.is_subset(&cr_s)
        || !bl_s.is_subset(&cl_s)
        || cr.len() < br.len()
        || cl.len() < bl.len()
        || cr.len() - br.len() > 1
        || cl.len() - bl.len() > 1
    {
        return false;
    }
    let mut added_ids: BTreeSet<&String> = cr_s.difference(&br_s).copied().collect();
    added_ids.extend(cl_s.difference(&bl_s).copied());
    if added_ids.len() != 1 {
        return false;
    }
    let new_cid = *added_ids.iter().next().expect("len == 1");
    if !c_chks.contains_key(new_cid) {
        return false;
    }
    if !added_chk_defs.is_empty() && added_chk_defs.iter().next().copied() != Some(new_cid) {
        return false;
    }
    true
}
