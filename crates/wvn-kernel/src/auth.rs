//! Ring 0 identity state, `SignedRootOperatorCommand`, `SignedTokenChain` (`1..=9` links with
//! keyed-PRF `TokRepoGrantCommit` and path/verb attenuation), `LoggedRequestPreimage`, and
//! `CallerAuth` verification (`PS-WIRE-TOK-01`, `PS-MUT-00`).

use std::collections::{BTreeMap, BTreeSet};

use wvn_core::bounds::{BoundedSqlInt, PositiveSqlInt};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::{
    Digest, HashAlg, PqcVerifier, Signature, VerifyingKey, domain_digest, domain_digest_parts,
    domains,
};
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{CapabilityVerb, RoleId, validate_segment_id};
use wvn_core::unicode17::validate_repo_path;

/// Maximum `RootOperatorCommand` CBOR byte length (`256 KiB`, `PS-WIRE-TOK-02`).
pub const MAX_CMD_CBOR_BYTES: usize = 262_144;

/// Maximum `TokenClaims` CBOR byte length (`16 KiB`, `PS-WIRE-TOK-01`).
pub const MAX_TOKEN_CLAIMS_CBOR_BYTES: usize = 16_384;

/// Maximum links in a `SignedTokenChain`, root `T_0` to leaf `T_8` (`PS-WIRE-TOK-01`).
pub const MAX_TOKEN_CHAIN_LINKS: usize = 9;

/// Maximum entries in one `PathRuleSet` (`allow_write_paths` or `deny_write_paths`).
pub const MAX_PATH_RULE_SET_LEN: usize = 256;

/// Maximum `repo_grant_commitments` digests carried by one `TokenClaims`.
pub const MAX_TOKEN_REPO_COMMITS: usize = 64;

/// Normative `RoleId` sets authorizing each Ring 0 repository action (`PS-CORE-04`).
pub const ROLE_PERMS_SUBMIT: &[RoleId] = &[RoleId::GlobalAdmin, RoleId::RepoAdmin, RoleId::Lead];
pub const ROLE_PERMS_APPROVE_LOG: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::HumanReviewer,
    RoleId::PolicyOwner,
];
pub const ROLE_PERMS_QUALIFY: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::PolicyOwner,
];
pub const ROLE_PERMS_QUEUE: &[RoleId] = &[RoleId::GlobalAdmin, RoleId::RepoAdmin, RoleId::Lead];
pub const ROLE_PERMS_LAND: &[RoleId] = &[RoleId::GlobalAdmin, RoleId::RepoAdmin, RoleId::Lead];
pub const ROLE_PERMS_RELEASE_AND_SEQ: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::ReleaseOwner,
];
pub const ROLE_PERMS_MODULE: &[RoleId] = &[
    RoleId::GlobalAdmin,
    RoleId::RepoAdmin,
    RoleId::Lead,
    RoleId::ReleaseOwner,
];

/// Every Ring 0 repository-scoped caller operation (`PS-CORE-04`, `PS-WIRE-TOK-01`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OperationKind {
    Read,
    PublishRevision { is_reconcile: bool },
    CreateWip,
    AbandonChange,
    WithdrawApprovals { delegated_has_approve_verb: bool },
    ApproveRevision,
    QualifyScope,
    QueueTransition,
    CommitLanding { is_revert: bool },
    PublishRelease,
    IssueSequence,
    RecordIrreversibleEffect,
    ModuleEvent,
}

/// Single authoritative operation-to-(verb, role-set) matrix (`PS-CORE-04`).
#[must_use]
pub const fn operation_permission(op: OperationKind) -> (CapabilityVerb, &'static [RoleId]) {
    match op {
        OperationKind::Read => (
            CapabilityVerb::Read,
            &[
                RoleId::GlobalAdmin,
                RoleId::RepoAdmin,
                RoleId::Lead,
                RoleId::HumanReviewer,
                RoleId::PolicyOwner,
                RoleId::ReleaseOwner,
            ],
        ),
        OperationKind::PublishRevision {
            is_reconcile: false,
        } => (CapabilityVerb::Submit, ROLE_PERMS_SUBMIT),
        OperationKind::PublishRevision { is_reconcile: true } => {
            (CapabilityVerb::Reconcile, ROLE_PERMS_SUBMIT)
        }
        OperationKind::CreateWip | OperationKind::AbandonChange => {
            (CapabilityVerb::Submit, ROLE_PERMS_SUBMIT)
        }
        OperationKind::WithdrawApprovals {
            delegated_has_approve_verb,
        } => (
            if delegated_has_approve_verb {
                CapabilityVerb::Approve
            } else {
                CapabilityVerb::Submit
            },
            ROLE_PERMS_APPROVE_LOG,
        ),
        OperationKind::ApproveRevision => (CapabilityVerb::Approve, ROLE_PERMS_APPROVE_LOG),
        OperationKind::QualifyScope => (CapabilityVerb::Land, ROLE_PERMS_QUALIFY),
        OperationKind::QueueTransition => (CapabilityVerb::QueueManage, ROLE_PERMS_QUEUE),
        OperationKind::CommitLanding { is_revert: false } => {
            (CapabilityVerb::Land, ROLE_PERMS_LAND)
        }
        OperationKind::CommitLanding { is_revert: true } => {
            (CapabilityVerb::Revert, ROLE_PERMS_LAND)
        }
        OperationKind::PublishRelease => (CapabilityVerb::ReleaseBuild, ROLE_PERMS_RELEASE_AND_SEQ),
        OperationKind::IssueSequence => (CapabilityVerb::SeqIssue, ROLE_PERMS_RELEASE_AND_SEQ),
        OperationKind::RecordIrreversibleEffect => {
            (CapabilityVerb::ReleaseBuild, ROLE_PERMS_RELEASE_AND_SEQ)
        }
        OperationKind::ModuleEvent => (CapabilityVerb::ModuleMutate, ROLE_PERMS_MODULE),
    }
}

/// Inspect whether a `CallerAuth::DelegatedToken`'s leaf token carries `verb`.
/// Returns `Ok(false)` for non-delegated `CallerAuth` variants.
pub fn leaf_token_has_verb(cauth: &CborValue, verb: CapabilityVerb) -> Result<bool> {
    let arr = cauth.as_array()?;
    if arr.len() != 2 || arr[0].as_u64()? != 1 {
        return Ok(false);
    }
    let triple = arr[1].as_array()?;
    if triple.len() != 3 {
        return Err(CoreError::InvalidSignature(
            "CallerAuth::DelegatedToken must be [token_chain, opened_rules, sig]".into(),
        ));
    }
    let chain = triple[0].as_array()?;
    let leaf = chain
        .last()
        .ok_or_else(|| CoreError::InvalidSignature("empty SignedTokenChain".into()))?
        .as_array()?;
    if leaf.len() != 2 {
        return Err(CoreError::InvalidSignature(
            "SignedCapabilityToken must have 2 fields".into(),
        ));
    }
    let claims = cbor_decode(leaf[0].as_bytes()?)?;
    let claims_arr = claims.as_array()?;
    if claims_arr.len() != 14 {
        return Err(CoreError::InvalidSignature(
            "TokenClaims must have 14 fields".into(),
        ));
    }
    Ok(verb.is_present_in(claims_arr[11].as_u64()?))
}

/// Complete Ring 0 identity, key, runner, writer-node, role, and revocation state (`A01`, `A02`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct IdentityState {
    pub keys: BTreeMap<Digest, VerifyingKey>,
    pub principal_keys: BTreeMap<String, BTreeSet<Digest>>,
    /// `0 = Human`, `1 = Fleet`, `2 = AgentActor`.
    pub principal_kind: BTreeMap<String, u8>,
    pub principal_sponsor: BTreeMap<String, String>,
    pub issuer_keys: BTreeMap<String, BTreeSet<Digest>>,
    pub runner_keys: BTreeMap<String, BTreeSet<Digest>>,
    /// `runner_id -> (platform, assurance_tier)`.
    pub runner_info: BTreeMap<String, (String, u8)>,
    pub runner_repos: BTreeMap<String, BTreeSet<String>>,
    pub node_keys: BTreeMap<String, BTreeSet<Digest>>,
    /// `(scope_repo_id, principal_id) -> set of RoleId u8 discriminants`.
    pub roles: BTreeMap<(Option<String>, String), BTreeSet<u8>>,
    pub revoked_keys: BTreeSet<Digest>,
    pub revoked_principals: BTreeSet<String>,
    pub revoked_runners: BTreeSet<String>,
    pub revoked_tokens: BTreeSet<[u8; 16]>,
    pub revoked_issuers: BTreeSet<String>,
    pub revoked_nodes: BTreeSet<String>,
    pub seen_global_ids: BTreeSet<String>,
    /// Anti-equivocation map `token_id -> canonical claims_cbor`.
    pub seen_presented_tokens: BTreeMap<[u8; 16], Vec<u8>>,
}

impl IdentityState {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a new `(KeyId, VerifyingKey)` pair after verifying `"wvn-pubkey-v1\0"` binding and uniqueness.
    pub fn register_key(&mut self, kid: &Digest, vk: VerifyingKey) -> Result<()> {
        let computed = vk.key_id(kid.alg())?;
        if &computed != kid {
            return Err(CoreError::InvalidSignature(
                "KeyId does not match VerifyingKey digest".into(),
            ));
        }
        if self.keys.contains_key(kid) {
            return Err(CoreError::InvalidSignature(
                "duplicate KeyId incarnation".into(),
            ));
        }
        self.keys.insert(kid.clone(), vk);
        Ok(())
    }

    /// Effective `RoleId` set for `principal_id` on `repo_id` (always inheriting global `GlobalAdmin`).
    #[must_use]
    pub fn effective_roles(&self, repo_id: Option<&str>, principal_id: &str) -> BTreeSet<u8> {
        let mut out = BTreeSet::new();
        if self
            .roles
            .get(&(None, principal_id.to_owned()))
            .is_some_and(|r| r.contains(&(RoleId::GlobalAdmin as u8)))
        {
            out.insert(RoleId::GlobalAdmin as u8);
        }
        if let Some(r) = repo_id {
            if let Some(rset) = self
                .roles
                .get(&(Some(r.to_owned()), principal_id.to_owned()))
            {
                out.extend(rset.iter().copied());
            }
        }
        out
    }

    #[must_use]
    pub fn has_any_role(&self, repo_id: Option<&str>, principal_id: &str, req: &[RoleId]) -> bool {
        let eff = self.effective_roles(repo_id, principal_id);
        req.iter().any(|&r| eff.contains(&(r as u8)))
    }

    /// Live `GlobalAdmin` principals (not revoked, holding `>= 1` non-revoked key).
    #[must_use]
    pub fn live_global_admins(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for ((scope, pid), rset) in &self.roles {
            if scope.is_none()
                && rset.contains(&(RoleId::GlobalAdmin as u8))
                && !self.revoked_principals.contains(pid)
                && self
                    .principal_keys
                    .get(pid)
                    .is_some_and(|ks| ks.iter().any(|k| !self.revoked_keys.contains(k)))
            {
                out.insert(pid.clone());
            }
        }
        out
    }

    /// Reserved non-`AgentActor` entity IDs that delegated tokens may not impersonate.
    #[must_use]
    pub fn reserved_entity_ids(&self) -> BTreeSet<String> {
        self.seen_global_ids
            .iter()
            .filter(|eid| self.principal_kind.get(*eid).copied() != Some(2))
            .cloned()
            .collect()
    }

    /// Look up the enrolled `TokenIssuer` ID owning `kid`, if any.
    #[must_use]
    pub fn issuer_owner_of_key(&self, kid: &Digest) -> Option<&str> {
        self.issuer_keys
            .iter()
            .find_map(|(iid, ks)| ks.contains(kid).then_some(iid.as_str()))
    }

    /// Look up the enrolled `Principal` ID owning `kid`, if any.
    #[must_use]
    pub fn principal_owner_of_key(&self, kid: &Digest) -> Option<&str> {
        self.principal_keys
            .iter()
            .find_map(|(pid, ks)| ks.contains(kid).then_some(pid.as_str()))
    }

    /// Active (non-revoked) verifying keys currently held by `writer_node_id`.
    #[must_use]
    pub fn active_node_keys(&self, writer_node_id: &str) -> BTreeMap<Digest, VerifyingKey> {
        let mut out = BTreeMap::new();
        if self.revoked_nodes.contains(writer_node_id) {
            return out;
        }
        if let Some(ks) = self.node_keys.get(writer_node_id) {
            for kid in ks {
                if !self.revoked_keys.contains(kid) {
                    if let Some(vk) = self.keys.get(kid) {
                        out.insert(kid.clone(), vk.clone());
                    }
                }
            }
        }
        out
    }

    /// Verify a `SignedPortableBundleManifest` signature under `"wvn-bundle-v1\0"` and enforce
    /// `GlobalAdmin` (or `RepoAdmin(r)` when `filter_repo == Some(r)`) authorization (`PS-MUT-REL-01`).
    pub fn verify_bundle_manifest_signer(
        &self,
        filter_repo: Option<&str>,
        manifest_cbor: &[u8],
        signer_key_id: &Digest,
        sig: &Signature,
        verifier: &dyn PqcVerifier,
    ) -> Result<String> {
        if self.revoked_keys.contains(signer_key_id) {
            return Err(CoreError::InvalidSignature(
                "bundle manifest signer key is revoked".into(),
            ));
        }
        let vk = self.keys.get(signer_key_id).ok_or_else(|| {
            CoreError::InvalidSignature("bundle manifest signer key is unknown".into())
        })?;
        let owner = self
            .principal_owner_of_key(signer_key_id)
            .ok_or_else(|| {
                CoreError::InvalidSignature(
                    "bundle manifest signer key does not belong to an enrolled Principal".into(),
                )
            })?
            .to_owned();
        if self.revoked_principals.contains(&owner) {
            return Err(CoreError::InvalidSignature(
                "bundle manifest signer principal is revoked".into(),
            ));
        }
        let is_ga = self
            .roles
            .get(&(None, owner.clone()))
            .is_some_and(|r| r.contains(&(RoleId::GlobalAdmin as u8)));
        let is_ra = filter_repo.is_some_and(|r| {
            self.roles
                .get(&(Some(r.to_owned()), owner.clone()))
                .is_some_and(|rs| rs.contains(&(RoleId::RepoAdmin as u8)))
        });
        if !(is_ga || is_ra) {
            return Err(CoreError::InvalidSignature(
                "bundle manifest signer lacks GlobalAdmin or RepoAdmin(filter_repo) role".into(),
            ));
        }
        verifier.verify(vk, domains::BUNDLE, manifest_cbor, sig)?;
        Ok(owner)
    }
}

/// Self-rotation authorization subject `(owner_kind: 0..=3, owner_id)` for `RotateKey` (`tag = 4`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelfRotationSubject<'a> {
    pub owner_kind: u8,
    pub owner_id: &'a str,
}

/// Verified `SignedRootOperatorCommand` decoded payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedAdminCommand {
    pub sponsor_id: String,
    pub idem_key: String,
    pub cmd_cbor: Vec<u8>,
    pub cmd_tag: u8,
    pub cmd_body: CborValue,
    pub signer_key_id: Digest,
}

/// Verify a `SignedRootOperatorCommand = [cmd_cbor, signer_key_id, sig]` against `IdentityState`
/// (`PS-WIRE-LOG-01`).
#[allow(clippy::too_many_arguments)]
pub fn verify_signed_admin_cmd(
    id_state: &IdentityState,
    signed_cmd: &CborValue,
    expected_tag: u8,
    frame_epoch: u64,
    frame_clock_ms: u64,
    allow_repo_admin: Option<&str>,
    self_owner: Option<SelfRotationSubject<'_>>,
    verifier: &dyn PqcVerifier,
) -> Result<VerifiedAdminCommand> {
    let arr = signed_cmd.as_array()?;
    if arr.len() != 3 {
        return Err(CoreError::InvalidSignature(
            "SignedRootOperatorCommand must have 3 fields".into(),
        ));
    }
    let cmd_cbor = arr[0].as_bytes()?;
    if cmd_cbor.len() > MAX_CMD_CBOR_BYTES {
        return Err(CoreError::protocol(
            "ERR_CMD_ENVELOPE_TOO_LARGE",
            "RootOperatorCommand exceeds 256 KiB",
        ));
    }
    let signer_key_id = Digest::from_cbor(&arr[1])?;
    let sig = Signature::from_cbor(&arr[2])?;
    if id_state.revoked_keys.contains(&signer_key_id) {
        return Err(CoreError::InvalidSignature(
            "SignedRootOperatorCommand signed by revoked key".into(),
        ));
    }
    let vk = id_state.keys.get(&signer_key_id).ok_or_else(|| {
        CoreError::InvalidSignature("SignedRootOperatorCommand signed by unknown key".into())
    })?;
    verifier.verify(vk, domains::OP_SIGN, cmd_cbor, &sig)?;

    let cmd_val = cbor_decode(cmd_cbor)?;
    let cmd = cmd_val.as_array()?;
    if cmd.len() != 7 {
        return Err(CoreError::InvalidFrame(
            "RootOperatorCommand must have 7 fields".into(),
        ));
    }
    if cmd[0].as_u64()? != 1 {
        return Err(CoreError::InvalidFrame(
            "unsupported RootOperatorCommand version".into(),
        ));
    }
    let wep = PositiveSqlInt::new(cmd[1].as_u64()?)?.get();
    let sponsor_id = cmd[2].as_text()?;
    validate_segment_id(sponsor_id)?;
    let idem_key = cmd[3].as_text()?;
    if !(1..=256).contains(&idem_key.len()) {
        return Err(CoreError::InvalidFrame(
            "RootOperatorCommand.idem_key must be 1..=256 UTF-8 bytes".into(),
        ));
    }
    let iat = BoundedSqlInt::new(cmd[4].as_u64()?)?.get();
    let exp = BoundedSqlInt::new(cmd[5].as_u64()?)?.get();
    let inner = cmd[6].as_array()?;
    if inner.len() != 2 {
        return Err(CoreError::InvalidFrame(
            "RootOperatorCommand inner payload must be [cmd_tag, cmd_body]".into(),
        ));
    }
    let ctag = u8::try_from(inner[0].as_u64()?)
        .map_err(|_| CoreError::InvalidFrame("RootOperatorCommand cmd_tag overflows u8".into()))?;
    if !(2..=20).contains(&ctag) || ctag != expected_tag {
        return Err(CoreError::InvalidFrame(format!(
            "RootOperatorCommand cmd_tag {ctag} != expected {expected_tag}"
        )));
    }
    if wep != frame_epoch {
        return Err(CoreError::InvalidFrame(format!(
            "RootOperatorCommand writer_epoch {wep} != frame epoch {frame_epoch}"
        )));
    }
    if !(iat <= frame_clock_ms && frame_clock_ms < exp) {
        return Err(CoreError::InvalidFrame(format!(
            "RootOperatorCommand validity window [{iat}, {exp}) excludes frame clock {frame_clock_ms}"
        )));
    }

    let mut authorized = false;
    if let Some(sub) = self_owner {
        authorized = match sub.owner_kind {
            0 => {
                sub.owner_id == sponsor_id
                    && !id_state.revoked_principals.contains(sub.owner_id)
                    && id_state
                        .principal_keys
                        .get(sub.owner_id)
                        .is_some_and(|ks| ks.contains(&signer_key_id))
            }
            2 => {
                !id_state.revoked_runners.contains(sub.owner_id)
                    && id_state
                        .runner_keys
                        .get(sub.owner_id)
                        .is_some_and(|ks| ks.contains(&signer_key_id))
            }
            3 => {
                !id_state.revoked_nodes.contains(sub.owner_id)
                    && id_state
                        .node_keys
                        .get(sub.owner_id)
                        .is_some_and(|ks| ks.contains(&signer_key_id))
            }
            _ => false,
        };
    }

    if !authorized {
        if id_state.revoked_principals.contains(sponsor_id)
            || !id_state
                .principal_keys
                .get(sponsor_id)
                .is_some_and(|ks| ks.contains(&signer_key_id))
        {
            return Err(CoreError::InvalidSignature(
                "RootOperatorCommand signer key does not belong to live admin_sponsor_id".into(),
            ));
        }
        let is_ga = id_state
            .roles
            .get(&(None, sponsor_id.to_owned()))
            .is_some_and(|r| r.contains(&(RoleId::GlobalAdmin as u8)));
        let is_ra = allow_repo_admin.is_some_and(|r| {
            id_state
                .roles
                .get(&(Some(r.to_owned()), sponsor_id.to_owned()))
                .is_some_and(|rs| rs.contains(&(RoleId::RepoAdmin as u8)))
        });
        if !(is_ga || is_ra) {
            return Err(CoreError::InvalidSignature(
                "RootOperatorCommand signer lacks GlobalAdmin/RepoAdmin role".into(),
            ));
        }
    }

    Ok(VerifiedAdminCommand {
        sponsor_id: sponsor_id.to_owned(),
        idem_key: idem_key.to_owned(),
        cmd_cbor: cmd_cbor.to_vec(),
        cmd_tag: ctag,
        cmd_body: inner[1].clone(),
        signer_key_id,
    })
}

/// Parse and validate one `PathRuleSet` (`[?RepoPath; 0..=256]`, `null` only as singleton `[null]`).
pub fn parse_path_rule_set(v: &CborValue) -> Result<Vec<Option<String>>> {
    let arr = v.as_array()?;
    if arr.len() > MAX_PATH_RULE_SET_LEN {
        return Err(CoreError::InvalidSignature(
            "PathRuleSet exceeds 256 rules".into(),
        ));
    }
    let mut out = Vec::with_capacity(arr.len());
    let mut has_root = false;
    for item in arr {
        if item.is_null() {
            has_root = true;
            out.push(None);
        } else {
            let p = item.as_text()?;
            validate_repo_path(p)?;
            out.push(Some(p.to_owned()));
        }
    }
    if has_root && out.len() != 1 {
        return Err(CoreError::InvalidSignature(
            "PathRuleSet root null must be singleton [null]".into(),
        ));
    }
    Ok(out)
}

/// Segment-boundary path prefix predicate (`None` matches every path).
#[must_use]
pub fn path_rule_prefix(anc: Option<&str>, desc: Option<&str>) -> bool {
    let Some(a) = anc else {
        return true;
    };
    let Some(d) = desc else {
        return false;
    };
    let a_segs: Vec<&str> = a.split('/').collect();
    let d_segs: Vec<&str> = d.split('/').collect();
    a_segs.len() <= d_segs.len() && d_segs[..a_segs.len()] == a_segs[..]
}

/// True iff `child_allow` is a subset of `parent_allow` (`DelegationCut.rightsSubset`).
#[must_use]
pub fn allow_paths_attenuate(
    parent_allow: &[Option<String>],
    child_allow: &[Option<String>],
) -> bool {
    if parent_allow.is_empty() {
        return child_allow.is_empty();
    }
    child_allow.iter().all(|ca| {
        parent_allow
            .iter()
            .any(|pa| path_rule_prefix(pa.as_deref(), ca.as_deref()))
    })
}

/// True iff `child_deny` is a superset of `parent_deny` (`DelegationCut.rightsSubset`).
#[must_use]
pub fn deny_paths_attenuate(parent_deny: &[Option<String>], child_deny: &[Option<String>]) -> bool {
    parent_deny.iter().all(|pd| {
        child_deny
            .iter()
            .any(|cd| path_rule_prefix(cd.as_deref(), pd.as_deref()))
    })
}

/// Compute keyed-PRF `TokRepoGrantCommit` (`"wvn-tok-repo-v1\0"`, `PS-WIRE-TOK-01`).
pub fn compute_tok_repo_grant_commit(
    alg: HashAlg,
    repo_seed: &[u8; 32],
    root_token_id: &[u8; 16],
    repo_id: &str,
    allow_paths: &[Option<String>],
    deny_paths: &[Option<String>],
) -> Result<Digest> {
    validate_segment_id(repo_id)?;
    let enc_rules = |rs: &[Option<String>]| -> CborValue {
        CborValue::Array(
            rs.iter()
                .map(|r| {
                    r.as_ref()
                        .map_or(CborValue::Null, |p| CborValue::Text(p.clone()))
                })
                .collect(),
        )
    };
    let triple = cbor_encode(&CborValue::Array(vec![
        CborValue::Text(repo_id.to_owned()),
        enc_rules(allow_paths),
        enc_rules(deny_paths),
    ]))?;
    Ok(domain_digest_parts(
        alg,
        domains::TOK_REPO,
        &[repo_seed, root_token_id, &triple],
    ))
}

/// Verified `SignedTokenChain` summary returned by [`verify_token_chain`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedTokenChain {
    pub root_token_id: [u8; 16],
    pub leaf_token_id: [u8; 16],
    pub chain_token_ids: Vec<[u8; 16]>,
    pub chain_actors: Vec<String>,
    pub chain_holder_keys: Vec<Digest>,
    pub root_issuer_key_id: Digest,
    pub root_issuer_id: String,
    pub actor_id: String,
    pub sponsor_id: String,
    pub sponsor_kind: u8,
    pub thread_id: String,
    pub verbs_mask: u64,
    pub allow_paths: Vec<Option<String>>,
    pub deny_paths: Vec<Option<String>>,
    pub leaf_holder: Option<(Digest, VerifyingKey)>,
    /// `(token_id, canonical claims_cbor)` pairs newly observed for anti-equivocation recording.
    pub presented_tokens: Vec<([u8; 16], Vec<u8>)>,
}

/// Verify a `SignedTokenChain` (`1..=9` links) and aligned `opened_path_rules` against
/// `IdentityState`, `repo_seed`, and `now_ms` (`PS-WIRE-TOK-01`).
#[allow(clippy::too_many_arguments)]
pub fn verify_token_chain(
    id_state: &IdentityState,
    chain: &[CborValue],
    opened_path_rules: &[CborValue],
    scope_repo: &str,
    repo_seed: &[u8; 32],
    repo_alg: HashAlg,
    now_ms: u64,
    required_verb: Option<CapabilityVerb>,
    verifier: &dyn PqcVerifier,
) -> Result<VerifiedTokenChain> {
    if !(1..=MAX_TOKEN_CHAIN_LINKS).contains(&chain.len()) {
        return Err(CoreError::InvalidSignature(
            "SignedTokenChain must have 1..=9 tokens".into(),
        ));
    }
    if opened_path_rules.len() != chain.len() {
        return Err(CoreError::InvalidSignature(
            "opened_path_rules must align 1-to-1 with SignedTokenChain".into(),
        ));
    }

    let reserved_ids = id_state.reserved_entity_ids();
    let mut seen_ids: Vec<[u8; 16]> = Vec::with_capacity(chain.len());
    let mut chain_actors: Vec<String> = Vec::with_capacity(chain.len());
    let mut chain_holder_keys: Vec<Digest> = Vec::new();
    let mut presented_tokens: Vec<([u8; 16], Vec<u8>)> = Vec::with_capacity(chain.len());
    let mut local_presented: BTreeMap<[u8; 16], &[u8]> = BTreeMap::new();

    let mut root_issuer_key_id: Option<Digest> = None;
    let mut root_issuer_id: Option<String> = None;
    let mut prev_actor: Option<String> = None;
    let mut prev_sponsor: Option<(String, u8)> = None;
    let mut prev_verbs: Option<u64> = None;
    let mut prev_window: Option<(u64, u64)> = None;
    let mut prev_allow: Option<Vec<Option<String>>> = None;
    let mut prev_deny: Option<Vec<Option<String>>> = None;
    let mut prev_holder: Option<(Digest, VerifyingKey)> = None;
    let mut last_thread_id = String::new();

    for (idx, (signed_tok, rule_pair)) in chain.iter().zip(opened_path_rules.iter()).enumerate() {
        let rp_arr = rule_pair.as_array()?;
        if rp_arr.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "opened_path_rules item must be [allow_write_paths, deny_write_paths]".into(),
            ));
        }
        let allow_p = parse_path_rule_set(&rp_arr[0])?;
        let deny_p = parse_path_rule_set(&rp_arr[1])?;

        let st_arr = signed_tok.as_array()?;
        if st_arr.len() != 2 {
            return Err(CoreError::InvalidSignature(
                "SignedCapabilityToken must have 2 fields".into(),
            ));
        }
        let claims_cbor = st_arr[0].as_bytes()?;
        if claims_cbor.is_empty() || claims_cbor.len() > MAX_TOKEN_CLAIMS_CBOR_BYTES {
            return Err(CoreError::InvalidSignature(
                "TokenClaims CBOR length outside 1..=16384".into(),
            ));
        }
        let sig = Signature::from_cbor(&st_arr[1])?;
        let claims_val = cbor_decode(claims_cbor)?;
        let claims = claims_val.as_array()?;
        if claims.len() != 14 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims must have 14 fields".into(),
            ));
        }
        if claims[0].as_u64()? != 1 {
            return Err(CoreError::InvalidSignature(
                "unsupported TokenClaims version".into(),
            ));
        }
        let tid: [u8; 16] = claims[1].as_bytes()?.try_into().map_err(|_| {
            CoreError::InvalidSignature("TokenClaims.token_id must be 16 bytes".into())
        })?;
        let raw_anc = claims[2].as_array()?;
        if raw_anc.len() > MAX_TOKEN_CHAIN_LINKS - 1 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims.ancestor_token_ids exceeds 8 links".into(),
            ));
        }
        let mut ancestors = Vec::with_capacity(raw_anc.len());
        for a in raw_anc {
            let aid: [u8; 16] = a.as_bytes()?.try_into().map_err(|_| {
                CoreError::InvalidSignature("ancestor token_id must be 16 bytes".into())
            })?;
            ancestors.push(aid);
        }
        let iss_kid = Digest::from_cbor(&claims[3])?;
        let holder_pair = if claims[4].is_null() {
            None
        } else {
            let hk_arr = claims[4].as_array()?;
            if hk_arr.len() != 2 {
                return Err(CoreError::InvalidSignature(
                    "TokenClaims.holder_key must be [KeyId, VerifyingKey]".into(),
                ));
            }
            let hk_id = Digest::from_cbor(&hk_arr[0])?;
            let hk_vk = VerifyingKey::from_cbor(&hk_arr[1])?;
            if hk_vk.key_id(hk_id.alg())? != hk_id {
                return Err(CoreError::InvalidSignature(
                    "TokenClaims.holder_key KeyId mismatch".into(),
                ));
            }
            if id_state.revoked_keys.contains(&hk_id) {
                return Err(CoreError::InvalidSignature(
                    "TokenClaims.holder_key is revoked".into(),
                ));
            }
            chain_holder_keys.push(hk_id.clone());
            Some((hk_id, hk_vk))
        };

        let actor_id = claims[5].as_text()?;
        validate_segment_id(actor_id)?;
        let sp_kind = u8::try_from(claims[6].as_u64()?)
            .map_err(|_| CoreError::InvalidSignature("sponsor_kind out of range".into()))?;
        if sp_kind > 1 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims.sponsor_kind must be 0 (Human) or 1 (Fleet)".into(),
            ));
        }
        let sponsor_id = claims[7].as_text()?;
        validate_segment_id(sponsor_id)?;
        if !claims[8].is_null() {
            validate_segment_id(claims[8].as_text()?)?;
        }
        let thread_id = claims[9].as_text()?;
        validate_segment_id(thread_id)?;

        // Anti-impersonation (`DelegationCut.noImpersonation`).
        if actor_id != sponsor_id {
            if let Some(&pk) = id_state.principal_kind.get(actor_id) {
                if pk <= 1
                    || id_state.principal_sponsor.get(actor_id).map(String::as_str)
                        != Some(sponsor_id)
                {
                    return Err(CoreError::protocol(
                        "ERR_PRINCIPAL_IMPERSONATION",
                        format!("delegated token names enrolled principal {actor_id:?}"),
                    ));
                }
            } else if reserved_ids.contains(actor_id) {
                return Err(CoreError::protocol(
                    "ERR_PRINCIPAL_IMPERSONATION",
                    format!("delegated token names reserved entity ID {actor_id:?}"),
                ));
            }
        }
        if let Some(ref pa) = prev_actor {
            if actor_id == sponsor_id && pa.as_str() != sponsor_id {
                return Err(CoreError::protocol(
                    "ERR_PRINCIPAL_IMPERSONATION",
                    format!("agent child token cannot revert actor_id to sponsor {sponsor_id:?}"),
                ));
            }
        }

        let raw_commits = claims[10].as_array()?;
        if !(1..=MAX_TOKEN_REPO_COMMITS).contains(&raw_commits.len()) {
            return Err(CoreError::InvalidSignature(
                "TokenClaims.repo_grant_commitments count outside 1..=64".into(),
            ));
        }
        let mut rc_set = BTreeSet::new();
        let mut prev_enc: Option<Vec<u8>> = None;
        for rc in raw_commits {
            let d = Digest::from_cbor(rc)?;
            let enc = cbor_encode(rc)?;
            if let Some(ref prev) = prev_enc {
                if enc <= *prev {
                    return Err(CoreError::InvalidSignature(
                        "TokenClaims.repo_grant_commitments not strictly ascending canonical Digests"
                            .into(),
                    ));
                }
            }
            prev_enc = Some(enc);
            rc_set.insert(d);
        }

        let verbs = claims[11].as_u64()?;
        if (verbs >> 11) != 0 {
            return Err(CoreError::InvalidSignature(
                "TokenClaims.verbs_mask has bits above bit 10 set".into(),
            ));
        }
        let iat = BoundedSqlInt::new(claims[12].as_u64()?)?.get();
        let exp = BoundedSqlInt::new(claims[13].as_u64()?)?.get();
        if !(iat <= now_ms && now_ms < exp) {
            return Err(CoreError::InvalidSignature(format!(
                "capability token validity window [{iat}, {exp}) excludes {now_ms}"
            )));
        }

        if id_state.revoked_keys.contains(&iss_kid)
            || id_state.revoked_principals.contains(sponsor_id)
            || id_state.revoked_principals.contains(actor_id)
            || id_state.principal_kind.get(sponsor_id).copied() != Some(sp_kind)
        {
            return Err(CoreError::InvalidSignature(
                "revoked or unenrolled token signer key, sponsor, or actor".into(),
            ));
        }

        // Resolve token verifying key (enrolled TokenIssuer on T_0; enrolled TokenIssuer or parent holder on T_{i>=1}).
        let signer_vk: VerifyingKey = if idx == 0 {
            let iid = id_state.issuer_owner_of_key(&iss_kid).ok_or_else(|| {
                CoreError::InvalidSignature(
                    "root token T_0 must be signed by enrolled TokenIssuer key".into(),
                )
            })?;
            if id_state.revoked_issuers.contains(iid) {
                return Err(CoreError::InvalidSignature("revoked TokenIssuer".into()));
            }
            root_issuer_key_id = Some(iss_kid.clone());
            root_issuer_id = Some(iid.to_owned());
            id_state
                .keys
                .get(&iss_kid)
                .ok_or_else(|| CoreError::InvalidSignature("missing issuer verifying key".into()))?
                .clone()
        } else if let Some(iid) = id_state.issuer_owner_of_key(&iss_kid) {
            if id_state.revoked_issuers.contains(iid) {
                return Err(CoreError::InvalidSignature("revoked TokenIssuer".into()));
            }
            id_state
                .keys
                .get(&iss_kid)
                .ok_or_else(|| CoreError::InvalidSignature("missing issuer verifying key".into()))?
                .clone()
        } else if let Some((ref ph_id, ref ph_vk)) = prev_holder {
            if ph_id == &iss_kid {
                ph_vk.clone()
            } else {
                return Err(CoreError::InvalidSignature(
                    "delegated child token signer neither enrolled TokenIssuer nor parent holder_key"
                        .into(),
                ));
            }
        } else {
            return Err(CoreError::InvalidSignature(
                "delegated child token signer neither enrolled TokenIssuer nor parent holder_key"
                    .into(),
            ));
        };

        // Revocation cascade across token_id and all ancestor_token_ids.
        if id_state.revoked_tokens.contains(&tid)
            || ancestors
                .iter()
                .any(|a| id_state.revoked_tokens.contains(a))
        {
            return Err(CoreError::InvalidSignature(
                "token or ancestor token revoked".into(),
            ));
        }

        verifier.verify(&signer_vk, domains::CAP_TOKEN, claims_cbor, &sig)?;

        // Anti-equivocation check against previously seen TokenClaims for this token_id.
        if let Some(prev_bytes) = id_state.seen_presented_tokens.get(&tid) {
            if prev_bytes.as_slice() != claims_cbor {
                return Err(CoreError::InvalidSignature(
                    "conflicting TokenClaims presented under identical token_id".into(),
                ));
            }
        }
        if let Some(&prev_local) = local_presented.get(&tid) {
            if prev_local != claims_cbor {
                return Err(CoreError::InvalidSignature(
                    "conflicting TokenClaims within chain under identical token_id".into(),
                ));
            }
        }
        local_presented.insert(tid, claims_cbor);
        presented_tokens.push((tid, claims_cbor.to_vec()));

        if ancestors != seen_ids {
            return Err(CoreError::InvalidSignature(
                "SignedTokenChain ancestor_token_ids mismatch".into(),
            ));
        }

        let root_tid = seen_ids.first().copied().unwrap_or(tid);
        let want_commit = compute_tok_repo_grant_commit(
            repo_alg, repo_seed, &root_tid, scope_repo, &allow_p, &deny_p,
        )?;
        if !rc_set.contains(&want_commit) {
            return Err(CoreError::InvalidSignature(
                "token lacks matching keyed-PRF repo_grant_commitment".into(),
            ));
        }

        // Monotonic delegation attenuation from parent to child.
        if idx > 0 {
            let (ps_id, ps_kind) = prev_sponsor.as_ref().expect("idx > 0");
            if sponsor_id != ps_id.as_str() || sp_kind != *ps_kind {
                return Err(CoreError::InvalidSignature(
                    "delegated token changed sponsor".into(),
                ));
            }
            let pv = prev_verbs.expect("idx > 0");
            if (verbs & !pv) != 0 {
                return Err(CoreError::InvalidSignature(
                    "delegated token widened verbs_mask".into(),
                ));
            }
            if !allow_paths_attenuate(prev_allow.as_ref().expect("idx > 0"), &allow_p) {
                return Err(CoreError::InvalidSignature(
                    "delegated token widened allow_write_paths".into(),
                ));
            }
            if !deny_paths_attenuate(prev_deny.as_ref().expect("idx > 0"), &deny_p) {
                return Err(CoreError::InvalidSignature(
                    "delegated token narrowed deny_write_paths".into(),
                ));
            }
            let (p_iat, p_exp) = prev_window.expect("idx > 0");
            if iat < p_iat || exp > p_exp {
                return Err(CoreError::InvalidSignature(
                    "delegated token widened validity window".into(),
                ));
            }
        }

        seen_ids.push(tid);
        chain_actors.push(actor_id.to_owned());
        prev_actor = Some(actor_id.to_owned());
        prev_sponsor = Some((sponsor_id.to_owned(), sp_kind));
        prev_verbs = Some(verbs);
        prev_window = Some((iat, exp));
        prev_allow = Some(allow_p);
        prev_deny = Some(deny_p);
        prev_holder = holder_pair;
        last_thread_id = thread_id.to_owned();
    }

    let final_verbs = prev_verbs.expect("non-empty chain");
    if let Some(verb) = required_verb {
        if !verb.is_present_in(final_verbs) {
            return Err(CoreError::InvalidSignature(format!(
                "token lacks required verb {verb:?} (bit {})",
                verb.bit_index()
            )));
        }
    }

    let (sponsor_id, sponsor_kind) = prev_sponsor.expect("non-empty chain");
    Ok(VerifiedTokenChain {
        root_token_id: seen_ids[0],
        leaf_token_id: *seen_ids.last().expect("non-empty chain"),
        chain_token_ids: seen_ids,
        chain_actors,
        chain_holder_keys,
        root_issuer_key_id: root_issuer_key_id.expect("root link checked"),
        root_issuer_id: root_issuer_id.expect("root link checked"),
        actor_id: prev_actor.expect("non-empty chain"),
        sponsor_id,
        sponsor_kind,
        thread_id: last_thread_id,
        verbs_mask: final_verbs,
        allow_paths: prev_allow.expect("non-empty chain"),
        deny_paths: prev_deny.expect("non-empty chain"),
        leaf_holder: prev_holder,
        presented_tokens,
    })
}

/// Build the cold-recomputable `LoggedRequestPreimage` CBOR tuple (`PS-WIRE-TOK-01`).
pub fn logged_request_preimage(
    scope_repo: Option<&str>,
    tag: u8,
    body: &[CborValue],
) -> Result<CborValue> {
    let sr = scope_repo.map_or(CborValue::Null, |r| CborValue::Text(r.to_owned()));
    let tuple = match tag {
        10 => {
            if body.len() != 13 {
                return Err(CoreError::InvalidFrame(
                    "PublishRevision expects 13 fields".into(),
                ));
            }
            vec![
                CborValue::Uint(1),
                sr,
                body[0].clone(),
                body[1].clone(),
                body[2].clone(),
                body[3].clone(),
                body[4].clone(),
                body[5].clone(),
                body[6].clone(),
                body[10].clone(),
            ]
        }
        11 => {
            if body.len() != 7 {
                return Err(CoreError::InvalidFrame(
                    "ChangeLifecycle expects 7 fields".into(),
                ));
            }
            vec![
                CborValue::Uint(1),
                sr,
                body[0].clone(),
                body[1].clone(),
                body[4].clone(),
            ]
        }
        12 => {
            if body.len() != 3 {
                return Err(CoreError::InvalidFrame(
                    "RecordApproval expects 3 fields".into(),
                ));
            }
            vec![CborValue::Uint(1), sr, body[0].clone(), body[1].clone()]
        }
        15 => {
            if body.len() != 17 {
                return Err(CoreError::InvalidFrame(
                    "QualifyScope expects 17 fields".into(),
                ));
            }
            vec![
                CborValue::Uint(1),
                sr,
                body[0].clone(),
                body[1].clone(),
                body[2].clone(),
                body[3].clone(),
                body[4].clone(),
                body[5].clone(),
                body[6].clone(),
                body[7].clone(),
                body[8].clone(),
                body[9].clone(),
                body[10].clone(),
                body[14].clone(),
            ]
        }
        16 => {
            if body.len() != 6 {
                return Err(CoreError::InvalidFrame(
                    "QueueTransition expects 6 fields".into(),
                ));
            }
            let op = body[0].as_array()?;
            if op.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "QueueOp expects [variant, args]".into(),
                ));
            }
            let req_op = if op[0].as_u64()? == 0 {
                let args = op[1].as_array()?;
                if args.is_empty() {
                    return Err(CoreError::InvalidFrame("Enqueue args empty".into()));
                }
                // Client request omits server-assigned qadm_id (`args[0]`).
                CborValue::Array(vec![
                    CborValue::Uint(0),
                    CborValue::Array(args[1..].to_vec()),
                ])
            } else {
                body[0].clone()
            };
            vec![CborValue::Uint(1), sr, req_op, body[3].clone()]
        }
        17 => {
            if body.len() != 7 {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding expects 7 fields".into(),
                ));
            }
            let win = body[1].as_array()?;
            if win.len() != 12 {
                return Err(CoreError::InvalidFrame(
                    "CommitLanding window expects 12 fields".into(),
                ));
            }
            vec![
                CborValue::Uint(1),
                win[0].clone(),
                body[0].clone(),
                win[1].clone(),
                win[2].clone(),
                win[3].clone(),
                win[4].clone(),
                win[5].clone(),
                win[6].clone(),
                win[7].clone(),
                win[8].clone(),
                win[10].clone(),
                win[11].clone(),
                body[4].clone(),
            ]
        }
        18 => {
            if body.len() != 2 || body[0].as_u64()? != 0 {
                return Err(CoreError::InvalidFrame(
                    "LoggedRequestPreimage on tag 18 applies only to PublishRelease (variant 0)"
                        .into(),
                ));
            }
            let sub = body[1].as_array()?;
            if sub.len() != 7 {
                return Err(CoreError::InvalidFrame(
                    "PublishRelease expects 7 fields".into(),
                ));
            }
            vec![CborValue::Uint(1), sr, sub[0].clone(), sub[4].clone()]
        }
        19 => {
            if body.len() != 2 {
                return Err(CoreError::InvalidFrame(
                    "SequenceEvent expects 2 fields".into(),
                ));
            }
            let sub_tag = body[0].as_u64()?;
            let sub = body[1].as_array()?;
            match sub_tag {
                0 => {
                    if sub.len() != 7 {
                        return Err(CoreError::InvalidFrame(
                            "IssueSequence expects 7 fields".into(),
                        ));
                    }
                    vec![
                        CborValue::Uint(1),
                        sr,
                        CborValue::Uint(0),
                        sub[0].clone(),
                        sub[4].clone(),
                    ]
                }
                1 => {
                    if sub.len() != 9 {
                        return Err(CoreError::InvalidFrame(
                            "RecordIrreversibleEffect expects 9 fields".into(),
                        ));
                    }
                    vec![
                        CborValue::Uint(1),
                        sr,
                        CborValue::Uint(1),
                        sub[0].clone(),
                        sub[1].clone(),
                        sub[2].clone(),
                        sub[3].clone(),
                        sub[6].clone(),
                    ]
                }
                _ => {
                    return Err(CoreError::InvalidFrame(format!(
                        "unknown SequenceEvent sub-tag {sub_tag}"
                    )));
                }
            }
        }
        _ => {
            return Err(CoreError::InvalidFrame(format!(
                "no LoggedRequestPreimage defined for tag {tag}"
            )));
        }
    };
    Ok(CborValue::Array(tuple))
}

/// Compute `Digest(alg, "wvn-req-v1\0" || encode(LoggedRequestPreimage))`.
pub fn compute_logged_request_hash(
    alg: HashAlg,
    scope_repo: Option<&str>,
    tag: u8,
    body: &[CborValue],
) -> Result<Digest> {
    let pre = logged_request_preimage(scope_repo, tag, body)?;
    let bytes = cbor_encode(&pre)?;
    Ok(domain_digest(alg, domains::REQ, &bytes))
}

/// Outcome of verifying a Ring 0 `CallerAuth` envelope (`PS-WIRE-TOK-01`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerifiedCallerAuth {
    DirectPrincipal { signer_key_id: Digest },
    DelegatedToken(Box<VerifiedTokenChain>),
    WriterAutonomous,
}

/// Verify `CallerAuth = [0, [key_id, sig]] | [1, [token_chain, opened_rules, sig]] | [2, []]`
/// over `"wvn-caller-auth-v1\0" || encode([1, scope_repo, tag, actor, sponsor, idem_key, req_hash])`.
#[allow(clippy::too_many_arguments)]
pub fn verify_caller_auth(
    id_state: &IdentityState,
    scope_repo: &str,
    repo_seed: &[u8; 32],
    repo_alg: HashAlg,
    tag: u8,
    actor: &str,
    sponsor: &str,
    idem_key: &str,
    req_hash: &Digest,
    cauth: &CborValue,
    frame_clock_ms: u64,
    req_verb: CapabilityVerb,
    req_roles: &[RoleId],
    allow_writer_auto: bool,
    frame_node_id: &str,
    verifier: &dyn PqcVerifier,
) -> Result<VerifiedCallerAuth> {
    validate_segment_id(scope_repo)?;
    validate_segment_id(actor)?;
    validate_segment_id(sponsor)?;
    if !(1..=256).contains(&idem_key.len()) {
        return Err(CoreError::InvalidFrame(
            "CallerAuth.idem_key must be 1..=256 UTF-8 bytes".into(),
        ));
    }
    let arr = cauth.as_array()?;
    if arr.len() != 2 {
        return Err(CoreError::InvalidSignature(
            "CallerAuth must be [variant, payload]".into(),
        ));
    }
    let preimage = cbor_encode(&CborValue::Array(vec![
        CborValue::Uint(1),
        CborValue::Text(scope_repo.to_owned()),
        CborValue::Uint(u64::from(tag)),
        CborValue::Text(actor.to_owned()),
        CborValue::Text(sponsor.to_owned()),
        CborValue::Text(idem_key.to_owned()),
        req_hash.to_cbor(),
    ]))?;

    match arr[0].as_u64()? {
        0 => {
            let pair = arr[1].as_array()?;
            if pair.len() != 2 {
                return Err(CoreError::InvalidSignature(
                    "CallerAuth::DirectPrincipal must be [key_id, sig]".into(),
                ));
            }
            let kid = Digest::from_cbor(&pair[0])?;
            let sig = Signature::from_cbor(&pair[1])?;
            if actor != sponsor
                || id_state.revoked_principals.contains(sponsor)
                || !matches!(id_state.principal_kind.get(sponsor), Some(0 | 1))
                || id_state.revoked_keys.contains(&kid)
                || !id_state
                    .principal_keys
                    .get(sponsor)
                    .is_some_and(|ks| ks.contains(&kid))
            {
                return Err(CoreError::InvalidSignature(
                    "CallerAuth::DirectPrincipal invalid or revoked principal/key".into(),
                ));
            }
            if !id_state.has_any_role(Some(scope_repo), sponsor, req_roles) {
                return Err(CoreError::InvalidSignature(format!(
                    "CallerAuth::DirectPrincipal {sponsor:?} lacks required role on {scope_repo:?}"
                )));
            }
            let vk = id_state.keys.get(&kid).ok_or_else(|| {
                CoreError::InvalidSignature("missing DirectPrincipal verifying key".into())
            })?;
            verifier.verify(vk, domains::CALLER_AUTH, &preimage, &sig)?;
            Ok(VerifiedCallerAuth::DirectPrincipal { signer_key_id: kid })
        }
        1 => {
            let triple = arr[1].as_array()?;
            if triple.len() != 3 {
                return Err(CoreError::InvalidSignature(
                    "CallerAuth::DelegatedToken must be [token_chain, opened_rules, sig]".into(),
                ));
            }
            if !id_state.has_any_role(Some(scope_repo), sponsor, req_roles) {
                return Err(CoreError::InvalidSignature(format!(
                    "CallerAuth::DelegatedToken sponsor {sponsor:?} lacks required role on {scope_repo:?}"
                )));
            }
            let tchain = triple[0].as_array()?;
            let opened = triple[1].as_array()?;
            let sig = Signature::from_cbor(&triple[2])?;
            let verified = verify_token_chain(
                id_state,
                tchain,
                opened,
                scope_repo,
                repo_seed,
                repo_alg,
                frame_clock_ms,
                Some(req_verb),
                verifier,
            )?;
            let (_, holder_vk) = verified.leaf_holder.as_ref().ok_or_else(|| {
                CoreError::InvalidSignature(
                    "CallerAuth::DelegatedToken leaf token missing holder_key".into(),
                )
            })?;
            if verified.actor_id != actor || verified.sponsor_id != sponsor {
                return Err(CoreError::InvalidSignature(
                    "CallerAuth::DelegatedToken actor/sponsor mismatch".into(),
                ));
            }
            verifier.verify(holder_vk, domains::CALLER_AUTH, &preimage, &sig)?;
            Ok(VerifiedCallerAuth::DelegatedToken(Box::new(verified)))
        }
        2 => {
            let empty = arr[1].as_array()?;
            if !(allow_writer_auto
                && empty.is_empty()
                && actor == frame_node_id
                && sponsor == frame_node_id)
            {
                return Err(CoreError::InvalidSignature(
                    "CallerAuth::WriterAutonomous not permitted for this entry/actor".into(),
                ));
            }
            Ok(VerifiedCallerAuth::WriterAutonomous)
        }
        v => Err(CoreError::InvalidSignature(format!(
            "unknown CallerAuth variant {v}"
        ))),
    }
}
