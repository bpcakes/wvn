//! `PS-MUT-00` single-log co-framing footprint algebra, `CallerGrantReads`, `QueueAdmissionFence`,
//! and global co-landing group consumption exclusion.

use std::collections::BTreeSet;

use wvn_core::crypto::Digest;
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::{FixedUlid, RoleId};

/// Complete typed `FootprintKey` universe (`PS-MUT-00`).
///
/// Wildcard `None` fields on `RepoBranchTip`, `RepoTaint`, `RepoReceipt`, `RepoExternalOp`,
/// and `RepoIrreversible` match every specific key in the same repository.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FootprintKey {
    /// Conflicts with every key (singletons `0, 1, 20`, or `9` with `advance_votes != []`).
    EpochFenceAll,
    GlobalId(String),
    GlobalKey(Digest),
    /// `(key_owner_kind: 0=Principal..3=WriterNode, owner_id)`.
    KeyOwner(u8, String),
    GlobalAdminSet,
    Principal(String),
    TokenChain([u8; 16]),
    /// `(scope_repo_id, principal_id, role_id)`.
    Role(Option<String>, String, u8),
    Runner(String),
    /// `(repo_id, runner_id)`.
    RunnerRepo(String, String),
    /// `(scope_repo_id, actor_or_node, idem_key)`.
    Idem(Option<String>, String, String),
    RepoRoster(String),
    /// `(repo_id, branch_or_wildcard)`. `None` conflicts with all branches in `repo_id`.
    RepoBranchTip(String, Option<String>),
    /// `(repo_id, change_id)`.
    RepoChange(String, String),
    /// `(repo_id, change_id)`.
    RepoApproval(String, String),
    /// `(repo_id, branch)`.
    RepoQueue(String, String),
    /// Repository-wide queue sequencing & local-occupancy fence (`QueueAdmissionFence`).
    RepoQueueSeq(String),
    /// `(repo_id, scope_digest_or_wildcard)`. `None` conflicts with all taint entries in `repo_id`.
    RepoTaint(String, Option<Digest>),
    /// `(repo_id, seq_name)`.
    RepoSeq(String, String),
    /// `(repo_id, job_kind, job_key, attempt_id)`.
    RepoJob(String, u8, String, u64),
    /// `(repo_id, external_op_id_or_wildcard)`. `None` conflicts with all external ops in `repo_id`.
    RepoExternalOp(String, Option<Digest>),
    /// Tier-3 carry-forward wildcard (`WorkAccess.tierReads`): conflicts with every
    /// `RepoExternalOp(repo, _)` and `RepoIrreversible(repo, _)` write in the same repository.
    RepoTier3Wildcard(String),
    /// `(repo_id, settlement_id)`.
    RepoSettlement(String, Digest),
    /// `(repo_id, receipt_id_or_wildcard)`. `None` conflicts with every receipt write in `repo_id`.
    RepoReceipt(String, Option<Digest>),
    /// `(repo_id, check_id, check_spec_digest, platform, assurance)`.
    RepoScopeQual(String, String, Digest, String, u8),
    /// `(repo_id, release_id)`.
    RepoRelease(String, String),
    /// `(repo_id, track)`.
    RepoTrackVerified(String, String),
    /// `(repo_id, optional_encoded_irreversible_key)`. `None` is the Tier-3 carry-forward wildcard.
    RepoIrreversible(String, Option<Vec<u8>>),
    /// `(repo_id, physical_key)`.
    RepoPack(String, String),
    /// `(scope_repo, module_ns, event_key)`.
    RepoModule(Option<String>, String, String),
    /// `covered_log_len`.
    Checkpoint(u64),
}

/// Exact symmetric key conflict predicate (`PS-MUT-00`).
#[must_use]
pub fn keys_conflict(a: &FootprintKey, b: &FootprintKey) -> bool {
    if matches!(a, FootprintKey::EpochFenceAll) || matches!(b, FootprintKey::EpochFenceAll) {
        return true;
    }
    if a == b {
        return true;
    }
    match (a, b) {
        (FootprintKey::RepoBranchTip(ra, ba), FootprintKey::RepoBranchTip(rb, bb)) => {
            ra == rb && (ba.is_none() || bb.is_none() || ba == bb)
        }
        (FootprintKey::RepoTaint(ra, sa), FootprintKey::RepoTaint(rb, sb)) => {
            ra == rb && (sa.is_none() || sb.is_none() || sa == sb)
        }
        (FootprintKey::RepoReceipt(ra, da), FootprintKey::RepoReceipt(rb, db)) => {
            ra == rb && (da.is_none() || db.is_none() || da == db)
        }
        (FootprintKey::RepoExternalOp(ra, oa), FootprintKey::RepoExternalOp(rb, ob)) => {
            ra == rb && (oa.is_none() || ob.is_none() || oa == ob)
        }
        (FootprintKey::RepoIrreversible(ra, ka), FootprintKey::RepoIrreversible(rb, kb)) => {
            ra == rb && (ka.is_none() || kb.is_none() || ka == kb)
        }
        (FootprintKey::RepoTier3Wildcard(ra), FootprintKey::RepoExternalOp(rb, _))
        | (FootprintKey::RepoExternalOp(rb, _), FootprintKey::RepoTier3Wildcard(ra))
        | (FootprintKey::RepoTier3Wildcard(ra), FootprintKey::RepoIrreversible(rb, _))
        | (FootprintKey::RepoIrreversible(rb, _), FootprintKey::RepoTier3Wildcard(ra)) => ra == rb,
        _ => false,
    }
}

/// Per-slot footprint summary used to check pairwise intra-frame non-interference (`PS-MUT-00`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EntryFootprint {
    pub reads: Vec<FootprintKey>,
    pub writes: Vec<FootprintKey>,
    /// Any `CoLandGroupSpec.group_id` newly enqueued by this slot.
    pub enqueued_coland_groups: Vec<FixedUlid>,
    /// Any `CoLandGroupSpec.group_id` consumed by a `CommitLanding` item in this slot (from pre-frame `QueueEntry`).
    pub consumed_coland_groups: Vec<FixedUlid>,
}

impl EntryFootprint {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn read(&mut self, key: FootprintKey) -> &mut Self {
        self.reads.push(key);
        self
    }

    pub fn write(&mut self, key: FootprintKey) -> &mut Self {
        self.writes.push(key);
        self
    }
}

/// Assert `∀ i != j, ¬Conflicts(write(i), read(j) ∪ write(j))` and global `QueueAdmissionFence.consumed`
/// co-landing group consumption exclusion across all slots in one `SignedJournalFrame`.
pub fn assert_frame_disjoint(slots: &[EntryFootprint]) -> Result<()> {
    // 1. Pairwise RW/WR/WW footprint disjointness.
    for i in 0..slots.len() {
        for j in 0..slots.len() {
            if i == j {
                continue;
            }
            for w in &slots[i].writes {
                for r in &slots[j].reads {
                    if keys_conflict(w, r) {
                        return Err(CoreError::FootprintConflict(format!(
                            "slot {i} write {w:?} conflicts with slot {j} read {r:?}"
                        )));
                    }
                }
                for w2 in &slots[j].writes {
                    if keys_conflict(w, w2) {
                        return Err(CoreError::FootprintConflict(format!(
                            "slot {i} write {w:?} conflicts with slot {j} write {w2:?}"
                        )));
                    }
                }
            }
        }
    }

    // 2. Global `QueueAdmissionFence.consumed`: no `Enqueue` in the frame may reference any
    //    `group_id` consumed by a `CommitLanding` in the same frame, symmetrically across all slots
    //    and across distinct repositories.
    let mut consumed: BTreeSet<&FixedUlid> = BTreeSet::new();
    for slot in slots {
        for gid in &slot.consumed_coland_groups {
            consumed.insert(gid);
        }
    }
    if !consumed.is_empty() {
        for (i, slot) in slots.iter().enumerate() {
            for gid in &slot.enqueued_coland_groups {
                if consumed.contains(gid) {
                    return Err(CoreError::FootprintConflict(format!(
                        "slot {i} Enqueue references co-landing group {} consumed in the same frame",
                        gid.as_str()
                    )));
                }
            }
        }
    }

    Ok(())
}

/// Maximum links in a `SignedTokenChain`, root `T_0` to leaf `T_8` (`PS-WIRE-TOK-01`).
const MAX_TOKEN_CHAIN_LINKS: usize = 9;

/// One link in a delegated `SignedTokenChain` used to derive `CallerGrantReads` (`PS-MUT-00`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenChainGrantLink {
    pub token_id: [u8; 16],
    pub ancestor_token_ids: Vec<[u8; 16]>,
    pub actor_id: String,
    pub issuer_key_id: Digest,
    /// Enrolled `TokenIssuer` ID owning `issuer_key_id`, if any (`Some` mandatory on link `0`).
    pub enrolled_issuer_id: Option<String>,
    pub holder_key_id: Option<Digest>,
}

/// Derive `CallerGrantReads` for a `DirectPrincipal` caller (`PS-MUT-00`).
#[must_use]
pub fn direct_caller_grant_reads(
    scope_repo: Option<&str>,
    actor_id: &str,
    signer_key_id: &Digest,
    required_roles: &[RoleId],
) -> Vec<FootprintKey> {
    let mut keys = vec![
        FootprintKey::Principal(actor_id.to_owned()),
        FootprintKey::KeyOwner(0, actor_id.to_owned()),
        FootprintKey::GlobalKey(signer_key_id.clone()),
        FootprintKey::Role(None, actor_id.to_owned(), RoleId::GlobalAdmin as u8),
    ];
    for &role in required_roles {
        keys.push(FootprintKey::Role(
            scope_repo.map(str::to_owned),
            actor_id.to_owned(),
            role as u8,
        ));
    }
    keys
}

/// Derive `CallerGrantReads` for a `DelegatedToken` caller (`PS-MUT-00`), including
/// `resolved_issuer_owner(chain, i)` propagation for `i >= 1`.
pub fn delegated_caller_grant_reads(
    scope_repo: Option<&str>,
    sponsor_id: &str,
    required_roles: &[RoleId],
    chain: &[TokenChainGrantLink],
) -> Result<Vec<FootprintKey>> {
    if !(1..=MAX_TOKEN_CHAIN_LINKS).contains(&chain.len()) {
        return Err(CoreError::InvalidSignature(
            "DelegatedToken chain must have 1..=9 links".into(),
        ));
    }
    let mut keys = vec![
        FootprintKey::Principal(sponsor_id.to_owned()),
        FootprintKey::KeyOwner(0, sponsor_id.to_owned()),
        FootprintKey::Role(None, sponsor_id.to_owned(), RoleId::GlobalAdmin as u8),
    ];
    for &role in required_roles {
        keys.push(FootprintKey::Role(
            scope_repo.map(str::to_owned),
            sponsor_id.to_owned(),
            role as u8,
        ));
    }
    let mut resolved_issuer = chain[0].enrolled_issuer_id.clone().ok_or_else(|| {
        CoreError::InvalidSignature("root token T_0 must resolve to an enrolled TokenIssuer".into())
    })?;
    for link in chain {
        if let Some(ref own) = link.enrolled_issuer_id {
            resolved_issuer = own.clone();
        }
        keys.push(FootprintKey::Principal(link.actor_id.clone()));
        keys.push(FootprintKey::GlobalId(link.actor_id.clone()));
        keys.push(FootprintKey::TokenChain(link.token_id));
        keys.push(FootprintKey::KeyOwner(1, resolved_issuer.clone()));
        keys.push(FootprintKey::GlobalKey(link.issuer_key_id.clone()));
        for &anc in &link.ancestor_token_ids {
            keys.push(FootprintKey::TokenChain(anc));
        }
        if let Some(ref hk) = link.holder_key_id {
            keys.push(FootprintKey::GlobalKey(hk.clone()));
        }
    }
    Ok(keys)
}
