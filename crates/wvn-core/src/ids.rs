//! `PS-CORE-04` canonical identifier types, `FixedUlid` incarnation encoding, and `RoleId` matrix.

use crate::bounds::{M_SQL_MAX, PositiveSqlInt};
use crate::error::{CoreError, Result};

const CROCKFORD_ALPHABET: &[u8; 32] = b"0123456789ABCDEFGHJKMNPQRSTVWXYZ";

#[inline]
fn is_id_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')
}

/// ASCII `SegmentId`: `1..=128` chars `[A-Za-z0-9._-]+`, never `"."` or `".."`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SegmentId(String);

impl SegmentId {
    pub fn parse(s: impl Into<String>) -> Result<Self> {
        let s = s.into();
        validate_segment_id(&s)?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

pub fn validate_segment_id(s: &str) -> Result<()> {
    let b = s.as_bytes();
    if !(1..=128).contains(&b.len()) || s == "." || s == ".." || !b.iter().all(|&c| is_id_char(c)) {
        return Err(CoreError::InvalidIdentifier(format!(
            "invalid SegmentId {s:?}"
        )));
    }
    Ok(())
}

/// ASCII `SlashId`: `1..=128` bytes `[A-Za-z0-9._-]+(?:/[A-Za-z0-9._-]+)*`, no `"."`/`".."` segment.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SlashId(String);

impl SlashId {
    pub fn parse(s: impl Into<String>) -> Result<Self> {
        let s = s.into();
        validate_slash_id(&s)?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

pub fn validate_slash_id(s: &str) -> Result<()> {
    if !(1..=128).contains(&s.len()) {
        return Err(CoreError::InvalidIdentifier(format!(
            "invalid SlashId {s:?}"
        )));
    }
    for seg in s.split('/') {
        validate_segment_id(seg).map_err(|_| {
            CoreError::InvalidIdentifier(format!("invalid SlashId segment in {s:?}"))
        })?;
    }
    Ok(())
}

/// ASCII `ScopedId`: `1..=128` bytes, at most one `:`, `/`-separated valid segments.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopedId(String);

impl ScopedId {
    pub fn parse(s: impl Into<String>) -> Result<Self> {
        let s = s.into();
        validate_scoped_id(&s)?;
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

pub fn validate_scoped_id(s: &str) -> Result<()> {
    if !(1..=128).contains(&s.len()) {
        return Err(CoreError::InvalidIdentifier(format!(
            "invalid ScopedId {s:?}"
        )));
    }
    let mut parts = s.split(':');
    let first = parts
        .next()
        .ok_or_else(|| CoreError::InvalidIdentifier("empty ScopedId".into()))?;
    if first.is_empty() || !first.bytes().all(is_id_char) || first == "." || first == ".." {
        // First part may also have `/` only if there is no `:`!
        if parts.clone().next().is_some() {
            return Err(CoreError::InvalidIdentifier(format!(
                "invalid ScopedId prefix before ':' in {s:?}"
            )));
        }
        return validate_slash_id(first)
            .map_err(|_| CoreError::InvalidIdentifier(format!("invalid ScopedId {s:?}")));
    }
    if let Some(second) = parts.next() {
        if parts.next().is_some() {
            return Err(CoreError::InvalidIdentifier(format!(
                "ScopedId contains more than one ':' in {s:?}"
            )));
        }
        validate_slash_id(second).map_err(|_| {
            CoreError::InvalidIdentifier(format!("invalid ScopedId suffix in {s:?}"))
        })?;
    }
    Ok(())
}

/// 26-byte uppercase Crockford Base32 `FixedUlid` (`[0-3][0-9A-HJKMNP-TV-Z]{25}`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FixedUlid(String);

impl FixedUlid {
    pub fn parse(s: impl Into<String>) -> Result<Self> {
        let s = s.into();
        let _ = decode_fixed_ulid(&s)?;
        Ok(Self(s))
    }

    /// Encode `(writer_epoch, per_epoch_pack_seq)` into a canonical pack `incarnation_ulid`.
    pub fn from_epoch_seq(writer_epoch: PositiveSqlInt, seq: u64) -> Result<Self> {
        if seq == 0 {
            return Err(CoreError::InvalidIdentifier(
                "pack incarnation seq must be >= 1".into(),
            ));
        }
        Ok(Self(encode_fixed_ulid(writer_epoch.get(), seq)?))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn decode_epoch_seq(&self) -> Result<(u64, u64)> {
        decode_fixed_ulid(&self.0)
    }
}

fn crockford_val(c: u8) -> Option<u8> {
    CROCKFORD_ALPHABET
        .iter()
        .position(|&ch| ch == c)
        .map(|i| i as u8)
}

/// Encode `(epoch: 0..i64::MAX, seq: u64)` as 26-char Crockford Base32 (`[0-3]...`, top bit 0).
pub fn encode_fixed_ulid(epoch: u64, seq: u64) -> Result<String> {
    if epoch >= M_SQL_MAX {
        return Err(CoreError::InvalidIdentifier(
            "FixedUlid epoch must be < i64::MAX".into(),
        ));
    }
    let mut val: u128 = ((u128::from(epoch) & 0x7FFF_FFFF_FFFF_FFFF) << 64) | u128::from(seq);
    let mut buf = [0u8; 26];
    for i in (0..26).rev() {
        buf[i] = CROCKFORD_ALPHABET[(val & 31) as usize];
        val >>= 5;
    }
    Ok(String::from_utf8(buf.to_vec()).expect("ASCII Crockford ULID"))
}

/// Validate and decode a 26-char uppercase Crockford Base32 `FixedUlid` into `(epoch, seq)`.
pub fn decode_fixed_ulid(s: &str) -> Result<(u64, u64)> {
    let b = s.as_bytes();
    if b.len() != 26 || !matches!(b[0], b'0'..=b'3') {
        return Err(CoreError::InvalidIdentifier(format!(
            "invalid FixedUlid {s:?}"
        )));
    }
    let mut val: u128 = 0;
    for &ch in b {
        let d = crockford_val(ch).ok_or_else(|| {
            CoreError::InvalidIdentifier(format!("invalid FixedUlid char in {s:?}"))
        })?;
        val = (val << 5) | u128::from(d);
    }
    let epoch = (val >> 64) as u64;
    let seq = val as u64;
    Ok((epoch, seq))
}

/// `QueueAdmissionId` rendered externally as `"qadm_<base10>"` (`PS-CORE-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueueAdmissionId(PositiveSqlInt);

impl QueueAdmissionId {
    #[must_use]
    pub const fn new(id: PositiveSqlInt) -> Self {
        Self(id)
    }

    #[must_use]
    pub const fn raw(self) -> PositiveSqlInt {
        self.0
    }

    #[must_use]
    pub fn render(self) -> String {
        format!("qadm_{}", self.0.get())
    }
}

/// `RoleId` (`u8` `0..=5`) & normative action permission bitsets (`PS-CORE-04`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum RoleId {
    GlobalAdmin = 0,
    RepoAdmin = 1,
    Lead = 2,
    HumanReviewer = 3,
    PolicyOwner = 4,
    ReleaseOwner = 5,
}

impl RoleId {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            0 => Ok(Self::GlobalAdmin),
            1 => Ok(Self::RepoAdmin),
            2 => Ok(Self::Lead),
            3 => Ok(Self::HumanReviewer),
            4 => Ok(Self::PolicyOwner),
            5 => Ok(Self::ReleaseOwner),
            _ => Err(CoreError::BoundsViolation("RoleId must be in 0..=5")),
        }
    }

    #[must_use]
    pub const fn bit(self) -> u8 {
        1u8 << (self as u8)
    }
}

/// Bitmask over `RoleId` `0..=5`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct RoleSet(u8);

impl RoleSet {
    pub const EMPTY: Self = Self(0);
    pub const READ: Self = Self(0b0011_1111); // {0,1,2,3,4,5}
    pub const SUBMIT: Self = Self(0b0000_0111); // {0,1,2}
    pub const WITHDRAW_APPROVALS: Self = Self(0b0001_1111); // {0,1,2,3,4}
    pub const APPROVE: Self = Self(0b0001_1111); // {0,1,2,3,4}
    pub const QUALIFY_SCOPE: Self = Self(0b0001_0111); // {0,1,2,4}
    pub const QUEUE_MANAGE: Self = Self(0b0000_0111); // {0,1,2}
    pub const LAND: Self = Self(0b0000_0111); // {0,1,2}
    pub const RELEASE: Self = Self(0b0010_0111); // {0,1,2,5}
    pub const MODULE_MUTATE: Self = Self(0b0010_0111); // {0,1,2,5}

    #[must_use]
    pub const fn from_role(r: RoleId) -> Self {
        Self(r.bit())
    }

    pub fn insert(&mut self, r: RoleId) {
        self.0 |= r.bit();
    }

    pub fn remove(&mut self, r: RoleId) {
        self.0 &= !r.bit();
    }

    #[must_use]
    pub const fn contains(self, r: RoleId) -> bool {
        (self.0 & r.bit()) != 0
    }

    #[must_use]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    /// `EffectiveRoles(repo, p) = (global_roles ∩ {GlobalAdmin}) ∪ repo_roles`.
    #[must_use]
    pub const fn effective(global_roles: Self, repo_roles: Self) -> Self {
        Self((global_roles.0 & RoleId::GlobalAdmin.bit()) | repo_roles.0)
    }
}

/// Normative capability token verb bit indices `0..=10` (`PS-WIRE-TOK-01`, `PS-CORE-04`).
///
/// Every delegated operation MUST name one of these typed verbs rather than a raw bit number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CapabilityVerb {
    Read = 0,
    Submit = 1,
    Reconcile = 2,
    Approve = 3,
    QueueManage = 4,
    Land = 5,
    Revert = 6,
    TaskRefBind = 7,
    SeqIssue = 8,
    ReleaseBuild = 9,
    ModuleMutate = 10,
}

impl CapabilityVerb {
    pub fn from_u8(v: u8) -> Result<Self> {
        match v {
            0 => Ok(Self::Read),
            1 => Ok(Self::Submit),
            2 => Ok(Self::Reconcile),
            3 => Ok(Self::Approve),
            4 => Ok(Self::QueueManage),
            5 => Ok(Self::Land),
            6 => Ok(Self::Revert),
            7 => Ok(Self::TaskRefBind),
            8 => Ok(Self::SeqIssue),
            9 => Ok(Self::ReleaseBuild),
            10 => Ok(Self::ModuleMutate),
            _ => Err(CoreError::BoundsViolation(
                "CapabilityVerb must be in 0..=10",
            )),
        }
    }

    #[must_use]
    pub const fn bit_index(self) -> u8 {
        self as u8
    }

    #[must_use]
    pub const fn mask(self) -> u64 {
        1u64 << (self as u64)
    }

    #[must_use]
    pub const fn is_present_in(self, verbs_mask: u64) -> bool {
        (verbs_mask & self.mask()) != 0
    }
}
