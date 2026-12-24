//! Structured Ring 0 error types with normative protocol error codes (`PS-CORE-*`, `PS-WIRE-*`, `PS-MUT-*`).

use core::fmt;

/// Normative error codes surfaced by Ring 0 core, CAS, and kernel verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreError {
    /// CBOR violated RFC 8949 §4.2 core determinism or Ring 0 structural limits.
    InvalidCbor(String),
    /// Value violated `BoundedSqlInt` / `PositiveSqlInt` bounds or checked arithmetic overflowed.
    BoundsViolation(&'static str),
    /// Log ordinal or clock reached terminal fail-closed capacity (`ERR_LOG_CAPACITY_EXHAUSTED`).
    LogCapacityExhausted(&'static str),
    /// Identifier grammar (`SegmentId`, `SlashId`, `ScopedId`, `FixedUlid`, `RepoPath`) failed validation.
    InvalidIdentifier(String),
    /// Digest algorithm, width, or domain-tagged hash failed validation.
    InvalidDigest(String),
    /// Post-quantum verifying key, signature width, algorithm binding, or verification failed.
    InvalidSignature(String),
    /// Pack container, 64-byte footer, `.widx` directory, or `ChunkManifest` failed verification.
    InvalidPack(String),
    /// Streamed `WVNBNDL1` `PortableBundle` framing or manifest failed verification.
    InvalidBundle(String),
    /// Journal frame header, Merkle `entries_root`, clock step, or writer epoch failed verification.
    InvalidFrame(String),
    /// Read lease expired, `min_seen_ordinal` unavailable, or post-takeover drain incomplete.
    LeaseViolation(String),
    /// Intra-frame `PS-MUT-00` footprint conflict or co-landing group exclusion violation.
    FootprintConflict(String),
    /// Durable Ring 0 `MergeTrain`, `RetractRecord`, or `EvictToNeedsRepair` invariant failed.
    ProtocolViolation {
        code: &'static str,
        detail: String,
    },
}

impl CoreError {
    #[must_use]
    pub fn protocol(code: &'static str, detail: impl Into<String>) -> Self {
        Self::ProtocolViolation {
            code,
            detail: detail.into(),
        }
    }

    #[must_use]
    pub fn code(&self) -> Option<&'static str> {
        match self {
            Self::LogCapacityExhausted(_) => Some("ERR_LOG_CAPACITY_EXHAUSTED"),
            Self::ProtocolViolation { code, .. } => Some(code),
            _ => None,
        }
    }
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidCbor(m) => write!(f, "invalid canonical CBOR: {m}"),
            Self::BoundsViolation(m) => write!(f, "bounds violation: {m}"),
            Self::LogCapacityExhausted(m) => write!(f, "ERR_LOG_CAPACITY_EXHAUSTED: {m}"),
            Self::InvalidIdentifier(m) => write!(f, "invalid identifier: {m}"),
            Self::InvalidDigest(m) => write!(f, "invalid digest: {m}"),
            Self::InvalidSignature(m) => write!(f, "invalid PQC signature: {m}"),
            Self::InvalidPack(m) => write!(f, "invalid pack: {m}"),
            Self::InvalidBundle(m) => write!(f, "invalid bundle: {m}"),
            Self::InvalidFrame(m) => write!(f, "invalid journal frame: {m}"),
            Self::LeaseViolation(m) => write!(f, "read lease violation: {m}"),
            Self::FootprintConflict(m) => write!(f, "PS-MUT-00 footprint conflict: {m}"),
            Self::ProtocolViolation { code, detail } => write!(f, "{code}: {detail}"),
        }
    }
}

impl std::error::Error for CoreError {}

pub type Result<T> = core::result::Result<T, CoreError>;
