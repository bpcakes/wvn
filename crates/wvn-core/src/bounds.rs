//! `PS-CORE-03` bounded integer types (`BoundedSqlInt`, `PositiveSqlInt`) and normative Ring 0 limits.

use crate::error::{CoreError, Result};

/// `M = i64::MAX = 9_223_372_036_854_775_807` (`2^63 - 1`).
pub const M_SQL_MAX: u64 = i64::MAX as u64;

/// Maximum journal frame ordinal (`ordinal < M - 2`, so `applied_log_len = ordinal + 1 <= M - 2`).
pub const MAX_JOURNAL_ORDINAL: u64 = M_SQL_MAX - 3;

/// Maximum journal clock value (`journal_clock_ms < M - 100_000_000`).
pub const MAX_JOURNAL_CLOCK_MS: u64 = M_SQL_MAX - 100_000_001;

/// Maximum autonomous-only frame forward clock step (`1 h`).
pub const MAX_AUTONOMOUS_CLOCK_STEP_MS: u64 = 3_600_000;

/// Maximum client/admin-signed frame forward clock jump without `AdvanceClock` votes (`24 h`).
pub const MAX_SINGLE_FRAME_CLOCK_JUMP_MS: u64 = 86_400_000;

/// Consecutive jump ceiling (`12 h`) requiring a live `GlobalAdmin` command on the second frame.
pub const MAX_CONSECUTIVE_CLOCK_JUMP_MS: u64 = 43_200_000;

/// Minimum forward clock step on `ClaimWriterEpoch` (`10 s`).
pub const WRITER_READ_LEASE_MS: u64 = 10_000;

/// Maximum host continuous-clock measurement drift tolerance (`500 ms`).
pub const MAX_HOST_MONO_DRIFT_MS: u64 = 500;

/// Minimum local continuous-clock post-takeover drain before security-narrowing mutations (`11,001 ms`).
pub const POST_TAKEOVER_DRAIN_MS: u64 = 11_001;

/// Maximum entries per `SignedJournalFrame`.
pub const MAX_LOG_FRAME_ENTRIES: usize = 64;

/// Maximum encoded bytes of a `SignedJournalFrame` (bare and every projected bundle view, `16 MiB`).
pub const MAX_JOURNAL_FRAME_BYTES: usize = 16_777_216;

/// Maximum CBOR container items / map pairs (`65,536`).
pub const MAX_CBOR_CONTAINER_LEN: usize = 65_536;

/// Maximum CBOR `tstr` UTF-8 byte length (`65,536` B).
pub const MAX_CBOR_TEXT_BYTES: usize = 65_536;

/// Maximum CBOR nesting depth (`32`).
pub const MAX_CBOR_DEPTH: usize = 32;

/// Maximum `BundleMetaPage` rows per column (`65,536`).
pub const MAX_BUNDLE_META_PAGE_ROWS: usize = 65_536;

/// Maximum `BundleMetaPage` encoded CBOR bytes (`16 MiB`).
pub const MAX_BUNDLE_META_PAGE_BYTES: usize = 16_777_216;

/// Maximum `BundleMetaPage` count (`65,536`).
pub const MAX_BUNDLE_META_PAGES: usize = 65_536;

/// Maximum compressed payload bytes per `WVNPACK1` pack (`128 MiB`).
pub const MAX_PACK_PAYLOAD_BYTES: usize = 134_217_728;

/// Maximum members per `WVNPACK1` pack (`262,144`).
pub const MAX_PACK_ENTRIES: usize = 262_144;

/// Maximum unchunked `WholeBlob` size (`256 KiB`).
pub const WHOLE_BLOB_MAX_BYTES: usize = 262_144;

/// FastCDC 2020 minimum chunk size (`256 KiB`).
pub const FASTCDC_MIN: usize = 262_144;

/// FastCDC 2020 normal (target average) chunk size (`1 MiB`).
pub const FASTCDC_NORMAL: usize = 1_048_576;

/// FastCDC 2020 maximum chunk size (`4 MiB`).
pub const FASTCDC_MAX: usize = 4_194_304;

/// Maximum chunks per `ChunkManifest`.
pub const MAX_MANIFEST_CHUNKS: usize = 16_384;

/// Shared Myers frontier-point + snake-line probe allowance for `CleanAutoRestack3Way`.
pub const MAX_MYERS_WORK_UNITS: usize = 262_144;

/// Shared Patience anchor-scan line allowance across both `CleanAutoRestack3Way` merge alignments.
pub const MAX_PATIENCE_WORK_UNITS: usize = 1_048_576;

/// Maximum `depends_on_change` queue chain depth.
pub const MAX_QUEUE_DEPENDENCY_DEPTH: usize = 64;

/// Maximum `Runner` clock skew tolerance (`60 s`).
pub const MAX_RUNNER_CLOCK_SKEW_MS: u64 = 60_000;

/// Strict orphan pack minimum age (`24 h`).
pub const ORPHAN_MIN_AGE_MS: u64 = 86_400_000;

/// `BoundedSqlInt`: integer strictly in `0 <= x < i64::MAX` (`PS-CORE-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct BoundedSqlInt(u64);

impl BoundedSqlInt {
    pub const ZERO: Self = Self(0);
    pub const MAX: Self = Self(M_SQL_MAX - 1);

    pub fn new(value: u64) -> Result<Self> {
        if value < M_SQL_MAX {
            Ok(Self(value))
        } else {
            Err(CoreError::BoundsViolation(
                "BoundedSqlInt requires 0 <= x < i64::MAX",
            ))
        }
    }

    #[must_use]
    pub const fn get(self) -> u64 {
        self.0
    }

    pub fn checked_add(self, rhs: u64) -> Result<Self> {
        if rhs <= (M_SQL_MAX - 1) - self.0 {
            Ok(Self(self.0 + rhs))
        } else {
            Err(CoreError::BoundsViolation(
                "BoundedSqlInt addition overflow",
            ))
        }
    }

    pub fn checked_succ(self) -> Result<Self> {
        self.checked_add(1)
    }

    pub fn checked_sub(self, rhs: u64) -> Result<Self> {
        self.0
            .checked_sub(rhs)
            .map(Self)
            .ok_or(CoreError::BoundsViolation(
                "BoundedSqlInt subtraction underflow",
            ))
    }
}

/// `PositiveSqlInt`: integer strictly in `1 <= x < i64::MAX` (`PS-CORE-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PositiveSqlInt(u64);

impl PositiveSqlInt {
    pub const ONE: Self = Self(1);
    pub const MAX: Self = Self(M_SQL_MAX - 1);

    pub fn new(value: u64) -> Result<Self> {
        if (1..M_SQL_MAX).contains(&value) {
            Ok(Self(value))
        } else {
            Err(CoreError::BoundsViolation(
                "PositiveSqlInt requires 1 <= x < i64::MAX",
            ))
        }
    }

    #[must_use]
    pub const fn get(self) -> u64 {
        self.0
    }

    #[must_use]
    pub const fn as_bounded(self) -> BoundedSqlInt {
        BoundedSqlInt(self.0)
    }

    pub fn checked_add(self, rhs: u64) -> Result<Self> {
        if rhs <= (M_SQL_MAX - 1) - self.0 {
            Ok(Self(self.0 + rhs))
        } else {
            Err(CoreError::BoundsViolation(
                "PositiveSqlInt addition overflow",
            ))
        }
    }

    pub fn checked_succ(self) -> Result<Self> {
        self.checked_add(1)
    }
}
