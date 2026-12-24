//! `PS-CORE-03` & `PS-PROJ-01` continuous-clock `ReadLease`, inclusive `min_seen_ordinal` `ReadCut`,
//! post-takeover `> 10,500 ms` security-narrowing drain, and terminal `LogCapacityExhausted` guard.

use wvn_core::bounds::{
    BoundedSqlInt, M_SQL_MAX, MAX_HOST_MONO_DRIFT_MS, MAX_JOURNAL_CLOCK_MS, POST_TAKEOVER_DRAIN_MS,
    PositiveSqlInt, WRITER_READ_LEASE_MS,
};
use wvn_core::error::{CoreError, Result};

/// Requested read freshness policy (`PS-CORE-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadFreshness {
    /// Bounded-staleness ordinary read (`< 10,000 ms` continuous start-of-check lease).
    Ordinary { min_seen_ordinal: Option<u64> },
    /// Immediate-freshness `ReadCut` (`0` stale frames; always refreshes inline).
    ReadCut { min_seen_ordinal: Option<u64> },
}

/// Pure Sans-IO read-lease & takeover-drain controller for one `wvnd` node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadLeaseState {
    pub applied_log_len: BoundedSqlInt,
    pub held_epoch: PositiveSqlInt,
    pub last_uncontested_tip_ms: u64,
    pub last_journal_clock_ms: BoundedSqlInt,
    /// Local continuous monotonic timestamp when this node's `ClaimWriterEpoch` committed (`None` for genesis epoch 1).
    pub takeover_committed_at_ms: Option<u64>,
    pub halted: bool,
}

impl ReadLeaseState {
    #[must_use]
    pub const fn new(
        applied_log_len: BoundedSqlInt,
        held_epoch: PositiveSqlInt,
        last_uncontested_tip_ms: u64,
        last_journal_clock_ms: BoundedSqlInt,
        takeover_committed_at_ms: Option<u64>,
    ) -> Self {
        Self {
            applied_log_len,
            held_epoch,
            last_uncontested_tip_ms,
            last_journal_clock_ms,
            takeover_committed_at_ms,
            halted: false,
        }
    }

    /// Fail-closed check for terminal `LogCapacityExhausted` before any append I/O (`PS-CORE-03`).
    pub fn check_append_capacity(&self) -> Result<()> {
        if self.halted {
            return Err(CoreError::LeaseViolation(
                "writer node is halted/fenced".into(),
            ));
        }
        // applied_log_len == M - 2 OR prev_clock_ms + 10_000 >= M - 100_000_000
        if self.applied_log_len.get() >= M_SQL_MAX - 2 {
            return Err(CoreError::LogCapacityExhausted(
                "applied_log_len reached M - 2",
            ));
        }
        if self.last_journal_clock_ms.get().saturating_add(WRITER_READ_LEASE_MS)
            > MAX_JOURNAL_CLOCK_MS
        {
            return Err(CoreError::LogCapacityExhausted(
                "last_journal_clock_ms + 10_000 reached M - 100_000_000 ceiling",
            ));
        }
        Ok(())
    }

    /// Record linearizable `PackStore::head("journal/<applied_log_len>.cbor") == NotFound`.
    ///
    /// MUST pass `check_start_cont_ms` sampled **at the start** of the `head` probe, never at completion.
    pub fn record_head_not_found(&mut self, check_start_cont_ms: u64) -> Result<()> {
        if self.halted {
            return Err(CoreError::LeaseViolation(
                "cannot refresh lease on halted writer".into(),
            ));
        }
        if check_start_cont_ms > self.last_uncontested_tip_ms {
            self.last_uncontested_tip_ms = check_start_cont_ms;
        }
        Ok(())
    }

    /// Advance local tip after committing an own-written frame or catching up passively.
    pub fn record_tip_advanced(
        &mut self,
        new_applied_log_len: BoundedSqlInt,
        new_journal_clock_ms: BoundedSqlInt,
        check_start_cont_ms: u64,
    ) -> Result<()> {
        if new_applied_log_len.get() < self.applied_log_len.get() {
            return Err(CoreError::LeaseViolation(
                "applied_log_len cannot regress".into(),
            ));
        }
        self.applied_log_len = new_applied_log_len;
        self.last_journal_clock_ms = new_journal_clock_ms;
        if check_start_cont_ms > self.last_uncontested_tip_ms {
            self.last_uncontested_tip_ms = check_start_cont_ms;
        }
        Ok(())
    }

    /// Record a winning `ClaimWriterEpoch(new_epoch)` takeover on this node.
    pub fn record_takeover(
        &mut self,
        new_applied_log_len: BoundedSqlInt,
        new_epoch: PositiveSqlInt,
        new_journal_clock_ms: BoundedSqlInt,
        takeover_cont_ms: u64,
    ) -> Result<()> {
        if new_epoch.get() <= self.held_epoch.get() {
            return Err(CoreError::LeaseViolation(
                "takeover epoch must strictly exceed prior held_epoch".into(),
            ));
        }
        self.applied_log_len = new_applied_log_len;
        self.held_epoch = new_epoch;
        self.last_journal_clock_ms = new_journal_clock_ms;
        self.last_uncontested_tip_ms = takeover_cont_ms;
        self.takeover_committed_at_ms = Some(takeover_cont_ms);
        self.halted = false;
        Ok(())
    }

    /// Immediately halt all reads and writes upon fencing or probe failure (`ERR_WRITER_FENCED`).
    pub fn halt_fenced(&mut self) {
        self.halted = true;
    }

    /// Returns `true` iff the strict `< 10,000 ms` continuous start-of-check read lease is valid.
    #[must_use]
    pub const fn is_ordinary_lease_valid(&self, continuous_now_ms: u64) -> bool {
        if self.halted || continuous_now_ms < self.last_uncontested_tip_ms {
            return false;
        }
        (continuous_now_ms - self.last_uncontested_tip_ms) < WRITER_READ_LEASE_MS
    }

    /// Decide whether an incoming read requires an inline `PackStore::head` refresh (`PS-CORE-03`).
    ///
    /// Note the strict inclusive condition `min_seen_ordinal >= applied_log_len`:
    /// `applied_log_len = L` covers 0-based ordinals `0 ..= L - 1`, so seeing ordinal `L`
    /// requires refreshing until `applied_log_len > L`.
    pub fn requires_inline_refresh(
        &self,
        freshness: ReadFreshness,
        continuous_now_ms: u64,
    ) -> Result<bool> {
        if self.halted {
            return Err(CoreError::LeaseViolation(
                "writer is halted; cannot serve authorized reads".into(),
            ));
        }
        match freshness {
            ReadFreshness::ReadCut { .. } => Ok(true),
            ReadFreshness::Ordinary { min_seen_ordinal } => {
                if let Some(seen) = min_seen_ordinal
                    && seen >= self.applied_log_len.get()
                {
                    return Ok(true);
                }
                Ok(!self.is_ordinary_lease_valid(continuous_now_ms))
            }
        }
    }

    /// Post-refresh read guard enforcing `applied_log_len > min_seen_ordinal` (`ERR_MIN_ORDINAL_UNAVAILABLE`).
    pub fn validate_post_refresh_read(
        &self,
        freshness: ReadFreshness,
        continuous_now_ms: u64,
    ) -> Result<()> {
        if self.halted {
            return Err(CoreError::LeaseViolation("writer is halted".into()));
        }
        if !self.is_ordinary_lease_valid(continuous_now_ms) {
            return Err(CoreError::LeaseViolation(
                "read lease expired before reply".into(),
            ));
        }
        let min_seen = match freshness {
            ReadFreshness::Ordinary { min_seen_ordinal }
            | ReadFreshness::ReadCut { min_seen_ordinal } => min_seen_ordinal,
        };
        if let Some(seen) = min_seen
            && self.applied_log_len.get() <= seen
        {
            return Err(CoreError::protocol(
                "ERR_MIN_ORDINAL_UNAVAILABLE",
                format!(
                    "post-refresh applied_log_len {} <= requested min_seen_ordinal {seen}",
                    self.applied_log_len.get()
                ),
            ));
        }
        Ok(())
    }

    /// Returns `true` iff a security-narrowing mutation (`RevokeIdentity`, `RotateKey` revoking a key,
    /// `SetAccessGrant` revoking a role/runner, or `RedactContent`) may be acknowledged now.
    ///
    /// Requires `continuous_now_ms >= takeover_committed_at_ms + POST_TAKEOVER_DRAIN_MS` (`11,001 ms`),
    /// guaranteeing strictly `> 10,500 ms` real continuous monotonic elapsed time under `<= 500 ms` host drift.
    #[must_use]
    pub const fn can_acknowledge_security_narrowing(&self, continuous_now_ms: u64) -> bool {
        if self.halted {
            return false;
        }
        match self.takeover_committed_at_ms {
            None => true,
            Some(t0) => {
                continuous_now_ms >= t0
                    && (continuous_now_ms - t0) >= POST_TAKEOVER_DRAIN_MS
                    && (POST_TAKEOVER_DRAIN_MS - MAX_HOST_MONO_DRIFT_MS) > WRITER_READ_LEASE_MS
            }
        }
    }
}
