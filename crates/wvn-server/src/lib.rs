//! Single-log local writer. A caller owns a writer exclusively while in use.
//! No network listener, user sessions, parsing of source files or durable leases.

pub mod providers;
mod storage;
#[cfg(test)]
mod tests;
mod uploads;
mod view;

use std::collections::BTreeSet;
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use anyhow::{Context, Result, bail, ensure};
use nix::fcntl::{Flock, FlockArg};
use nix::time::{ClockId, clock_gettime};
use wvn_cas::{ZstdCodec, encode_local_nibble_segment};
use wvn_core::{
    BoundedSqlInt, CborValue as V, Digest, PositiveSqlInt, PqcSigner, PqcVerifier, SegmentId,
    bounds::{MAX_AUTONOMOUS_CLOCK_STEP_MS, MAX_SINGLE_FRAME_CLOCK_JUMP_MS, WRITER_READ_LEASE_MS},
    cbor_decode, cbor_encode, domains,
};
use wvn_kernel::{
    FrameClockClass, JournalReplayState, ReadFreshness, ReadLeaseState, ReplayRequest,
    parse_log_entry_envelope,
};
use wvn_verify::store::{WriterCatalog, inspect_writer_store, read_journal_frame};

use crate::view::{Snapshot, View};

fn wall_ms() -> Result<u64> {
    Ok(SystemTime::now()
        .duration_since(UNIX_EPOCH)?
        .as_millis()
        .try_into()?)
}

// PS-CORE-03. Check the *uncapped* wall gap, including across restart.
// Only a quorum-verified tag 9 may cross this boundary.
fn ordinary_clock(
    previous: BoundedSqlInt,
    wall: u64,
    class: FrameClockClass,
) -> Result<BoundedSqlInt> {
    let gap = wall.saturating_sub(previous.get());
    ensure!(
        gap <= MAX_SINGLE_FRAME_CLOCK_JUMP_MS,
        "ERR_CLOCK_JUMP_REQUIRES_ADMIN"
    );
    let step = match class {
        FrameClockClass::ClaimWriterEpoch => {
            gap.clamp(WRITER_READ_LEASE_MS, MAX_AUTONOMOUS_CLOCK_STEP_MS)
        }
        FrameClockClass::WriterAutonomousOnly => gap.min(MAX_AUTONOMOUS_CLOCK_STEP_MS),
        FrameClockClass::ClientOrAdminSigned { .. } => gap,
        FrameClockClass::AdminAdvanceClockQuorum => bail!("explicit voted clock required"),
    };
    Ok(previous.checked_add(step)?)
}

/// Suspend-inclusive, independent of the wall clock. Darwin's raw monotonic
/// clock includes sleep, unlike CLOCK_UPTIME_RAW and std::time::Instant.
pub fn continuous_ms() -> Result<u64> {
    #[cfg(target_os = "macos")]
    let clock = ClockId::from_raw(nix::libc::CLOCK_MONOTONIC_RAW);
    #[cfg(target_os = "linux")]
    let clock = ClockId::CLOCK_BOOTTIME;
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    compile_error!("wvnd requires a qualified suspend-inclusive clock");
    let time = clock_gettime(clock)?;
    let seconds = u64::try_from(time.tv_sec())?;
    let nanos = u64::try_from(time.tv_nsec())?;
    seconds
        .checked_mul(1000)
        .and_then(|ms| ms.checked_add(nanos / 1_000_000))
        .context("continuous clock overflow")
}

pub struct Providers<'a> {
    pub signer: &'a dyn PqcSigner,
    pub verifier: &'a dyn PqcVerifier,
    pub codec: Option<&'a dyn ZstdCodec>,
}

pub struct Options<'a> {
    pub store: &'a Path,
    pub genesis: &'a Digest,
    pub expected_tip: Option<&'a Digest>,
    pub node: SegmentId,
    /// Supplying a reason explicitly requests a new epoch.
    pub claim: Option<&'a str>,
    pub rebuild_view: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Cut {
    pub len: u64,
    pub tip: Digest,
    pub epoch: u64,
    pub clock_ms: u64,
    pub restored_len: u64,
}

/// Non-overlapping wall durations for a successful append. These never enter
/// the signed frame, logical clock or replay state.
#[derive(Debug, Clone, Copy)]
pub struct AppendTimings {
    /// Conditional frame publication, including file and directory sync.
    pub journal: Duration,
    /// Open the transaction, check the cursor and project the changes.
    pub sqlite_apply: Duration,
    /// SQLite COMMIT, including the synchronous WAL acknowledgement.
    pub sqlite_commit: Duration,
}

/// Maximum time for one cooperative local read, including the tip probe.
pub const READ_PIN_MS: u64 = 250;

/// A borrowed cancellation check for sub-operations at one pinned cut.
/// A caller must check before each bounded I/O chunk and before publishing
/// a refill. Never hold a pin while waiting for a network client.
pub struct ReaderPin<'a> {
    root: &'a Path,
    deadline: u64,
}

impl ReaderPin<'_> {
    pub fn check(&self) -> Result<()> {
        storage::check_reader(self.root)?;
        ensure!(continuous_ms()? < self.deadline, "ERR_READ_PIN_EXPIRED");
        Ok(())
    }
}

/// Votes must authorize the target in the *incoming* writer epoch.
pub struct RecoveryAdvance {
    pub clock: BoundedSqlInt,
    pub votes: Vec<V>,
}

enum Publication {
    Ordinary,
    Claim,
    Checkpoint { image: Snapshot, voted: bool },
    PreverifiedClaim,
}

pub struct Writer<'a> {
    root: PathBuf,
    node: SegmentId,
    providers: Providers<'a>,
    state: JournalReplayState,
    catalog: WriterCatalog<'a>,
    lease: ReadLeaseState,
    view: View,
    uploads: uploads::Uploads,
    last_commit_ms: u64,
    _node_lock: Flock<File>,
}

fn lock_node(root: &Path, node: &SegmentId) -> Result<Flock<File>> {
    let locks = storage::directory(root, ".wvnd")?;
    let (a, b) = encode_local_nibble_segment(node);
    let lock = storage::directory(&locks, &a)?.join(b);
    let file = storage::lock_file(&lock)?;
    Flock::lock(file, FlockArg::LockExclusiveNonblock)
        .map_err(|(_, e)| e)
        .context("a local process already owns this WriterNode")
}

/// Install an externally signed, explicitly pinned genesis. No trusted data
/// or signing material is inferred from the destination directory.
pub fn bootstrap(
    root: &Path,
    genesis: &Digest,
    raw: &[u8],
    verifier: &dyn PqcVerifier,
) -> Result<()> {
    let mut state = JournalReplayState::new(Some(genesis.clone()));
    state.apply_on_disk_frame(raw, verifier)?;
    ensure!(
        state.tip_frame_digest() == Some(genesis),
        "genesis digest mismatch"
    );
    ensure!(
        root.symlink_metadata()?.is_dir(),
        "expected a local store directory"
    );
    let journal = storage::directory(root, "journal")?;
    let _guard = storage::pin(root, true)?;
    // A crash before hard-link publication can leave staging files behind.
    // Only the exact private staging namespace is safe to ignore here.
    for entry in journal.read_dir()? {
        let entry = entry?;
        let name = entry.file_name();
        let staging = name.to_str().is_some_and(wvn_cas::local::is_staging_name);
        ensure!(
            staging && entry.file_type()?.is_file(),
            "journal is not empty"
        );
    }
    storage::put(&journal.join("0.cbor"), raw)?;
    Ok(())
}

impl<'a> Writer<'a> {
    pub fn open(opts: Options<'_>, providers: Providers<'a>) -> Result<Self> {
        Self::open_with_recovery(opts, providers, None)
    }

    pub fn open_with_recovery(
        opts: Options<'_>,
        providers: Providers<'a>,
        recovery: Option<RecoveryAdvance>,
    ) -> Result<Self> {
        ensure!(
            opts.claim.is_some() || recovery.is_none(),
            "clock recovery requires --claim"
        );
        let root = opts.store;
        ensure!(
            root.symlink_metadata()?.is_dir() && root.join("journal").symlink_metadata()?.is_dir(),
            "invalid store or journal directory"
        );
        let lock = lock_node(root, &opts.node)?;
        let _guard = storage::pin(root, true)?;
        let (report, pending, catalog) = inspect_writer_store(
            root,
            opts.genesis,
            opts.expected_tip,
            providers.verifier,
            providers.codec,
        )?;
        let state = report.state;
        let owner = state
            .epoch_owner
            .get(&state.cur_epoch)
            .context("no writer epoch")?;
        ensure!(
            opts.claim.is_some() || owner == opts.node.as_str(),
            "passive node requires an explicit claim"
        );
        active_key(&state, &opts.node, providers.signer)?;
        let view = View::recover(root, &state, opts.rebuild_view)?;
        let now = continuous_ms()?;
        // Never inherit a lease. A restarting takeover owner cannot establish
        // how long the old process drained, so the safe local drain starts now.
        let lease = ReadLeaseState::new(
            BoundedSqlInt::new(state.journal_len())?,
            PositiveSqlInt::new(state.cur_epoch)?,
            now,
            state.clock.context("missing clock")?.prev_clock_ms,
            (state.cur_epoch > 1).then_some(now),
        );
        let mut writer = Self {
            root: root.to_owned(),
            node: opts.node,
            providers,
            state,
            catalog,
            lease,
            view,
            last_commit_ms: now,
            uploads: uploads::Uploads::new(now),
            _node_lock: lock,
        };
        writer.probe()?;
        if let Some(reason) = opts.claim {
            writer.claim(reason, recovery)?;
        }
        if writer.state.redacted_log.is_empty() {
            storage::clean_staging(root)?;
        } else {
            storage::finish_purges(root, &writer.state, &pending)?;
        }
        writer.probe()?;
        let start = continuous_ms()?;
        writer.uploads = uploads::Uploads::new(start);
        writer.reap_at(start)?;
        Ok(writer)
    }

    fn claim(&mut self, reason: &str, recovery: Option<RecoveryAdvance>) -> Result<()> {
        self.lease.check_append_capacity()?;
        let epoch = self.lease.held_epoch.checked_succ()?;
        let previous = self.lease.last_journal_clock_ms;
        let wall = wall_ms()?;
        let body = V::Array(vec![
            V::Uint(epoch.get()),
            V::Text(self.node.as_str().into()),
            V::Text(reason.into()),
        ]);
        let entries = vec![V::Array(vec![V::Null, V::Uint(1), body])];
        let Some(advance) = recovery else {
            let clock = ordinary_clock(previous, wall, FrameClockClass::ClaimWriterEpoch)?;
            self.offer(entries, clock, Publication::Claim)?;
            return Ok(());
        };

        // No catch-up loop. Only the voted singleton may perform the large
        // jump. Verify both exact signed frames before publishing either one.
        ensure!(
            wall.saturating_sub(previous.get()) > MAX_SINGLE_FRAME_CLOCK_JUMP_MS,
            "recovery requires an extended outage"
        );
        ensure!(
            !advance.votes.is_empty()
                && wall.saturating_sub(advance.clock.get()) <= MAX_SINGLE_FRAME_CLOCK_JUMP_MS,
            "recovery requires votes for a current clock"
        );
        let clock = previous.checked_add(WRITER_READ_LEASE_MS)?;
        let mut next = self.lease.clone();
        next.record_takeover(
            next.applied_log_len.checked_add(1)?,
            epoch,
            clock,
            continuous_ms()?,
        )?;
        next.check_append_capacity()?;
        let claim = self.sign(&self.state, entries, clock)?;
        let mut candidate = self.state.clone();
        candidate.apply_on_disk_frame(&claim, self.providers.verifier)?;
        // The signed image covers the last cut before the claim. Its tail
        // will contain both recovery frames on the next boot.
        let (checkpoint, publication) = self.checkpoint_entry(advance.clock, advance.votes)?;
        let voted = self.sign(&candidate, vec![checkpoint], advance.clock)?;
        candidate.apply_on_disk_frame(&voted, self.providers.verifier)?;
        drop(candidate);
        self.probe()?;
        self.install(&claim, clock, Publication::PreverifiedClaim)?;
        self.install(&voted, advance.clock, publication)?;
        Ok(())
    }

    fn probe(&mut self) -> Result<()> {
        let result = self.probe_inner();
        if result.is_err() {
            self.lease.halt_fenced();
        }
        result
    }

    fn probe_inner(&mut self) -> Result<()> {
        ensure!(!self.lease.halted, "ERR_WRITER_FENCED");
        let len = self.lease.applied_log_len;
        let epoch = self.lease.held_epoch;
        let journal = self.root.join("journal");
        let head = journal.join(format!("{}.cbor", len.get()));
        let start = continuous_ms()?;
        ensure!(
            start >= self.lease.last_uncontested_tip_ms,
            "continuous clock regressed"
        );
        ensure!(journal.symlink_metadata()?.is_dir(), "invalid journal");
        match head.symlink_metadata() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e.into()),
            Ok(_) => bail!("ERR_WRITER_FENCED: another frame occupies the current cursor"),
        }
        // A missing directory or a removed predecessor is not a successful HEAD.
        let prev = read_journal_frame(&self.root, len.get() - 1)?;
        let tip = wvn_kernel::SignedJournalFrame::decode_on_disk(&prev)?;
        ensure!(
            Some(&tip.frame_digest()) == self.state.tip_frame_digest(),
            "tip changed"
        );
        self.lease.record_head_not_found_at(len, epoch, start)?;
        ensure!(
            self.lease.is_ordinary_lease_valid(continuous_ms()?),
            "tip probe timed out"
        );
        Ok(())
    }

    pub fn read(&mut self, freshness: ReadFreshness) -> Result<Cut> {
        if self
            .lease
            .requires_inline_refresh(freshness, continuous_ms()?)?
        {
            self.probe()?;
        }
        let (len, sql_tip) = self.view.cut()?;
        let tip = self
            .state
            .tip_frame_digest()
            .context("missing tip")?
            .clone();
        ensure!(
            len == self.state.journal_len() && tip.bytes() == sql_tip,
            "view cut diverged"
        );
        self.lease
            .validate_post_refresh_read(freshness, continuous_ms()?)?;
        Ok(Cut {
            len,
            tip,
            epoch: self.state.cur_epoch,
            clock_ms: self.lease.last_journal_clock_ms.get(),
            restored_len: self.view.restored_len,
        })
    }

    /// One short local operation. Use `with_reader_pin` for chunked work.
    pub fn with_pinned_cut<T>(&mut self, operation: impl FnOnce(&Cut) -> Result<T>) -> Result<T> {
        self.with_reader_pin(|cut, _| operation(cut))
    }

    /// Keep all local access and refill publication inside this callback.
    /// No late result is served. A blocked syscall cannot be interrupted
    /// safely, so a concurrent exclusive operation can time out and retry.
    pub fn with_reader_pin<T>(
        &mut self,
        operation: impl FnOnce(&Cut, &ReaderPin<'_>) -> Result<T>,
    ) -> Result<T> {
        let deadline = continuous_ms()?.saturating_add(READ_PIN_MS);
        let _guard = storage::pin(&self.root, false)?;
        let cut = self.read(ReadFreshness::ReadCut {
            min_seen_ordinal: None,
        })?;
        let pin = ReaderPin {
            root: &self.root,
            deadline,
        };
        pin.check()?;
        let result = operation(&cut, &pin)?;
        pin.check()?;
        Ok(result)
    }

    /// Drive at least once per five seconds from the local service loop.
    pub fn poll(&mut self) -> Result<()> {
        self.probe()?;
        // Keep probing and serving reads while the operator gathers votes.
        // Leave one service-loop interval for scheduling the hourly heartbeat.
        if continuous_ms()?.saturating_sub(self.last_commit_ms)
            >= MAX_AUTONOMOUS_CLOCK_STEP_MS - 5000
            && wall_ms()?.saturating_sub(self.lease.last_journal_clock_ms.get())
                <= MAX_SINGLE_FRAME_CLOCK_JUMP_MS
        {
            self.checkpoint()?;
        }
        if self.uploads.due(continuous_ms()?) {
            self.reap_orphans()?;
        }
        Ok(())
    }

    pub fn halted(&self) -> bool {
        self.lease.halted
    }

    fn next_clock(&self) -> Result<BoundedSqlInt> {
        ordinary_clock(
            self.lease.last_journal_clock_ms,
            wall_ms()?,
            FrameClockClass::WriterAutonomousOnly,
        )
    }

    /// Look up the result of an already authenticated request before issuing
    /// another journal offer. Issued sequence numbers survive restart.
    pub fn retry(
        &mut self,
        scope: Option<&str>,
        actor: &str,
        idem: &str,
        hash: &Digest,
    ) -> Result<Option<ReplayRequest>> {
        self.probe()?;
        let key = (scope.map(str::to_owned), actor.to_owned(), idem.to_owned());
        if let Some(record) = self.state.idem_table.get(&key) {
            ensure!(&record.req_hash == hash, "IDEMPOTENCY_KEY_CONFLICT");
            // A retry can be the first ACK the caller receives. During the
            // drain, authenticate the original slot before classifying it.
            if !self
                .lease
                .can_acknowledge_security_narrowing(continuous_ms()?)
            {
                let position = record.position;
                let raw = read_journal_frame(&self.root, position.ordinal)?;
                let frame = wvn_kernel::SignedJournalFrame::decode_on_disk(&raw)?;
                ensure!(
                    self.state
                        .frame_digests
                        .get(usize::try_from(position.ordinal)?)
                        == Some(&frame.frame_digest()),
                    "retry frame does not match the verified journal"
                );
                frame.verify_entries_root(&self.state.repo_seeds)?;
                let entry = frame
                    .entries
                    .get(usize::from(position.slot))
                    .context("missing retry slot")?;
                self.check_drain(entry)?;
            }
            return Ok(Some(record.clone()));
        }
        Ok(None)
    }

    pub fn checkpoint(&mut self) -> Result<Cut> {
        self.publish_checkpoint(self.next_clock()?, Vec::new())
    }

    /// Clock jumps requiring administrative votes pass through the same
    /// verified tag-9 path as ordinary hourly heartbeats.
    pub fn publish_checkpoint(&mut self, clock: BoundedSqlInt, votes: Vec<V>) -> Result<Cut> {
        let _guard = storage::pin(&self.root, true)?;
        self.probe()?;
        self.lease.check_append_capacity()?;
        if votes.is_empty() {
            self.next_clock()?;
        }
        let (entry, publication) = self.checkpoint_entry(clock, votes)?;
        self.offer(vec![entry], clock, publication)
            .map(|(cut, _)| cut)
    }

    fn checkpoint_entry(&self, clock: BoundedSqlInt, votes: Vec<V>) -> Result<(V, Publication)> {
        let voted = !votes.is_empty();
        let len = self.state.journal_len();
        let tip = self.state.tip_frame_digest().context("missing tip")?;
        let image = self.view.snapshot(&self.root, len)?;
        let body = V::Array(vec![
            V::Uint(len),
            tip.to_cbor(),
            image.compressed.to_cbor(),
            image.plain.to_cbor(),
            V::Uint(clock.get()),
            V::Array(votes),
        ]);
        Ok((
            V::Array(vec![V::Null, V::Uint(9), body]),
            Publication::Checkpoint { image, voted },
        ))
    }

    /// Accept canonical entries from the trusted local sequencer only. All
    /// actor, role, clock, pack and pre-frame checks still run in the kernel.
    pub fn append(&mut self, entries: Vec<V>) -> Result<Cut> {
        self.append_timed(entries).map(|(cut, _)| cut)
    }

    /// Return timings only for this request, after all acknowledgement checks.
    pub fn append_timed(&mut self, entries: Vec<V>) -> Result<(Cut, AppendTimings)> {
        let mut erasing = false;
        for entry in &entries {
            let (_, tag, _) = parse_log_entry_envelope(entry)?;
            ensure!(!matches!(tag, 0 | 1 | 9), "reserved writer operation");
            erasing |= tag == 20;
        }
        let _guard = storage::pin(&self.root, erasing)?;
        self.probe()?;
        for entry in &entries {
            self.check_drain(entry)?;
            if erasing {
                let repo = parse_log_entry_envelope(entry)?
                    .0
                    .context("missing redaction scope")?;
                storage::cache_inventory(&self.root, &self.state, &BTreeSet::from([repo]))?;
            }
        }
        let class = self.state.proposal_clock_class(&entries)?;
        let clock = ordinary_clock(self.lease.last_journal_clock_ms, wall_ms()?, class)?;
        self.uploads
            .check(&entries, self.state.cur_epoch, clock.get())?;
        self.offer(entries, clock, Publication::Ordinary)
    }

    fn check_drain(&self, entry: &V) -> Result<()> {
        ensure!(
            self.lease
                .can_acknowledge_security_narrowing(continuous_ms()?)
                || !narrows(entry)?,
            "ERR_TAKEOVER_DRAIN: retry after 11001 ms"
        );
        Ok(())
    }

    fn offer(
        &mut self,
        entries: Vec<V>,
        clock: BoundedSqlInt,
        publication: Publication,
    ) -> Result<(Cut, AppendTimings)> {
        self.lease.check_append_capacity()?;
        let raw = self.sign(&self.state, entries, clock)?;
        self.install(&raw, clock, publication)
    }

    fn sign(
        &self,
        state: &JournalReplayState,
        entries: Vec<V>,
        clock: BoundedSqlInt,
    ) -> Result<Vec<u8>> {
        let header = state
            .propose_header(self.node.clone(), clock, &entries)?
            .encode_canonical()?;
        let signer = self.providers.signer;
        let id = active_key(state, &self.node, signer)?;
        let sig = signer.sign(domains::JFRAME_SIG, &header)?;
        Ok(cbor_encode(&V::Array(vec![
            V::Bytes(header),
            id.to_cbor(),
            sig.to_cbor(),
            V::Array(entries),
        ]))?)
    }

    fn install(
        &mut self,
        raw: &[u8],
        clock: BoundedSqlInt,
        publication: Publication,
    ) -> Result<(Cut, AppendTimings)> {
        let (changes, purge_keys) =
            self.catalog
                .apply(&mut self.state, raw, self.providers.verifier)?;
        // The private state now contains the verified candidate. Fence on
        // every subsequent error, including an uncertain publication.
        let result = self.publish(&changes, raw, clock, publication, &purge_keys);
        if result.is_err() {
            self.lease.halt_fenced();
        }
        result
    }

    fn publish(
        &mut self,
        changes: &wvn_kernel::replay::FrameChanges,
        raw: &[u8],
        clock: BoundedSqlInt,
        publication: Publication,
        purge_keys: &BTreeSet<String>,
    ) -> Result<(Cut, AppendTimings)> {
        if !matches!(
            publication,
            Publication::PreverifiedClaim | Publication::Checkpoint { voted: true, .. }
        ) {
            self.next_clock()?;
        }
        let takeover = matches!(
            publication,
            Publication::Claim | Publication::PreverifiedClaim
        );
        if let Publication::Checkpoint { image, .. } = publication {
            image.publish()?;
        }
        let start = Instant::now();
        storage::commit_frame(
            &self.root,
            raw,
            self.providers.signer.verifying_key(),
            &self.state,
            self.providers.verifier,
            takeover,
        )?;
        let journal = start.elapsed();
        let (sqlite_apply, sqlite_commit) = self.view.commit(&self.state, raw, changes)?;
        let now = continuous_ms()?;
        let len = BoundedSqlInt::new(self.state.journal_len())?;
        if takeover {
            self.lease.record_takeover(
                len,
                PositiveSqlInt::new(self.state.cur_epoch)?,
                clock,
                now,
            )?;
        } else {
            self.lease.record_tip_advanced(len, clock, now)?;
        }
        self.uploads.committed(changes);
        self.last_commit_ms = now;
        if changes.redacted_from.is_some() {
            storage::finish_purges(&self.root, &self.state, purge_keys)?;
        }
        // A successful self-rotation must return the acknowledged position
        // even though the retired key can never serve another request.
        let cut = self.read(ReadFreshness::ReadCut {
            min_seen_ordinal: None,
        })?;
        if active_key(&self.state, &self.node, self.providers.signer).is_err() {
            self.lease.halt_fenced();
        }
        Ok((
            cut,
            AppendTimings {
                journal,
                sqlite_apply,
                sqlite_commit,
            },
        ))
    }
}

fn active_key(
    state: &JournalReplayState,
    node: &SegmentId,
    signer: &dyn PqcSigner,
) -> Result<Digest> {
    state
        .identity
        .active_node_keys(node.as_str())
        .into_iter()
        .find_map(|(id, key)| (&key == signer.verifying_key()).then_some(id))
        .context("no active signing key for this WriterNode")
}

fn narrows(entry: &V) -> Result<bool> {
    let (_, tag, body) = parse_log_entry_envelope(entry)?;
    match tag {
        8 | 20 => Ok(true),
        4 | 7 => {
            let command = body
                .as_array()?
                .first()
                .context("missing command")?
                .as_array()?;
            let raw = command
                .first()
                .context("missing signed payload")?
                .as_bytes()?;
            let decoded = cbor_decode(raw)?;
            let op = decoded
                .as_array()?
                .get(6)
                .context("missing op")?
                .as_array()?;
            let fields = op.get(1).context("missing op body")?.as_array()?;
            if tag == 4 {
                return Ok(!fields.get(2).context("missing old key")?.is_null());
            }
            if fields.first().context("missing grant kind")?.as_u64()? == 2 {
                return Ok(false); // SetPrimaryBranch has no grant/allow flag.
            }
            Ok(!fields
                .get(1)
                .context("missing grant")?
                .as_array()?
                .first()
                .context("missing grant flag")?
                .as_bool()?)
        }
        _ => Ok(false),
    }
}
