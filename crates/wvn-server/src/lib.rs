//! Single-log local writer. A caller owns a writer exclusively while in use.
//! No network listener, user sessions, parsing of source files or durable leases.

pub mod providers;
mod storage;
#[cfg(test)]
mod tests;
mod view;

use std::collections::BTreeSet;
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use nix::fcntl::{Flock, FlockArg};
use nix::time::{ClockId, clock_gettime};
use wvn_cas::{ZstdCodec, encode_local_nibble_segment};
use wvn_core::{
    BoundedSqlInt, CborValue as V, Digest, PositiveSqlInt, PqcSigner, PqcVerifier, SegmentId,
    bounds::{MAX_AUTONOMOUS_CLOCK_STEP_MS, WRITER_READ_LEASE_MS},
    cbor_decode, cbor_encode, domains,
};
use wvn_kernel::{
    JournalReplayState, ReadFreshness, ReadLeaseState, ReplayRequest, parse_log_entry_envelope,
};
use wvn_verify::store::{inspect_store_for_recovery, read_journal_frame, verify_store_append};

use crate::view::View;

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

pub struct Writer<'a> {
    root: PathBuf,
    node: SegmentId,
    providers: Providers<'a>,
    state: JournalReplayState,
    lease: ReadLeaseState,
    view: View,
    last_commit_ms: u64,
    _node_lock: Flock<File>,
}

fn lock_node(root: &Path, node: &SegmentId) -> Result<Flock<File>> {
    let locks = storage::directory(root, ".wvnd")?;
    let (a, b) = encode_local_nibble_segment(node);
    let lock = storage::directory(&locks, &a)?.join(b);
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .custom_flags(nix::libc::O_NOFOLLOW)
        .open(lock)?;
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
    ensure!(journal.read_dir()?.next().is_none(), "journal is not empty");
    storage::put(&journal.join("0.cbor"), raw)?;
    Ok(())
}

impl<'a> Writer<'a> {
    pub fn open(opts: Options<'_>, providers: Providers<'a>) -> Result<Self> {
        let root = opts.store;
        ensure!(
            root.symlink_metadata()?.is_dir() && root.join("journal").symlink_metadata()?.is_dir(),
            "invalid store or journal directory"
        );
        let lock = lock_node(root, &opts.node)?;
        let (report, pending) = inspect_store_for_recovery(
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
            lease,
            view,
            last_commit_ms: now,
            _node_lock: lock,
        };
        if let Some(reason) = opts.claim {
            let epoch = writer.lease.held_epoch.checked_succ()?.get();
            let clock = writer
                .lease
                .last_journal_clock_ms
                .checked_add(WRITER_READ_LEASE_MS)?;
            let body = V::Array(vec![
                V::Uint(epoch),
                V::Text(writer.node.as_str().into()),
                V::Text(reason.into()),
            ]);
            writer.offer(vec![V::Array(vec![V::Null, V::Uint(1), body])], clock, true)?;
        } else {
            writer.probe()?;
        }
        storage::finish_purges(root, &writer.state, &pending)?;
        writer.probe()?;
        Ok(writer)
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

    /// Drive at least once per five seconds from the local service loop.
    pub fn poll(&mut self) -> Result<()> {
        self.probe()?;
        if continuous_ms()?.saturating_sub(self.last_commit_ms) >= MAX_AUTONOMOUS_CLOCK_STEP_MS {
            self.checkpoint()?;
        }
        Ok(())
    }

    pub fn halted(&self) -> bool {
        self.lease.halted
    }

    fn next_clock(&self) -> Result<BoundedSqlInt> {
        let elapsed = continuous_ms()?
            .checked_sub(self.last_commit_ms)
            .context("clock regression")?;
        Ok(self
            .lease
            .last_journal_clock_ms
            .checked_add(elapsed.min(MAX_AUTONOMOUS_CLOCK_STEP_MS))?)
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

    pub fn checkpoint(&mut self) -> Result<()> {
        self.publish_checkpoint(self.next_clock()?, Vec::new())
    }

    /// Clock jumps requiring administrative votes pass through the same
    /// verified tag-9 path as ordinary hourly heartbeats.
    pub fn publish_checkpoint(&mut self, clock: BoundedSqlInt, votes: Vec<V>) -> Result<()> {
        self.probe()?;
        let len = self.state.journal_len();
        let tip = self.state.tip_frame_digest().context("missing tip")?;
        let (compressed, plain) = self.view.snapshot(&self.root, len)?;
        let body = V::Array(vec![
            V::Uint(len),
            tip.to_cbor(),
            compressed.to_cbor(),
            plain.to_cbor(),
            V::Uint(clock.get()),
            V::Array(votes),
        ]);
        self.offer(
            vec![V::Array(vec![V::Null, V::Uint(9), body])],
            clock,
            false,
        )
    }

    /// Accept canonical entries from the trusted local sequencer only. All
    /// actor, role, clock, pack and pre-frame checks still run in the kernel.
    pub fn append(&mut self, entries: Vec<V>) -> Result<()> {
        self.probe()?;
        for entry in &entries {
            let (_, tag, _) = parse_log_entry_envelope(entry)?;
            ensure!(!matches!(tag, 0 | 1 | 9), "reserved writer operation");
            self.check_drain(entry)?;
        }
        self.offer(entries, self.next_clock()?, false)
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

    fn offer(&mut self, entries: Vec<V>, clock: BoundedSqlInt, takeover: bool) -> Result<()> {
        self.lease.check_append_capacity()?;
        let header = self
            .state
            .propose_header(self.node.clone(), clock, &entries)?
            .encode_canonical()?;
        let signer = self.providers.signer;
        let id = active_key(&self.state, &self.node, signer)?;
        let sig = signer.sign(domains::JFRAME_SIG, &header)?;
        let raw = cbor_encode(&V::Array(vec![
            V::Bytes(header),
            id.to_cbor(),
            sig.to_cbor(),
            V::Array(entries),
        ]))?;
        let (next, purge_keys) = verify_store_append(
            &self.root,
            &self.state,
            &raw,
            self.providers.verifier,
            self.providers.codec,
        )?;
        // Once the conditional write is attempted any uncertain outcome must
        // stop service. Only a fresh verified scan can decide what committed.
        if let Err(error) = self.publish(next, &raw, clock, takeover, &purge_keys) {
            self.lease.halt_fenced();
            return Err(error);
        }
        Ok(())
    }

    fn publish(
        &mut self,
        next: JournalReplayState,
        raw: &[u8],
        clock: BoundedSqlInt,
        takeover: bool,
        purge_keys: &BTreeSet<String>,
    ) -> Result<()> {
        storage::commit_frame(
            &self.root,
            raw,
            &self.state,
            &next,
            self.providers.verifier,
            takeover,
        )?;
        self.view.commit(&next, raw)?;
        let now = continuous_ms()?;
        let len = BoundedSqlInt::new(next.journal_len())?;
        if takeover {
            self.lease
                .record_takeover(len, PositiveSqlInt::new(next.cur_epoch)?, clock, now)?;
        } else {
            self.lease.record_tip_advanced(len, clock, now)?;
        }
        let purge = next.redacted_log.len() > self.state.redacted_log.len();
        self.state = next;
        self.last_commit_ms = now;
        if purge {
            storage::finish_purges(&self.root, &self.state, purge_keys)?;
        }
        self.probe()?;
        if active_key(&self.state, &self.node, self.providers.signer).is_err() {
            self.lease.halt_fenced();
        }
        Ok(())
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
