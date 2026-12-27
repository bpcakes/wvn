//! Disposable, parser-free WAL projection. The signed journal remains the
//! authority even when a snapshot is present. Never persist process leases.

use std::fs::File;
use std::io::{self, Read, Seek, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use rusqlite::{Connection, Transaction, params};
use tempfile::TempDir;
use wvn_cas::local::StagedFile;
use wvn_core::{Digest, DigestHasher, HashAlg, cbor_encode};
use wvn_kernel::{
    JournalReplayState, ReplayCheckpoint, SignedJournalFrame, parse_log_entry_envelope,
};
use wvn_verify::store::read_journal_frame;

use crate::storage::directory;

// An oversized or incompatible cache gets a cold rebuild. Never allocate a
// buffer or consume unbounded disk space based on a compressed size header.
const MAX_SNAPSHOT_BYTES: u64 = 8 << 30;
const SCHEMA: &str = "
PRAGMA user_version=1;
CREATE TABLE cursor(singleton INTEGER PRIMARY KEY CHECK(singleton=1),
  applied_log_len INTEGER NOT NULL, tip BLOB NOT NULL, writer_epoch INTEGER NOT NULL,
  owner TEXT NOT NULL, clock_ms INTEGER NOT NULL, storage_epoch INTEGER NOT NULL) STRICT;
CREATE TABLE frames(ordinal INTEGER PRIMARY KEY, digest BLOB NOT NULL, header BLOB NOT NULL) STRICT;
CREATE TABLE entries(ordinal INTEGER NOT NULL REFERENCES frames, slot INTEGER NOT NULL,
  repo TEXT, tag INTEGER NOT NULL, envelope BLOB NOT NULL, PRIMARY KEY(ordinal,slot)) STRICT;
CREATE TABLE requests(scope TEXT NOT NULL, actor TEXT NOT NULL, idem TEXT NOT NULL,
  req_hash BLOB NOT NULL, ordinal INTEGER NOT NULL, slot INTEGER NOT NULL, issued INTEGER,
  PRIMARY KEY(scope,actor,idem), FOREIGN KEY(ordinal,slot) REFERENCES entries) STRICT;
CREATE TABLE packs(key TEXT PRIMARY KEY, meta BLOB NOT NULL) STRICT;
CREATE TABLE branches(repo TEXT NOT NULL, branch TEXT NOT NULL, revision BLOB NOT NULL,
  PRIMARY KEY(repo,branch)) STRICT;
CREATE TABLE redacted(repo TEXT NOT NULL, digest BLOB NOT NULL, ordinal INTEGER NOT NULL,
  PRIMARY KEY(repo,digest)) STRICT;
";

pub(crate) struct View {
    db: Connection,
    scratch: TempDir,
    pub restored_len: u64,
}

fn hash(reader: &mut File, alg: HashAlg) -> Result<Digest> {
    reader.rewind()?;
    ensure!(
        reader.metadata()?.len() <= MAX_SNAPSHOT_BYTES,
        "checkpoint too large"
    );
    let mut hasher = DigestHasher::new(alg);
    let mut block = [0; 65536];
    loop {
        let n = reader.read(&mut block)?;
        if n == 0 {
            break;
        }
        hasher.update(&block[..n]);
    }
    reader.rewind()?;
    Ok(hasher.finalize())
}

fn private_scratch() -> io::Result<TempDir> {
    tempfile::Builder::new()
        .prefix("wvnd-")
        .permissions(std::fs::Permissions::from_mode(0o700))
        .tempdir()
}

fn database(path: &Path) -> Result<Connection> {
    let db = Connection::open(path)?;
    db.execute_batch(
        "PRAGMA trusted_schema=OFF; PRAGMA foreign_keys=ON;
        PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA fullfsync=ON;",
    )?;
    Ok(db)
}

impl View {
    fn blank() -> Result<Self> {
        let scratch = private_scratch()?;
        let db = database(&scratch.path().join("view.db"))?;
        db.execute_batch(SCHEMA)?;
        Ok(Self {
            db,
            scratch,
            restored_len: 0,
        })
    }

    fn from_checkpoint(root: &Path, len: u64, cp: &ReplayCheckpoint) -> Result<Self> {
        let scratch = private_scratch()?;
        let path = root.join("checkpoints").join(format!("{len}.db.zst"));
        ensure!(
            path.symlink_metadata()?.is_file(),
            "not a regular checkpoint"
        );
        let mut src = File::open(path)?;
        ensure!(
            hash(&mut src, cp.compressed_digest.alg())? == cp.compressed_digest,
            "compressed checkpoint digest mismatch"
        );
        let dst = scratch.path().join("view.db");
        let mut file = File::options()
            .create_new(true)
            .read(true)
            .write(true)
            .open(&dst)?;
        let mut decoder = zstd::Decoder::new(src)?;
        decoder.window_log_max(27)?;
        let bytes = io::copy(&mut decoder.take(MAX_SNAPSHOT_BYTES + 1), &mut file)?;
        ensure!(
            bytes <= MAX_SNAPSHOT_BYTES
                && hash(&mut file, cp.uncompressed_digest.alg())? == cp.uncompressed_digest,
            "uncompressed checkpoint digest mismatch"
        );
        drop(file);
        let db = database(&dst)?;
        let version: u64 = db.query_row("PRAGMA user_version", [], |r| r.get(0))?;
        let check: String = db.query_row("PRAGMA quick_check", [], |r| r.get(0))?;
        ensure!(
            version == 1 && check == "ok",
            "unsupported or corrupt checkpoint"
        );
        let (covered, tip): (u64, Vec<u8>) = db.query_row(
            "SELECT applied_log_len, tip FROM cursor WHERE singleton=1",
            [],
            |row| Ok((row.get(0)?, row.get(1)?)),
        )?;
        ensure!(
            len == covered && tip == cp.tip_frame_digest.bytes(),
            "checkpoint cut mismatch"
        );
        let tip_row: Vec<u8> = db.query_row(
            "SELECT digest FROM frames WHERE ordinal=?1",
            [len - 1],
            |row| row.get(0),
        )?;
        ensure!(tip_row == tip, "checkpoint tip row mismatch");
        Ok(Self {
            db,
            scratch,
            restored_len: len,
        })
    }

    /// The kernel has independently checked the entire log and its checkpoint
    /// catalog. Hydrate only a committed image at that exact signed cut.
    pub fn recover(root: &Path, state: &JournalReplayState, rebuild: bool) -> Result<Self> {
        if !rebuild {
            let last_redaction = state
                .redacted_log
                .last()
                .map(|r| r.redacted_at_ordinal.get());
            for (&len, cp) in state.checkpoints_catalog.iter().rev() {
                if last_redaction.is_some_and(|ordinal| len <= ordinal) {
                    break;
                }
                if let Ok(mut view) = Self::from_checkpoint(root, len, cp) {
                    if view.fold(root, state).is_ok() {
                        return Ok(view);
                    }
                }
            }
        }
        let mut view = Self::blank()?;
        view.fold(root, state)?;
        Ok(view)
    }

    fn fold(&mut self, root: &Path, state: &JournalReplayState) -> Result<()> {
        let tx = self.db.transaction()?;
        for ord in self.restored_len..state.journal_len() {
            insert_frame(&tx, state, ord, &read_journal_frame(root, ord)?)?;
        }
        write_projection(&tx, state)?;
        tx.commit()?;
        Ok(())
    }

    pub fn commit(&mut self, state: &JournalReplayState, raw: &[u8]) -> Result<()> {
        let tx = self.db.transaction()?;
        let cursor: u64 = tx.query_row("SELECT applied_log_len FROM cursor", [], |r| r.get(0))?;
        ensure!(cursor + 1 == state.journal_len(), "stale view cursor");
        insert_frame(&tx, state, cursor, raw)?;
        write_projection(&tx, state)?;
        tx.commit()?;
        Ok(())
    }

    pub fn cut(&self) -> Result<(u64, Vec<u8>)> {
        Ok(self.db.query_row(
            "SELECT applied_log_len, tip FROM cursor WHERE singleton=1",
            [],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )?)
    }

    #[cfg(test)]
    pub fn interrupt_cursor_commit(&self) -> Result<()> {
        self.db.execute_batch(
            "CREATE TEMP TRIGGER interrupt_cursor BEFORE INSERT ON cursor
             BEGIN SELECT RAISE(ABORT, 'simulated cursor failure'); END;",
        )?;
        Ok(())
    }

    pub fn snapshot(&self, root: &Path, len: u64) -> Result<(Digest, Digest)> {
        let backup = tempfile::NamedTempFile::new_in(self.scratch.path())?;
        self.db.backup("main", backup.path(), None)?;
        let mut raw = File::open(backup.path())?;
        let plain = hash(&mut raw, HashAlg::Blake3_256)?;
        let path = directory(root, "checkpoints")?.join(format!("{len}.db.zst"));
        let mut staged = StagedFile::new(&path)?;
        zstd::stream::copy_encode(&mut raw, staged.file(), 3)?;
        staged.file().flush()?;
        let compressed = hash(staged.file(), HashAlg::Blake3_256)?;
        if let Err(e) = staged.publish() {
            if e.kind() != io::ErrorKind::AlreadyExists {
                return Err(e.into());
            }
            ensure!(
                path.symlink_metadata()?.is_file()
                    && hash(&mut File::open(path)?, compressed.alg())? == compressed,
                "different checkpoint already exists for cut {len}"
            );
        }
        Ok((compressed, plain))
    }
}

fn insert_frame(
    tx: &Transaction<'_>,
    state: &JournalReplayState,
    ordinal: u64,
    raw: &[u8],
) -> Result<()> {
    let frame = SignedJournalFrame::decode_on_disk(raw)?;
    let digest = frame.frame_digest();
    ensure!(
        frame.header.ordinal.get() == ordinal
            && state.frame_digests.get(ordinal as usize) == Some(&digest),
        "journal changed during view fold"
    );
    frame.verify_entries_root(&state.repo_seeds)?;
    tx.execute(
        "INSERT INTO frames VALUES (?1,?2,?3)",
        params![ordinal, digest.bytes(), frame.header_cbor],
    )?;
    for (slot, entry) in frame.entries.iter().enumerate() {
        let (repo, tag, _) = parse_log_entry_envelope(entry)?;
        tx.execute(
            "INSERT INTO entries VALUES (?1,?2,?3,?4,?5)",
            params![ordinal, slot, repo, tag, cbor_encode(entry)?],
        )?;
    }
    Ok(())
}

fn write_projection(tx: &Transaction<'_>, state: &JournalReplayState) -> Result<()> {
    // All indexes are derived from verified state. In particular a cache
    // cannot grant roles, add a pack or invent a request result.
    tx.execute_batch(
        "DELETE FROM requests; DELETE FROM packs;
        DELETE FROM branches; DELETE FROM redacted;",
    )?;
    for ((scope, actor, idem), req) in &state.idem_table {
        tx.execute(
            "INSERT INTO requests VALUES (?1,?2,?3,?4,?5,?6,?7)",
            params![
                scope.as_deref().unwrap_or(""),
                actor,
                idem,
                req.req_hash.bytes(),
                req.position.ordinal,
                req.position.slot,
                req.issued_sequence
            ],
        )?;
    }
    for pack in state.active_packs.values().flat_map(|repo| repo.values()) {
        tx.execute(
            "INSERT INTO packs VALUES (?1,?2)",
            params![pack.physical_key, cbor_encode(&pack.to_cbor())?],
        )?;
    }
    for ((repo, branch), tip) in &state.branch_tips {
        tx.execute(
            "INSERT INTO branches VALUES (?1,?2,?3)",
            params![repo, branch, tip.bytes()],
        )?;
    }
    for item in &state.redacted_log {
        tx.execute(
            "INSERT OR IGNORE INTO redacted VALUES (?1,?2,?3)",
            params![
                item.repo_id.as_str(),
                item.digest.bytes(),
                item.redacted_at_ordinal.get()
            ],
        )?;
    }
    let tip = state.tip_frame_digest().context("missing verified tip")?;
    let owner = state
        .epoch_owner
        .get(&state.cur_epoch)
        .context("missing owner")?;
    let clock = state
        .clock
        .as_ref()
        .context("missing clock")?
        .prev_clock_ms
        .get();
    tx.execute(
        "INSERT OR REPLACE INTO cursor VALUES(1,?1,?2,?3,?4,?5,?6)",
        params![
            state.journal_len(),
            tip.bytes(),
            state.cur_epoch,
            owner,
            clock,
            state.storage_epoch.get()
        ],
    )?;
    Ok(())
}
