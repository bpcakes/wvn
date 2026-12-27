//! Writer-owned local pack publication. Each successful PUT creates one
//! ephemeral reservation. A frame can consume several across repositories.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use wvn_cas::{
    CatalogedPackMeta, MAX_PACK_TOTAL_BYTES, PackFooter, PackKind, WVNPACK_FOOTER_LEN,
    encode_local_nibble_segment, local::StagedFile, parse_pack_physical_key_any_digest,
    verify_pack_seek_streaming,
};
use wvn_core::{
    BoundedSqlInt, CborValue as V, Digest, HashAlg, SegmentId, bounds::ORPHAN_MIN_AGE_MS,
    cbor_encode, decode_fixed_ulid, encode_fixed_ulid, hex_encode,
};
use wvn_kernel::{JournalReplayState, parse_log_entry_envelope};
use wvn_verify::store::discover_pack_files;

use crate::{Writer, continuous_ms, storage, wall_ms};

const SESSION_MS: u64 = 30 * 60_000;
const PUT_MS: u64 = 5 * 60_000;
pub(super) const DRAIN_MS: u64 = 10 * 60_000;

struct Reservation {
    epoch: u64,
    start: u64,
    created: u64,
    expires: u64,
}

impl Reservation {
    fn live(&self, epoch: u64, now: u64, wall: u64, clock: u64) -> bool {
        self.epoch == epoch
            && now
                .checked_sub(self.start)
                .is_some_and(|age| age < SESSION_MS)
            && (self.created..self.expires).contains(&wall)
            && clock < self.expires
    }
}

pub(super) struct Uploads {
    pending: BTreeMap<String, Reservation>,
    high_water: Option<u64>,
    // Restart loses the session table, so fence the entire disk then.
    // Within this epoch every PUT has a unique, never-reused physical key.
    started: u64,
    draining: BTreeMap<String, u64>,
    last_scan: Option<u64>,
}

impl Uploads {
    pub fn new(now: u64) -> Self {
        Self {
            pending: BTreeMap::new(),
            high_water: None,
            started: now,
            draining: BTreeMap::new(),
            last_scan: None,
        }
    }

    fn expire(&mut self, epoch: u64, now: u64, wall: u64, clock: u64) {
        self.draining
            .retain(|_, start| now.saturating_sub(*start) < DRAIN_MS);
        self.pending.retain(|key, reservation| {
            let live = reservation.live(epoch, now, wall, clock);
            if !live {
                self.draining.insert(key.clone(), now);
            }
            live
        });
    }

    fn abort(&mut self, key: &str, now: u64) -> Result<()> {
        let (key, _) = self
            .pending
            .remove_entry(key)
            .context("no pending upload")?;
        self.draining.insert(key, now);
        Ok(())
    }

    pub fn check(&self, entries: &[V], epoch: u64, clock: u64) -> Result<()> {
        let now = continuous_ms()?;
        let wall = wall_ms()?;
        for entry in entries {
            let (_, tag, body) = parse_log_entry_envelope(entry)?;
            let index = match tag {
                10 => 7,
                14 => 5,
                20 => 1,
                21 => 4,
                _ => continue,
            };
            for value in body
                .as_array()?
                .get(index)
                .context("missing added packs")?
                .as_array()?
            {
                let key = value
                    .as_array()?
                    .first()
                    .context("missing pack key")?
                    .as_text()?;
                ensure!(
                    self.pending
                        .get(key)
                        .is_some_and(|r| r.live(epoch, now, wall, clock)),
                    "ERR_UPLOAD_SESSION_REQUIRED: upload {key} with this writer"
                );
            }
        }
        Ok(())
    }

    pub fn committed(&mut self, changes: &wvn_kernel::replay::FrameChanges) {
        for (_, key) in &changes.packs {
            self.pending.remove(key);
        }
    }

    fn drained(&self, now: u64) -> bool {
        now.saturating_sub(self.started) >= DRAIN_MS
    }

    pub fn due(&self, now: u64) -> bool {
        self.drained(now)
            && self
                .last_scan
                .is_none_or(|t| now.saturating_sub(t) >= DRAIN_MS)
    }
}

struct PackName {
    repo: SegmentId,
    kind: PackKind,
    id: String,
    epoch: u64,
    seq: u64,
    digest: [u8; 32],
}

fn pack_name(key: &str) -> Result<PackName> {
    let parts: Vec<_> = key.split('/').collect();
    let ["packs", repo, dir, _] = parts.as_slice() else {
        bail!("invalid pack key")
    };
    let repo = SegmentId::parse(*repo)?;
    let kind = match *dir {
        "trees" => PackKind::TreePack,
        "data" => PackKind::DataPack,
        _ => bail!("invalid pack kind"),
    };
    let (digest, id, epoch, seq) = parse_pack_physical_key_any_digest(key, repo.as_str(), kind)?;
    Ok(PackName {
        repo,
        kind,
        id,
        epoch,
        seq,
        digest,
    })
}

fn persist_sequence(root: &Path, epoch: u64, seq: u64) -> Result<()> {
    let dir = storage::directory(&storage::directory(root, ".wvnd")?, "pack-sequences")?;
    let mut next = tempfile::NamedTempFile::new_in(&dir)?;
    next.write_all(&cbor_encode(&V::Uint(seq))?)?;
    next.as_file().sync_all()?;
    next.persist(dir.join(epoch.to_string()))?;
    File::open(dir)?.sync_all()?;
    Ok(())
}

// The sequence applies across repositories. Include pre-existing signed
// retirements and abandoned PUTs when adopting a store for the first time.
fn recover_sequence(root: &Path, state: &JournalReplayState) -> Result<u64> {
    let epoch = state.cur_epoch;
    let dir = storage::directory(&storage::directory(root, ".wvnd")?, "pack-sequences")?;
    let path = dir.join(epoch.to_string());
    let saved = match path.symlink_metadata() {
        Ok(_) => storage::read_record(&path)?.as_u64()?,
        Err(e) if e.kind() == io::ErrorKind::NotFound => 0,
        Err(e) => return Err(e.into()),
    };
    let mut max = saved;
    for id in &state.seen_pack_ulids {
        let (ep, seq) = decode_fixed_ulid(id)?;
        if ep == epoch {
            max = max.max(seq);
        }
    }
    for key in discover_pack_files(root)?.keys() {
        let name = pack_name(key)?;
        if name.epoch == epoch {
            max = max.max(name.seq);
        }
    }
    if max > saved {
        persist_sequence(root, epoch, max)?;
    }
    Ok(max)
}

impl Writer<'_> {
    fn sequence(&mut self) -> Result<u64> {
        if let Some(seq) = self.uploads.high_water {
            return Ok(seq);
        }
        let seq = recover_sequence(&self.root, &self.state)?;
        self.uploads.high_water = Some(seq);
        Ok(seq)
    }

    /// The caller supplies a complete WVNPACK1 file. The writer owns the
    /// physical name. Full member and dictionary checks run at registration.
    pub fn upload(&mut self, repo: SegmentId, mut source: File) -> Result<CatalogedPackMeta> {
        let _guard = storage::pin(&self.root, true)?;
        self.probe()?;
        self.lease.check_append_capacity()?;
        let clock = self.next_clock()?.get();
        let size = source.metadata()?;
        ensure!(
            size.is_file() && size.len() <= MAX_PACK_TOTAL_BYTES,
            "invalid pack file"
        );
        let mut bytes = [0; WVNPACK_FOOTER_LEN];
        source.seek(SeekFrom::End(-(WVNPACK_FOOTER_LEN as i64)))?;
        source.read_exact(&mut bytes)?;
        source.rewind()?;
        let footer = PackFooter::parse(&bytes)?;
        ensure!(
            self.state.repo_hash_algs.get(repo.as_str()) == Some(&footer.hash_alg),
            "unknown repository or pack algorithm mismatch"
        );
        let epoch = self.state.cur_epoch;
        let seq = self
            .sequence()?
            .checked_add(1)
            .context("pack sequence exhausted")?;
        self.uploads.high_water = Some(seq);
        persist_sequence(&self.root, epoch, seq)?;
        let id = encode_fixed_ulid(epoch, seq)?;
        let kind = footer.pack_kind;
        let name = format!(
            "{}-{id}{}",
            hex_encode(&footer.pack_blake3_32),
            kind.extension()
        );
        let key = format!("packs/{}/{}/{name}", repo.as_str(), kind.subdir());
        let (hi, lo) = encode_local_nibble_segment(&repo);
        let mut dir = self.root.clone();
        for part in ["packs", &hi, &lo, kind.subdir()] {
            dir = storage::directory(&dir, part)?;
        }
        let start = continuous_ms()?;
        let created = wall_ms()?;
        let expires = BoundedSqlInt::new(created)?.checked_add(SESSION_MS)?.get();
        ensure!(clock < expires, "journal clock ahead of upload expiry");
        self.uploads.pending.insert(
            key.clone(),
            Reservation {
                epoch,
                start,
                created,
                expires,
            },
        );
        let result = (|| {
            let mut staged = StagedFile::new(&dir.join(name))?;
            let copied = io::copy(&mut source.take(size.len() + 1), staged.file())?;
            ensure!(copied == size.len(), "upload changed length");
            let (verified, widx_digest, members) = verify_pack_seek_streaming(staged.file())?;
            ensure!(verified == footer, "upload changed footer");
            if let Some(erased) = self.state.live_redacted_by_repo.get(repo.as_str()) {
                ensure!(
                    !members.iter().any(|e| erased.contains(&e.member_id)),
                    "ERR_REDACTED_CONTENT_REINTRODUCED"
                );
            }
            let check_time = || -> Result<()> {
                let now = continuous_ms()?;
                ensure!(
                    now.checked_sub(start)
                        .is_some_and(|elapsed| elapsed < PUT_MS)
                        && self.uploads.pending[&key].live(epoch, now, wall_ms()?, clock),
                    "ERR_PACK_PUT_TIMEOUT"
                );
                Ok(())
            };
            check_time()?;
            staged.publish()?;
            check_time()?;
            Ok(CatalogedPackMeta {
                physical_key: key.clone(),
                repo_id: repo,
                pack_kind: kind,
                pack_digest: Digest::new(HashAlg::Blake3_256, footer.pack_blake3_32.to_vec())?,
                widx_digest,
                hash_alg: footer.hash_alg,
                pack_size_bytes: copied,
                entry_count: footer.entry_count,
                index_offset: footer.index_offset,
                index_len: footer.index_len,
            })
        })();
        if result.is_err() {
            self.abort_upload(&key)?;
        }
        result
    }

    pub fn abort_upload(&mut self, key: &str) -> Result<()> {
        self.uploads.abort(key, continuous_ms()?)
    }

    /// One local sweeper, serialized with all offers, PUTs and reader pins.
    /// The drain also covers an interrupted PUT from the previous process.
    pub fn reap_orphans(&mut self) -> Result<usize> {
        let _guard = storage::pin(&self.root, true)?;
        self.probe()?;
        self.reap_at(continuous_ms()?)
    }

    pub(super) fn reap_at(&mut self, now: u64) -> Result<usize> {
        let wall = wall_ms()?;
        let clock = self.lease.last_journal_clock_ms.get();
        self.uploads.expire(self.state.cur_epoch, now, wall, clock);
        let marker = self.root.join(".wvnd/reaping.cbor");
        let drained = self.uploads.drained(now);
        let interrupted = if marker.try_exists()? {
            Some(storage::read_record(&marker)?.as_text()?.to_owned())
        } else if !drained {
            return Ok(0);
        } else {
            None
        };
        let disk = discover_pack_files(&self.root)?;
        // A missing file can receive its terminal observation on restart.
        // A surviving file must wait for the full drain even with an intent.
        if !drained && interrupted.as_ref().is_some_and(|k| disk.contains_key(k)) {
            return Ok(0);
        }
        if drained {
            self.sequence()?; // Preserve sequence numbers before unlinking abandoned PUTs.
        }
        let mut deleted = 0;
        for key in interrupted.iter().chain(
            disk.keys()
                .filter(|k| drained && Some(*k) != interrupted.as_ref()),
        ) {
            let resuming = Some(key) == interrupted.as_ref();
            let name = pack_name(key)?;
            if self.state.seen_pack_ulids.contains(&name.id)
                || self
                    .state
                    .active_packs
                    .get(name.repo.as_str())
                    .is_some_and(|packs| packs.contains_key(key))
                || self.uploads.pending.contains_key(key)
                || self.uploads.draining.contains_key(key)
                || name.epoch > self.state.cur_epoch
            {
                ensure!(!resuming, "orphan intent conflicts with a live pack");
                continue;
            }
            let path = disk.get(key);
            if let Some(path) = path {
                let modified = storage::observed_ms(path)?;
                if wall.min(clock).saturating_sub(modified) <= ORPHAN_MIN_AGE_MS {
                    if resuming {
                        return Ok(0);
                    }
                    continue;
                }
                let (footer, _, _) = verify_pack_seek_streaming(File::open(path)?)?;
                ensure!(
                    footer.pack_kind == name.kind && footer.pack_blake3_32 == name.digest,
                    "orphan disagrees with physical key"
                );
            }
            self.probe()?;
            if !resuming {
                storage::put(&marker, &cbor_encode(&V::Text(key.clone()))?)?;
            }
            storage::finish_pack_delete(
                &self.root,
                &name.repo,
                name.kind,
                key,
                &name.id,
                path.map(|p| p.as_path()),
                clock,
            )?;
            fs::remove_file(&marker)?;
            File::open(self.root.join(".wvnd"))?.sync_all()?;
            deleted += usize::from(path.is_some());
        }
        if drained {
            self.uploads.last_scan = Some(now);
        }
        Ok(deleted)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unrelated_aborts_and_expirations_do_not_extend_an_older_drain() -> Result<()> {
        let mut uploads = Uploads::new(0);
        let reservation = || Reservation {
            epoch: 1,
            start: 0,
            created: 0,
            expires: SESSION_MS,
        };
        uploads.pending.insert("old".into(), reservation());
        uploads.abort("old", 0)?;
        uploads.pending.insert("new".into(), reservation());
        uploads.abort("new", DRAIN_MS - 1)?;
        uploads.pending.insert("expired".into(), reservation());
        assert!(!uploads.due(DRAIN_MS - 1));
        assert!(uploads.due(DRAIN_MS));
        uploads.expire(1, DRAIN_MS, 0, SESSION_MS);
        assert!(uploads.pending.is_empty());
        assert!(!uploads.draining.contains_key("old"));
        assert!(uploads.draining.contains_key("new"));
        assert!(uploads.draining.contains_key("expired"));
        uploads.expire(1, 2 * DRAIN_MS - 1, 0, SESSION_MS);
        assert!(!uploads.draining.contains_key("new"));
        assert!(uploads.draining.contains_key("expired"));
        uploads.expire(1, 2 * DRAIN_MS, 0, SESSION_MS);
        assert!(uploads.draining.is_empty());
        Ok(())
    }

    #[test]
    fn expiry_is_exclusive_on_both_clocks_and_epoch_bound() {
        let r = Reservation {
            epoch: 5,
            start: 17,
            created: 43,
            expires: 43 + SESSION_MS,
        };
        assert!(r.live(5, 17, 43, r.expires - 1));
        assert!(!r.live(6, 17, 43, 43));
        assert!(!r.live(5, 16, 43, 43));
        assert!(!r.live(5, 17, 42, 43));
        assert!(!r.live(5, 17 + SESSION_MS, 43, 43));
        assert!(!r.live(5, 17, 43, r.expires));
        assert!(!r.live(5, 17, r.expires, 43));
    }
}
