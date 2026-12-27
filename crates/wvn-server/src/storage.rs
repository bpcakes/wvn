//! Single-filesystem conditional publication and recovery of signed retirements.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::UNIX_EPOCH;

use anyhow::{Context, Result, bail, ensure};
use wvn_cas::{
    decode_local_nibble_segment, encode_local_nibble_segment, local::StagedFile,
    parse_pack_physical_key_any_digest,
};
use wvn_core::{
    BoundedSqlInt, CborValue as V, SlashId, blake3_hash, cbor_decode, cbor_encode,
    encode_fixed_ulid, hex_encode,
};
use wvn_kernel::{JournalReplayState, SignedJournalFrame};
use wvn_verify::store::{discover_pack_files, read_journal_frame};

pub fn directory(parent: &Path, name: &str) -> Result<PathBuf> {
    let path = parent.join(name);
    match fs::create_dir(&path) {
        Ok(()) => File::open(parent)?.sync_all()?,
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e.into()),
    }
    ensure!(
        path.symlink_metadata()?.is_dir(),
        "expected a local directory at {path:?}"
    );
    Ok(path)
}

pub fn put(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut staged = StagedFile::new(path)?;
    staged.file().write_all(bytes)?;
    staged.publish()
}

/// AlreadyExists can be a retry or a lost race. Validate the winning bytes
/// independently, including the body, even if the two headers hash equally.
pub fn commit_frame(
    root: &Path,
    proposed: &[u8],
    prior: &JournalReplayState,
    candidate: &JournalReplayState,
    verifier: &dyn wvn_core::PqcVerifier,
    takeover: bool,
) -> Result<()> {
    let ordinal = prior.journal_len();
    let journal = root.join("journal");
    let path = journal.join(format!("{ordinal}.cbor"));
    match put(&path, proposed) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            let raw = read_journal_frame(root, ordinal)?;
            let winner = SignedJournalFrame::decode_on_disk(&raw)?;
            if Some(&winner.frame_digest()) != candidate.tip_frame_digest() {
                if takeover {
                    bail!("ERR_TAKEOVER_LOST: remain passive and rescan");
                }
                bail!("ERR_WRITER_FENCED: another frame won at ordinal {ordinal}");
            }
            // The signature can be randomized, the signed root cannot.
            let mut check = prior.clone();
            check.apply_on_disk_frame(&raw, verifier)?;
            File::open(journal)?.sync_all()?;
            Ok(())
        }
        Err(e) => Err(e.into()),
    }
}

fn read_record(path: &Path) -> Result<V> {
    let meta = path.symlink_metadata()?;
    ensure!(
        meta.is_file() && meta.len() <= 4096,
        "invalid local delete record"
    );
    let mut bytes = Vec::new();
    File::open(path)?.take(4097).read_to_end(&mut bytes)?;
    ensure!(bytes.len() <= 4096, "oversized delete record");
    Ok(cbor_decode(&bytes)?)
}

fn check_record(path: &Path, target: &V, attempt: &V, done: bool) -> Result<u64> {
    let record = read_record(path)?;
    let [V::Uint(1), actual, id, V::Uint(n), V::Uint(clock)] = record.as_array()? else {
        bail!("invalid delete record at {path:?}")
    };
    BoundedSqlInt::new(*clock)?;
    BoundedSqlInt::new(*n)?;
    ensure!(
        target == actual && id == attempt && (!done || *n <= 1),
        "delete record disagrees with signed retirement"
    );
    Ok(*n)
}

// Check every component, including existing ancestors of an absent file.
// The local provider owns these directories and never follows symlinks.
fn existing(root: &Path, parts: &[&str]) -> Result<Option<PathBuf>> {
    let mut path = root.to_path_buf();
    for part in parts {
        path.push(part);
        match path.symlink_metadata() {
            Ok(meta) => ensure!(meta.is_dir(), "expected directory at {path:?}"),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        }
    }
    Ok(Some(path))
}

fn observed_ms(file: &Path) -> Result<u64> {
    let meta = file.symlink_metadata()?;
    ensure!(meta.is_file(), "invalid purge object");
    let ms = u64::try_from(meta.modified()?.duration_since(UNIX_EPOCH)?.as_millis())?;
    Ok(BoundedSqlInt::new(ms)?.get())
}

// All paths come from a fresh inventory. A stored intent cannot supply a
// filesystem path. A crash between unlink and done needs no surviving bytes.
fn finish_delete(
    root: &Path,
    parts: &[&str],
    attempt: &str,
    target: V,
    file: Option<&Path>,
    clock: u64,
) -> Result<()> {
    let mut dir = root.to_path_buf();
    if file.is_none() && existing(root, parts)?.is_none() {
        return Ok(());
    }
    for part in parts {
        dir = directory(&dir, part)?;
    }
    let intent = dir.join(format!("{attempt}.intent.cbor"));
    let done = dir.join(format!("{attempt}.done.cbor"));
    let id = V::Text(attempt.to_owned());
    if done.try_exists()? {
        check_record(&intent, &target, &id, false)?;
        check_record(&done, &target, &id, true)?;
        ensure!(file.is_none(), "purged object reappeared after deletion");
        return Ok(());
    }
    let observed = file.map(observed_ms).transpose()?;
    if intent.try_exists()? {
        let prior = check_record(&intent, &target, &id, false)?;
        ensure!(
            observed.is_none_or(|ms| ms == prior),
            "purge target changed after intent"
        );
    } else {
        let Some(ms) = observed else { return Ok(()) };
        let record = V::Array(vec![
            V::Uint(1),
            target.clone(),
            id.clone(),
            V::Uint(ms),
            V::Uint(clock),
        ]);
        put(&intent, &cbor_encode(&record)?)?;
    }
    let outcome = if let Some(path) = file {
        fs::remove_file(path)?;
        File::open(path.parent().context("purge parent")?)?.sync_all()?;
        0
    } else {
        1
    };
    let record = V::Array(vec![
        V::Uint(1),
        target,
        id,
        V::Uint(outcome),
        V::Uint(clock),
    ]);
    put(&done, &cbor_encode(&record)?)?;
    Ok(())
}

fn purge_checkpoints(root: &Path, ordinal: u64, clock: u64) -> Result<()> {
    let mut cuts = BTreeMap::new();
    if let Some(dir) = existing(root, &["checkpoints"])? {
        for entry in dir.read_dir()? {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_str().context("non-UTF8 checkpoint name")?;
            let Some(prefix) = name.strip_suffix(".db.zst") else {
                continue;
            };
            let len = prefix.parse::<u64>()?;
            ensure!(
                len > 0 && len.to_string() == prefix,
                "noncanonical checkpoint"
            );
            if len <= ordinal {
                cuts.insert(len, Some(entry.path()));
            }
        }
    }
    // A previous attempt may already have removed the image.
    let scope = ["authority", "deletes", "checkpoint", "global"];
    if let Some(dir) = existing(root, &scope)? {
        for item in dir.read_dir()? {
            let item = item?;
            let name = item.file_name();
            let len = name
                .to_str()
                .context("invalid checkpoint receipt")?
                .parse::<u64>()?;
            ensure!(
                len > 0 && len <= ordinal && name == len.to_string().as_str(),
                "delete outside redacted checkpoint range"
            );
            cuts.entry(len).or_insert(None);
        }
    }
    for (len, file) in cuts {
        let target = V::Array(vec![
            V::Uint(1),
            V::Array(vec![
                V::Uint(len),
                V::Text(format!("checkpoints/{len}.db.zst")),
            ]),
        ]);
        finish_delete(
            root,
            &[
                "authority",
                "deletes",
                "checkpoint",
                "global",
                &len.to_string(),
            ],
            &encode_fixed_ulid(len, 1)?,
            target,
            file.as_deref(),
            clock,
        )?;
    }
    Ok(())
}

fn cache_key(parts: &[&str], encoded: bool) -> Result<SlashId> {
    if !encoded {
        return Ok(SlashId::parse(parts.join("/"))?);
    }
    let mut names = Vec::new();
    let mut pairs = parts.chunks_exact(2);
    for pair in &mut pairs {
        names.push(
            decode_local_nibble_segment(pair[0], pair[1])?
                .as_str()
                .to_owned(),
        );
    }
    if let [leaf] = pairs.remainder() {
        names.push((*leaf).to_owned());
    }
    Ok(SlashId::parse(names.join("/"))?)
}

// As with packs, an exported logical directory and a nibble-encoded local
// directory are both supported. Never guess a scope on an ambiguous path.
fn cache_inventory(
    root: &Path,
    state: &JournalReplayState,
) -> Result<BTreeMap<String, BTreeMap<String, PathBuf>>> {
    let mut files: BTreeMap<String, BTreeMap<String, PathBuf>> = BTreeMap::new();
    let Some(base) = existing(root, &["cache"])? else {
        return Ok(files);
    };
    let mut stack = vec![base.clone()];
    while let Some(dir) = stack.pop() {
        for entry in dir.read_dir()? {
            let item = entry?;
            let path = item.path();
            let kind = item.file_type()?;
            if kind.is_dir() {
                stack.push(path);
                continue;
            }
            ensure!(kind.is_file(), "invalid cache object");
            let rel = path
                .strip_prefix(&base)?
                .to_str()
                .context("non-UTF8 cache path")?;
            let parts: Vec<_> = rel.split('/').collect();
            ensure!(parts.len() >= 2, "missing cache key");
            let mapped = decode_local_nibble_segment(parts[0], parts[1])
                .ok()
                .filter(|s| state.repos.contains(s.as_str()));
            let (repo, suffix) = if let Some(id) = &mapped {
                ensure!(!state.repos.contains(parts[0]), "ambiguous cache scope");
                (id.as_str(), &parts[2..])
            } else {
                (parts[0], &parts[1..])
            };
            if !state.live_redacted_by_repo.contains_key(repo) {
                continue;
            }
            let key = cache_key(suffix, mapped.is_some())?;
            let prior = files
                .entry(repo.to_owned())
                .or_default()
                .insert(key.as_str().to_owned(), path);
            ensure!(prior.is_none(), "duplicate cache object");
        }
    }
    Ok(files)
}

fn purge_cache(root: &Path, state: &JournalReplayState, clock: u64) -> Result<()> {
    let mut files = cache_inventory(root, state)?;
    let mut cuts = BTreeMap::new();
    for erased in &state.redacted_log {
        cuts.insert(&erased.repo_id, erased.redacted_at_ordinal.get());
    }
    for (repo, ordinal) in cuts {
        let (hi, lo) = encode_local_nibble_segment(repo);
        let scope = ["authority", "deletes", "cache", &hi, &lo];
        let attempt = encode_fixed_ulid(ordinal, 1)?;
        let mut inventory = files.remove(repo.as_str()).unwrap_or_default();
        let mut keys: BTreeSet<_> = inventory.keys().cloned().collect();
        // An intent can supply a missing logical key only. It can never add
        // a path to the inventory or authorize deletion in a different repo.
        if let Some(dir) = existing(root, &scope)? {
            for item in dir.read_dir()? {
                let item = item?;
                ensure!(
                    item.file_type()?.is_dir(),
                    "invalid cache receipt directory"
                );
                let path = item.path().join(format!("{attempt}.intent.cbor"));
                if !path.try_exists()? {
                    continue;
                }
                let intent = read_record(&path)?;
                let [_, V::Array(target), _, _, _] = intent.as_array()? else {
                    bail!("invalid cache intent")
                };
                let [V::Uint(2), V::Array(fields)] = target.as_slice() else {
                    bail!("invalid cache target")
                };
                let [_, V::Text(key), _] = fields.as_slice() else {
                    bail!("invalid cache key")
                };
                let key = SlashId::parse(key)?;
                ensure!(
                    item.file_name() == hex_encode(&blake3_hash(key.as_str().as_bytes())).as_str(),
                    "misfiled cache intent"
                );
                keys.insert(key.as_str().to_owned());
            }
        }
        for key in keys {
            let id = hex_encode(&blake3_hash(key.as_bytes()));
            let target = V::Array(vec![
                V::Uint(2),
                V::Array(vec![
                    V::Text(repo.as_str().to_owned()),
                    V::Text(key.clone()),
                    V::Text(format!("cache/{}/{key}", repo.as_str())),
                ]),
            ]);
            finish_delete(
                root,
                &["authority", "deletes", "cache", &hi, &lo, &id],
                &attempt,
                target,
                inventory.remove(&key).as_deref(),
                clock,
            )?;
        }
    }
    Ok(())
}

/// Only the single-threaded active writer reaches this function. At this
/// boundary the candidate member store and all its file handles are dropped.
pub fn finish_purges(
    root: &Path,
    state: &JournalReplayState,
    purge_keys: &BTreeSet<String>,
) -> Result<()> {
    let Some(last) = state.redacted_log.last() else {
        return Ok(());
    };
    let disk = discover_pack_files(root)?;
    let clock = state
        .clock
        .as_ref()
        .context("missing journal clock")?
        .prev_clock_ms
        .get();
    purge_checkpoints(root, last.redacted_at_ordinal.get(), clock)?;
    purge_cache(root, state, clock)?;
    let mut remaining = purge_keys.clone();
    for retired in &state.retired_refs {
        let key = &retired.physical_key;
        if !remaining.remove(key) {
            continue;
        }
        let ordinal = *state
            .retired_at_ordinal
            .get(key)
            .context("missing retirement index")?;
        let repo = retired.repo_id.as_str();
        let (_, incarnation, _, _) =
            parse_pack_physical_key_any_digest(key, repo, retired.pack_kind)?;
        let target = V::Array(vec![
            V::Uint(0),
            V::Array(vec![
                V::Text(repo.into()),
                V::Uint(retired.pack_kind as u64),
                V::Text(key.clone()),
                V::Text(incarnation.clone()),
            ]),
        ]);
        let (hi, lo) = encode_local_nibble_segment(&retired.repo_id);
        let parts = ["authority", "deletes", "pack", &hi, &lo, &incarnation];
        finish_delete(
            root,
            &parts,
            &encode_fixed_ulid(ordinal, 1)?,
            target,
            disk.get(key).map(PathBuf::as_path),
            clock,
        )?;
    }
    ensure!(remaining.is_empty(), "unresolved purge at recovery");
    Ok(())
}
