//! Trusted local stdio driver for the M1 single-log writer.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufRead, Read, Write};
use std::path::Path;
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::Duration;

use anyhow::{Context, Result, bail, ensure};
use wvn_core::{
    BoundedSqlInt, CborValue, Digest, HashAlg, SegmentId, bounds::MAX_JOURNAL_FRAME_BYTES,
    cbor_decode,
};
use wvn_kernel::ReadFreshness;
use wvn_server::providers::{NativeVerifier, NativeZstd};
use wvn_server::{Options, Providers, Writer, bootstrap, continuous_ms};
use wvn_sim::{OpenSslFileSigner, OpenSslPqcVerifier};

const USAGE: &str = "wvnd --store DIR --node ID --signing-key PEM --trust-genesis HEX
     [--expect-tip HEX] [--claim REASON] [--rebuild-view] [--bootstrap SIGNED_GENESIS]
Trusted local stdin commands (one per line)
  read [minimum_ordinal]      cut [minimum_ordinal]       checkpoint
  append ENTRIES.cbor        advance CLOCK_MS VOTES.cbor
  retry REPO_OR_@global ACTOR IDEM REQUEST_HASH          quit";

fn digest(hex: &str) -> Result<Digest> {
    let alg = match hex.len() {
        64 => HashAlg::Blake3_256,
        96 => HashAlg::Sha384,
        128 => HashAlg::Sha512,
        _ => bail!("expected a 32, 48 or 64 byte hex digest"),
    };
    Ok(Digest::from_hex(alg, hex)?)
}

fn bounded_file(path: &str) -> Result<Vec<u8>> {
    let file = File::open(path)?;
    let metadata = file.metadata()?;
    ensure!(
        metadata.is_file() && metadata.len() <= MAX_JOURNAL_FRAME_BYTES as u64,
        "expected a regular file no larger than 16 MiB"
    );
    let mut raw = Vec::new();
    file.take(MAX_JOURNAL_FRAME_BYTES as u64 + 1)
        .read_to_end(&mut raw)?;
    ensure!(
        raw.len() as u64 == metadata.len(),
        "file changed during read"
    );
    Ok(raw)
}

fn array_file(path: &str) -> Result<Vec<CborValue>> {
    let CborValue::Array(items) = cbor_decode(&bounded_file(path)?)? else {
        bail!("expected a canonical CBOR array");
    };
    Ok(items)
}

fn command(writer: &mut Writer<'_>, line: &str) -> Result<()> {
    let args: Vec<_> = line.split_whitespace().collect();
    let mut freshness = ReadFreshness::ReadCut {
        min_seen_ordinal: None,
    };
    match args.as_slice() {
        ["read" | "cut"] | ["read" | "cut", _] => {
            let min_seen_ordinal = args.get(1).map(|s| s.parse()).transpose()?;
            freshness = if args[0] == "read" {
                ReadFreshness::Ordinary { min_seen_ordinal }
            } else {
                ReadFreshness::ReadCut { min_seen_ordinal }
            };
        }
        ["checkpoint"] => writer.checkpoint()?,
        ["append", path] => writer.append(array_file(path)?)?,
        ["advance", clock, path] => {
            writer.publish_checkpoint(BoundedSqlInt::new(clock.parse()?)?, array_file(path)?)?
        }
        ["retry", repo, actor, idem, hash] => {
            let scope = (*repo != "@global").then_some(*repo);
            let record = writer
                .retry(scope, actor, idem, &digest(hash)?)?
                .context("request not committed")?;
            println!(
                "OK ordinal={} slot={} sequence={}",
                record.position.ordinal,
                record.position.slot,
                record
                    .issued_sequence
                    .map_or_else(|| "-".into(), |n| n.to_string())
            );
            return Ok(());
        }
        _ => bail!("unknown or malformed command"),
    }
    let cut = writer.read(freshness)?;
    println!(
        "OK journal_len={} tip={} epoch={} clock_ms={} restored_len={}",
        cut.len,
        cut.tip.to_hex(),
        cut.epoch,
        cut.clock_ms,
        cut.restored_len
    );
    Ok(())
}

fn serve(mut writer: Writer<'_>) -> Result<()> {
    command(&mut writer, "cut")?;
    io::stdout().flush()?;
    let (sender, receiver) = mpsc::sync_channel(1);
    std::thread::spawn(move || {
        let mut input = io::stdin().lock();
        loop {
            let mut line = String::new();
            match input.by_ref().take(4097).read_line(&mut line) {
                Ok(1..=4096) => {
                    if sender.send(line).is_err() {
                        break;
                    }
                }
                _ => break,
            }
        }
    });
    let mut last = continuous_ms()?;
    loop {
        let since = continuous_ms()?
            .checked_sub(last)
            .context("clock regression")?;
        if since >= 4000 {
            last = continuous_ms()?;
            writer.poll()?;
            continue;
        }
        match receiver.recv_timeout(Duration::from_millis(4000 - since)) {
            Ok(line) if line.trim() == "quit" => break,
            Ok(line) => {
                if let Err(e) = command(&mut writer, &line) {
                    if writer.halted() {
                        return Err(e);
                    }
                    println!("ERR {}", format!("{e:#}").replace(['\r', '\n'], " "));
                }
                io::stdout().flush()?;
            }
            Err(RecvTimeoutError::Disconnected) => break,
            Err(RecvTimeoutError::Timeout) => {}
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let mut opts = BTreeMap::new();
    let mut rebuild_view = false;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--help" | "-h" => {
                println!("{USAGE}");
                return Ok(());
            }
            "--rebuild-view" if !rebuild_view => rebuild_view = true,
            "--store" | "--node" | "--signing-key" | "--trust-genesis" | "--expect-tip"
            | "--claim" | "--bootstrap" => {
                let value = args
                    .next()
                    .filter(|v| !v.starts_with("--"))
                    .context(USAGE)?;
                ensure!(opts.insert(flag, value).is_none(), "repeated option");
            }
            _ => bail!("{USAGE}"),
        }
    }
    let get = |flag: &str| opts.get(flag).map(String::as_str).context(USAGE);
    let store = Path::new(get("--store")?);
    let genesis = digest(get("--trust-genesis")?)?;
    let expected_tip = opts.get("--expect-tip").map(|v| digest(v)).transpose()?;
    let node = SegmentId::parse(get("--node")?)?;
    let signer = OpenSslFileSigner::open(
        &OpenSslPqcVerifier::discover()?,
        Path::new(get("--signing-key")?),
    )?;
    if let Some(path) = opts.get("--bootstrap") {
        bootstrap(store, &genesis, &bounded_file(path)?, &NativeVerifier)?;
    }
    let writer = Writer::open(
        Options {
            store,
            genesis: &genesis,
            expected_tip: expected_tip.as_ref(),
            node,
            claim: opts.get("--claim").map(String::as_str),
            rebuild_view,
        },
        Providers {
            signer: &signer,
            verifier: &NativeVerifier,
            codec: Some(&NativeZstd),
        },
    )?;
    serve(writer)
}
