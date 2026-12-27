//! Offline read-only Git projection of a fixed, authenticated store.
mod git;
mod projection;

use std::env;
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};
use wvn_core::{Digest, HashAlg, SegmentId, hex_decode};
use wvn_sim::OpenSslPqcVerifier;
use wvn_verify::{SystemZstdCodec, store::verify_store_with_members};

use git::{Format, Git};

const USAGE: &str = "wvn-git export STORE --repo ID --output NEW.bundle --trust-genesis HEX --expect-tip HEX [--object-format sha1|sha256]";

fn digest(hex: &str) -> Result<Digest> {
    let raw = hex_decode(hex)?;
    let alg = match raw.len() {
        32 => HashAlg::Blake3_256,
        48 => HashAlg::Sha384,
        64 => HashAlg::Sha512,
        _ => bail!("invalid digest width"),
    };
    Ok(Digest::new(alg, raw)?)
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("--help" | "-h") => {
            println!("{USAGE}");
            return Ok(());
        }
        Some("export") => {}
        _ => bail!(USAGE),
    }
    let source = PathBuf::from(args.next().context(USAGE)?).canonicalize()?;
    let (mut repo, mut output, mut genesis, mut tip, mut format) = (None, None, None, None, None);
    while let Some(arg) = args.next() {
        let (key, value) = match arg.split_once('=') {
            Some((key, val)) => (key, val.to_owned()),
            None => (
                arg.as_str(),
                args.next()
                    .filter(|v| !v.starts_with("--"))
                    .context(USAGE)?,
            ),
        };
        match key {
            "--repo" if repo.is_none() => repo = Some(SegmentId::parse(value)?),
            "--output" if output.is_none() => output = Some(PathBuf::from(value)),
            "--trust-genesis" if genesis.is_none() => genesis = Some(digest(&value)?),
            "--expect-tip" if tip.is_none() => tip = Some(digest(&value)?),
            "--object-format" if format.is_none() => format = Some(Format::parse(&value)?),
            _ => bail!(USAGE),
        }
    }
    let repo = repo.context(USAGE)?;
    let output = env::current_dir()?.join(output.context(USAGE)?);
    let parent = output.parent().context(USAGE)?.canonicalize()?;
    ensure!(
        !parent.starts_with(&source),
        "output must be outside the source store"
    );
    ensure!(!output.try_exists()?, "output already exists");
    let codec = SystemZstdCodec::discover()?;
    let (report, members) = verify_store_with_members(
        &source,
        &genesis.context(USAGE)?,
        Some(&tip.context(USAGE)?),
        &OpenSslPqcVerifier::discover()?,
        Some(&codec),
    )?;
    let git = Git::init(format.unwrap_or(Format::Sha1))?;
    let count = projection::project(&git, &report.state, &members, repo.as_str())?;
    git.publish(&output)?;
    println!(
        "Exported {count} landed commits for {} at {}",
        repo.as_str(),
        report.tip_frame_digest.to_hex()
    );
    Ok(())
}
