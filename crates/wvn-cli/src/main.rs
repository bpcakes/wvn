//! Offline Ring 0 store verification and portable bundle export / verification.
use std::env;
use std::fs::File;
use std::hash::{BuildHasher, RandomState};
use std::io::BufReader;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use wvn_cas::ZstdCodec;
use wvn_core::{
    BoundedSqlInt, Digest, FixedUlid, HashAlg, SegmentId, encode_fixed_ulid, hex_decode,
};
use wvn_sim::{OpenSslFileSigner, OpenSslPqcVerifier};
use wvn_verify::{
    BundleExport, SystemZstdCodec, verify_portable_bundle_reader, verify_store_directory,
};

fn parse_digest_hex(hex_str: &str) -> Result<Digest, String> {
    let raw = hex_decode(hex_str).map_err(|e| format!("invalid hex digest {hex_str:?}: {e}"))?;
    let alg = match raw.len() {
        32 => HashAlg::Blake3_256,
        48 => HashAlg::Sha384,
        64 => HashAlg::Sha512,
        n => {
            return Err(format!(
                "unsupported digest byte length {n} (expected 32, 48, or 64)"
            ));
        }
    };
    Digest::new(alg, raw).map_err(|e| e.to_string())
}

fn usage() -> &'static str {
    "wvn (Ring 0 v0.34)\n\n\
     USAGE:\n\
       wvn bundle export <store-dir> --output <new-file> --signing-key <PEM> [--repo <id>] --trust-genesis <hex> [--expect-tip <hex>] [--json]\n\
       wvn bundle verify <bundle.wvnbndl> --trust-genesis <hex> [--expect-tip <hex>] [--json]\n\
       wvn verify-store <store-dir> --trust-genesis <hex> [--expect-tip <hex>] [--json]\n\
       wvn version\n\n\
     verify-bundle is an alias for bundle verify. Omitting --repo exports all repositories.\n\
     Use --repo=--name for repository IDs starting with two hyphens.\n"
}

struct ExportArgs {
    output: PathBuf,
    signing_key: PathBuf,
    repo: Option<SegmentId>,
}

struct Args {
    target: PathBuf,
    genesis: Digest,
    expect_tip: Option<Digest>,
    json: bool,
    export: Option<ExportArgs>,
}

fn parse_args(args: &[String], exporting: bool) -> Result<Args, String> {
    let mut target = None;
    let mut genesis = None;
    let mut expect_tip = None;
    let mut json = false;
    let mut output = None;
    let mut signing_key = None;
    let mut repo = None;

    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .filter(|v| {
                    !v.is_empty()
                        && (!v.starts_with('-') || (arg == "--repo" && !v.starts_with("--")))
                })
                .ok_or_else(|| format!("{arg} requires a value"))
        };
        match arg.as_str() {
            "--trust-genesis" if genesis.is_none() => genesis = Some(parse_digest_hex(value()?)?),
            "--expect-tip" if expect_tip.is_none() => {
                expect_tip = Some(parse_digest_hex(value()?)?)
            }
            "--json" if !json => json = true,
            "--output" if exporting && output.is_none() => output = Some(PathBuf::from(value()?)),
            "--signing-key" if exporting && signing_key.is_none() => {
                signing_key = Some(PathBuf::from(value()?))
            }
            "--repo" if exporting && repo.is_none() => {
                repo = Some(SegmentId::parse(value()?).map_err(|e| e.to_string())?)
            }
            flag if exporting && repo.is_none() && flag.starts_with("--repo=") => {
                repo = Some(SegmentId::parse(&flag[7..]).map_err(|e| e.to_string())?)
            }
            flag if flag.starts_with('-') => {
                return Err(format!(
                    "unknown or repeated option {flag:?}\n\n{}",
                    usage()
                ));
            }
            pos if target.is_none() => target = Some(PathBuf::from(pos)),
            pos => return Err(format!("unexpected extra positional argument {pos:?}")),
        }
    }

    Ok(Args {
        target: target.ok_or_else(|| format!("missing target path\n\n{}", usage()))?,
        genesis: genesis
            .ok_or_else(|| format!("--trust-genesis <hex> is required\n\n{}", usage()))?,
        expect_tip,
        json,
        export: if exporting {
            Some(ExportArgs {
                output: output.ok_or("--output <new-file> is required")?,
                signing_key: signing_key.ok_or("--signing-key <PEM> is required")?,
                repo,
            })
        } else {
            None
        },
    })
}

fn export_request<'a>(cfg: &'a Args, export: &'a ExportArgs) -> Result<BundleExport<'a>, String> {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?;
    let ms = u64::try_from(now.as_millis()).map_err(|e| e.to_string())?;
    // The label identifies an export, it confers no authority.
    let seq = RandomState::new().hash_one((now, std::process::id()));
    let bundle_id = encode_fixed_ulid(ms, seq)
        .and_then(FixedUlid::parse)
        .map_err(|e| e.to_string())?;
    Ok(BundleExport {
        genesis: &cfg.genesis,
        expected_tip: cfg.expect_tip.as_ref(),
        repo: export.repo.as_ref(),
        bundle_id,
        exported_at_ms: BoundedSqlInt::new(ms).map_err(|e| e.to_string())?,
    })
}

fn run() -> Result<(), String> {
    let mut argv = env::args().skip(1);
    let command = argv.next().unwrap_or_else(|| "help".into());
    let subcommand = if command == "bundle" {
        argv.next()
    } else {
        None
    };
    let cmd = match (command.as_str(), subcommand.as_deref()) {
        ("bundle", Some("verify")) => "verify-bundle",
        ("bundle", Some("export")) => "export-bundle",
        ("bundle", Some("--help" | "-h")) => "help",
        ("bundle", _) => return Err(usage().into()),
        (other, _) => other,
    };
    let args: Vec<_> = argv.collect();
    match cmd {
        "-h" | "--help" | "help" => {
            print!("{}", usage());
            Ok(())
        }
        "-V" | "--version" | "version" => {
            println!("wvn {} (Ring 0 v0.34)", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        "verify-bundle" | "export-bundle" => {
            let cfg = parse_args(&args, cmd == "export-bundle")?;
            let verifier = OpenSslPqcVerifier::discover()
                .map_err(|e| format!("OpenSSL PQC verifier unavailable: {e}"))?;
            let zstd_codec = SystemZstdCodec::discover().ok();
            let codec_ref = zstd_codec.as_ref().map(|c| c as &dyn ZstdCodec);
            let report = if let Some(export) = &cfg.export {
                let signer = OpenSslFileSigner::open(&verifier, &export.signing_key)
                    .map_err(|e| format!("opening signing key failed: {e}"))?;
                export_request(&cfg, export)?
                    .export(&cfg.target, &export.output, &signer, &verifier, codec_ref)
                    .map_err(|e| format!("bundle export failed: {e}"))?
            } else {
                let file = File::open(&cfg.target)
                    .map_err(|e| format!("failed opening {:?}: {e}", cfg.target))?;
                verify_portable_bundle_reader(
                    BufReader::new(file),
                    &cfg.genesis,
                    cfg.expect_tip.as_ref(),
                    &verifier,
                    codec_ref,
                )
                .map_err(|e| format!("bundle verification failed: {e}"))?
            };
            if cfg.json {
                let filter_json = match &report.manifest.manifest.filter_repo {
                    Some(r) => format!("\"{}\"", r.as_str()),
                    None => "null".to_owned(),
                };
                println!(
                    "{{\"ok\":true,\"kind\":\"bundle\",\"filter_repo\":{filter_json},\"journal_len\":{},\"tip\":\"{}\",\"writer_epoch\":{},\"verified_packs\":{},\"verified_retired_widx\":{},\"manifest_signer\":\"{}\"}}",
                    report.journal_len,
                    report.tip_frame_digest.to_hex(),
                    report.state.cur_epoch,
                    report.verified_packs,
                    report.verified_retired_widx,
                    report.manifest_signer,
                );
            } else {
                println!(
                    "OK bundle  journal_len={} tip={} epoch={} packs={} retired_widx={} signer={}",
                    report.journal_len,
                    report.tip_frame_digest.to_hex(),
                    report.state.cur_epoch,
                    report.verified_packs,
                    report.verified_retired_widx,
                    report.manifest_signer,
                );
            }
            Ok(())
        }
        "verify-store" => {
            let cfg = parse_args(&args, false)?;
            let verifier = OpenSslPqcVerifier::discover()
                .map_err(|e| format!("OpenSSL PQC verifier unavailable: {e}"))?;
            let zstd_codec = SystemZstdCodec::discover().ok();
            let codec_ref: Option<&dyn ZstdCodec> =
                zstd_codec.as_ref().map(|c| c as &dyn ZstdCodec);
            let report = verify_store_directory(
                &cfg.target,
                &cfg.genesis,
                cfg.expect_tip.as_ref(),
                &verifier,
                codec_ref,
            )
            .map_err(|e| format!("store verification failed: {e}"))?;
            if cfg.json {
                println!(
                    "{{\"ok\":true,\"kind\":\"store\",\"journal_len\":{},\"tip\":\"{}\",\"writer_epoch\":{},\"verified_active_packs\":{},\"verified_unreferenced_packs\":{},\"verified_retired_widx\":{}}}",
                    report.journal_len,
                    report.tip_frame_digest.to_hex(),
                    report.state.cur_epoch,
                    report.verified_active_packs,
                    report.verified_unreferenced_packs,
                    report.verified_retired_widx,
                );
            } else {
                println!(
                    "OK store  journal_len={} tip={} epoch={} active_packs={} extra_packs={} retired_widx={}",
                    report.journal_len,
                    report.tip_frame_digest.to_hex(),
                    report.state.cur_epoch,
                    report.verified_active_packs,
                    report.verified_unreferenced_packs,
                    report.verified_retired_widx,
                );
            }
            Ok(())
        }
        other => Err(format!("unknown subcommand {other:?}\n\n{}", usage())),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dash_prefixed_repository_ids_and_missing_values() {
        let parse = |extra: &[&str]| {
            let mut args = vec![
                "store".into(),
                "--trust-genesis".into(),
                "ab".repeat(32),
                "--output".into(),
                "bundle".into(),
                "--signing-key".into(),
                "key".into(),
            ];
            args.extend(extra.iter().map(|s| (*s).to_owned()));
            parse_args(&args, true).map(|a| a.export.unwrap().repo.unwrap())
        };
        assert_eq!(parse(&["--repo", "-acme"]).unwrap().as_str(), "-acme");
        assert_eq!(parse(&["--repo=--json"]).unwrap().as_str(), "--json");
        assert!(parse(&["--repo", "--json"]).is_err());
    }
}
