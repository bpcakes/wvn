//! `wvn`: Zero-external-dependency offline Ring 0 2050 verifier CLI (`#![forbid(unsafe_code)]`).
//!
//! Subcommands:
//! - `wvn verify-bundle <path> --trust-genesis <hex> [--expect-tip <hex>] [--json]`
//! - `wvn verify-store <dir> --trust-genesis <hex> [--expect-tip <hex>] [--json]`
//! - `wvn version`

use std::env;
use std::fs::File;
use std::io::BufReader;
use std::path::PathBuf;
use std::process::ExitCode;

use wvn_cas::ZstdCodec;
use wvn_core::{Digest, HashAlg, hex_decode};
use wvn_sim::OpenSslPqcVerifier;
use wvn_verify::{SystemZstdCodec, verify_portable_bundle_reader, verify_store_directory};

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
    "wvn (Ring 0 v0.34 offline verifier)\n\n\
     USAGE:\n\
       wvn verify-bundle <bundle.wvnbndl> --trust-genesis <hex> [--expect-tip <hex>] [--json]\n\
       wvn verify-store  <store-dir>      --trust-genesis <hex> [--expect-tip <hex>] [--json]\n\
       wvn version\n"
}

struct VerifyArgs {
    target: PathBuf,
    genesis: Digest,
    expect_tip: Option<Digest>,
    json: bool,
}

fn parse_verify_args(args: &[String]) -> Result<VerifyArgs, String> {
    let mut target: Option<PathBuf> = None;
    let mut genesis: Option<Digest> = None;
    let mut expect_tip: Option<Digest> = None;
    let mut json = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--trust-genesis" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--trust-genesis requires a hex digest".to_owned())?;
                genesis = Some(parse_digest_hex(v)?);
            }
            "--expect-tip" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--expect-tip requires a hex digest".to_owned())?;
                expect_tip = Some(parse_digest_hex(v)?);
            }
            "--json" => json = true,
            flag if flag.starts_with('-') => {
                return Err(format!("unknown option {flag:?}\n\n{}", usage()));
            }
            pos => {
                if target.is_some() {
                    return Err(format!("unexpected extra positional argument {pos:?}"));
                }
                target = Some(PathBuf::from(pos));
            }
        }
        i += 1;
    }

    Ok(VerifyArgs {
        target: target.ok_or_else(|| format!("missing target path\n\n{}", usage()))?,
        genesis: genesis
            .ok_or_else(|| format!("--trust-genesis <hex> is required\n\n{}", usage()))?,
        expect_tip,
        json,
    })
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(cmd) = args.first().map(String::as_str) else {
        print!("{}", usage());
        return Ok(());
    };

    match cmd {
        "-h" | "--help" | "help" => {
            print!("{}", usage());
            Ok(())
        }
        "-V" | "--version" | "version" => {
            println!("wvn {} (Ring 0 v0.34)", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        "verify-bundle" => {
            let cfg = parse_verify_args(&args[1..])?;
            let verifier = OpenSslPqcVerifier::discover()
                .map_err(|e| format!("OpenSSL PQC verifier unavailable: {e}"))?;
            let zstd_codec = SystemZstdCodec::discover().ok();
            let codec_ref: Option<&dyn ZstdCodec> =
                zstd_codec.as_ref().map(|c| c as &dyn ZstdCodec);
            let file = File::open(&cfg.target)
                .map_err(|e| format!("failed opening {:?}: {e}", cfg.target))?;
            let report = verify_portable_bundle_reader(
                BufReader::new(file),
                &cfg.genesis,
                cfg.expect_tip.as_ref(),
                &verifier,
                codec_ref,
            )
            .map_err(|e| format!("bundle verification failed: {e}"))?;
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
            let cfg = parse_verify_args(&args[1..])?;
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
