//! RFC 8878 single-frame `zstd` decompression adapter (`SystemZstdCodec`) backed by the system
//! `zstd` binary (zero external Rust crate dependencies, `#![forbid(unsafe_code)]`).

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use wvn_cas::{ZstdCodec, verify_rfc8878_single_frame_exact};
use wvn_core::error::{CoreError, Result};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// System `zstd` CLI adapter implementing [`wvn_cas::ZstdCodec`] with strict RFC 8878 single-frame
/// header and block-boundary verification before invoking `zstd -d`.
#[derive(Debug, Clone)]
pub struct SystemZstdCodec {
    zstd_bin: PathBuf,
}

impl SystemZstdCodec {
    /// Discover a usable `zstd` executable (`WVN_ZSTD_BIN`, `PATH`, Homebrew, or standard `/usr`).
    pub fn discover() -> Result<Self> {
        let mut candidates: Vec<PathBuf> = Vec::new();
        if let Some(env_bin) = std::env::var_os("WVN_ZSTD_BIN") {
            candidates.push(PathBuf::from(env_bin));
        }
        candidates.push(PathBuf::from("zstd"));
        candidates.push(PathBuf::from("/opt/homebrew/bin/zstd"));
        candidates.push(PathBuf::from("/usr/local/bin/zstd"));
        candidates.push(PathBuf::from("/usr/bin/zstd"));

        for bin in candidates {
            if Command::new(&bin)
                .arg("--version")
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success())
            {
                return Ok(Self { zstd_bin: bin });
            }
        }
        Err(CoreError::InvalidPack(
            "no working `zstd` binary found (set WVN_ZSTD_BIN or install zstd)".into(),
        ))
    }

    /// Construct directly from an explicit `zstd` binary path.
    #[must_use]
    pub fn from_path(path: impl Into<PathBuf>) -> Self {
        Self {
            zstd_bin: path.into(),
        }
    }

    #[must_use]
    pub fn binary_path(&self) -> &Path {
        &self.zstd_bin
    }
}

struct TempDictGuard(PathBuf);

impl Drop for TempDictGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

impl ZstdCodec for SystemZstdCodec {
    fn decompress(
        &self,
        frame: &[u8],
        expected_uncompressed_len: usize,
        raw_dict: Option<&[u8]>,
    ) -> Result<Vec<u8>> {
        // Pure-Rust exact RFC 8878 single-frame header, <= 8 MiB window, and block-EOF validation.
        verify_rfc8878_single_frame_exact(frame, expected_uncompressed_len)?;

        let mut cmd = Command::new(&self.zstd_bin);
        cmd.arg("-d").arg("--stdout");

        let _dict_guard = if let Some(dict_bytes) = raw_dict {
            let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir()
                .join(format!("wvn-zstd-dict-{}-{seq}.bin", std::process::id()));
            fs::write(&p, dict_bytes)
                .map_err(|e| CoreError::InvalidPack(format!("write temp zstd dict failed: {e}")))?;
            cmd.arg("-D").arg(&p);
            Some(TempDictGuard(p))
        } else {
            None
        };

        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| CoreError::InvalidPack(format!("spawn zstd failed: {e}")))?;

        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| CoreError::InvalidPack("zstd stdin unavailable".into()))?;

        // Write `frame` on a scoped thread while draining stdout/stderr concurrently so large
        // members (> 64 KiB OS pipe buffer) can never deadlock.
        let (write_res, output_res) = std::thread::scope(|s| {
            let writer = s.spawn(move || {
                let res = stdin.write_all(frame);
                drop(stdin);
                res
            });
            let out = child.wait_with_output();
            let wres = writer.join().unwrap_or_else(|_| {
                Err(std::io::Error::other("zstd stdin writer thread panicked"))
            });
            (wres, out)
        });
        write_res.map_err(|e| CoreError::InvalidPack(format!("write zstd stdin failed: {e}")))?;
        let output =
            output_res.map_err(|e| CoreError::InvalidPack(format!("wait zstd failed: {e}")))?;
        if !output.status.success() {
            return Err(CoreError::InvalidPack(format!(
                "zstd decompression failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )));
        }
        if output.stdout.len() != expected_uncompressed_len {
            return Err(CoreError::InvalidPack(format!(
                "zstd decoded {} B, expected {expected_uncompressed_len} B",
                output.stdout.len()
            )));
        }
        Ok(output.stdout)
    }
}
