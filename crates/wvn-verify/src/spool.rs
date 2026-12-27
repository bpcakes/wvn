//! Private scratch directories for frame, pack, page and dictionary spools.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use wvn_core::{CoreError, Result};

static NEXT_DIR: AtomicU64 = AtomicU64::new(0);

pub(crate) struct SpoolDirGuard(pub(crate) PathBuf);

impl SpoolDirGuard {
    pub(crate) fn create() -> Result<Self> {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let seq = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("wvn-spool-{}-{seq}", std::process::id()));
            match builder.create(&dir) {
                Ok(()) => return Ok(Self(dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(CoreError::InvalidBundle(format!(
                        "create spool directory failed: {e}"
                    )));
                }
            }
        }
    }
}

impl Drop for SpoolDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
