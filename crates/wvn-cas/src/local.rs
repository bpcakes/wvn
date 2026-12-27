//! Same-filesystem, no-clobber publication for local immutable objects.

use std::fs::{File, OpenOptions};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

/// Matches only the canonical names allocated by `StagedFile::new`.
/// Callers must also hold the store's exclusive lock before cleanup.
pub fn is_staging_name(name: &str) -> bool {
    name.strip_prefix(".wvn-")
        .and_then(|s| s.strip_suffix(".tmp"))
        .and_then(|s| s.split_once('-'))
        .is_some_and(|(pid, seq)| {
            pid.parse::<u32>()
                .is_ok_and(|n| n != 0 && n.to_string() == pid)
                && seq.parse::<u64>().is_ok_and(|n| n.to_string() == seq)
        })
}

/// Private staging file in the destination directory. A successful publish
/// means the complete file and its final directory entry have been flushed.
#[derive(Debug)]
pub struct StagedFile {
    file: File,
    temp: Option<PathBuf>,
    target: PathBuf,
}

fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

impl StagedFile {
    pub fn new(target: &Path) -> io::Result<Self> {
        let mut options = OpenOptions::new();
        options.read(true).write(true).create_new(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        loop {
            let seq = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
            let temp = parent(target).join(format!(".wvn-{}-{seq}.tmp", std::process::id()));
            if temp == target {
                continue;
            }
            match options.open(&temp) {
                Ok(file) => {
                    return Ok(Self {
                        file,
                        temp: Some(temp),
                        target: target.to_owned(),
                    });
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }

    pub fn file(&mut self) -> &mut File {
        &mut self.file
    }

    pub fn publish(mut self) -> io::Result<()> {
        self.file.sync_all()?;
        let temp = self.temp.as_deref().expect("unpublished staging file");
        std::fs::hard_link(temp, &self.target)?;
        std::fs::remove_file(temp)?;
        self.temp = None;
        #[cfg(unix)]
        File::open(parent(&self.target))?.sync_all()?;
        Ok(())
    }
}

impl Drop for StagedFile {
    fn drop(&mut self) {
        if let Some(temp) = self.temp.take() {
            let _ = std::fs::remove_file(temp);
        }
    }
}
