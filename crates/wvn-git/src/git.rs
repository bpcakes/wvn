//! Stock Git plumbing in a private, disposable bare repository. No checkout,
//! user configuration, hooks, external object directory or working-tree filters.
use std::env;
use std::fs::{File, Permissions};
use std::io::{self, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail, ensure};
use tempfile::TempDir;
use wvn_cas::local::StagedFile;
use wvn_core::{Digest, hex_encode, simple_casefold_u17};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Sha1,
    Sha256,
}

impl Format {
    pub fn parse(name: &str) -> Result<Self> {
        match name {
            "sha1" => Ok(Self::Sha1),
            "sha256" => Ok(Self::Sha256),
            _ => bail!("expected sha1 or sha256"),
        }
    }

    fn width(self) -> usize {
        match self {
            Self::Sha1 => 20,
            Self::Sha256 => 32,
        }
    }

    pub fn gitlink(self, tag: u8, raw: &[u8]) -> Result<String> {
        ensure!(
            matches!((self, tag), (Self::Sha1, 0) | (Self::Sha256, 1))
                && raw.len() == self.width()
                && raw.iter().any(|b| *b != 0),
            "gitlink does not match the selected Git object format"
        );
        Ok(hex_encode(raw))
    }
}

pub struct Git {
    dir: TempDir,
    pub format: Format,
}

impl Git {
    pub fn init(format: Format) -> Result<Self> {
        let dir = tempfile::Builder::new()
            .prefix("wvn-git-")
            .permissions(Permissions::from_mode(0o700))
            .tempdir()?;
        let git = Self { dir, format };
        let flag = match format {
            Format::Sha1 => "--object-format=sha1",
            Format::Sha256 => "--object-format=sha256",
        };
        git.run(
            &[
                "init",
                "--quiet",
                "--bare",
                "--template=",
                "--initial-branch=main",
                flag,
                ".",
            ],
            &[],
        )?;
        Ok(git)
    }

    fn run(&self, args: &[&str], input: &[u8]) -> Result<String> {
        let mut child = Command::new("git")
            .current_dir(self.dir.path())
            .env_clear()
            .env("PATH", env::var_os("PATH").context("missing PATH")?)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("LC_ALL", "C")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .context("start Git plumbing")?;
        let write = child
            .stdin
            .take()
            .context("missing Git stdin")?
            .write_all(input);
        let output = child.wait_with_output()?;
        ensure!(
            output.status.success(),
            "git {} failed ({})",
            args[0],
            output.status
        );
        write?;
        Ok(String::from_utf8(output.stdout)?.trim_end().to_owned())
    }

    fn object(&self, args: &[&str], data: &[u8]) -> Result<String> {
        let oid = self.run(args, data)?;
        ensure!(
            oid.len() == 2 * self.format.width() && oid.bytes().all(|b| b.is_ascii_hexdigit()),
            "invalid Git object ID"
        );
        Ok(oid)
    }

    pub fn blob(&self, data: &[u8]) -> Result<String> {
        ensure!(
            data.len() <= 50 * 1024 * 1024,
            "blob requires LFS or an explicit skip policy"
        );
        self.object(&["hash-object", "-w", "--stdin"], data)
    }

    pub fn tree(&self, entries: &[u8]) -> Result<String> {
        self.object(&["mktree", "-z"], entries)
    }

    pub fn commit(
        &self,
        tree: &str,
        parents: &[String],
        revision: &Digest,
        created_ms: u64,
    ) -> Result<String> {
        ensure!(
            parents.len() <= 64,
            "NON_CANONICAL_GIT_COMMIT: too many parents"
        );
        let mut body = format!("tree {tree}\n");
        for oid in parents {
            body.push_str(&format!("parent {oid}\n"));
        }
        let ident = format!("wvn <wvn@localhost> {} +0000", created_ms / 1000);
        body.push_str(&format!(
            "author {ident}\ncommitter {ident}\n\nwvn revision {}\n",
            revision.to_hex()
        ));
        self.object(
            &["hash-object", "-w", "-t", "commit", "--stdin"],
            body.as_bytes(),
        )
    }

    pub fn branch(&self, name: &str, oid: &str, primary: bool) -> Result<()> {
        ensure!(
            !name.starts_with('-') && name != "HEAD",
            "invalid Git branch name"
        );
        let reference = format!("refs/heads/{name}");
        self.run(&["check-ref-format", &reference], &[])?;
        self.run(&["update-ref", &reference, oid, ""], &[])?;
        if primary {
            self.run(&["symbolic-ref", "HEAD", &reference], &[])?;
        }
        Ok(())
    }

    pub fn publish(&self, output: &Path) -> Result<()> {
        self.run(&["fsck", "--strict", "--no-progress"], &[])?;
        self.run(&["bundle", "create", "projection.bundle", "--all"], &[])?;
        self.run(&["bundle", "verify", "--quiet", "projection.bundle"], &[])?;
        let mut bundle = File::open(self.dir.path().join("projection.bundle"))?;
        let mut staged = StagedFile::new(output)?;
        staged
            .file()
            .set_permissions(Permissions::from_mode(0o600))?;
        io::copy(&mut bundle, staged.file())?;
        staged.publish().context("publish new Git bundle")
    }
}

// Git sorts tree entries itself. NUL framing preserves whitespace, quotes,
// tabs, line breaks and non-ASCII bytes without shell or Git path quoting.
pub fn tree_entry(out: &mut Vec<u8>, name: &str, mode: &str, oid: &str) -> Result<()> {
    ensure!(
        simple_casefold_u17(name) != ".git" && !name.contains(['/', '\0']),
        "invalid Git tree name"
    );
    let kind = match mode {
        "040000" => "tree",
        "160000" => "commit",
        "100644" | "100755" | "120000" => "blob",
        _ => bail!("unsupported Git mode"),
    };
    write!(out, "{mode} {kind} {oid}\t{name}\0")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wvn_core::{HashAlg, digest_bytes};

    #[test]
    fn tree_modes_and_ordered_merge_survive_both_formats() -> Result<()> {
        for (format, tag) in [(Format::Sha1, 0), (Format::Sha256, 1)] {
            let git = Git::init(format)?;
            let empty = git.tree(&[])?;
            let blob = git.blob(b"content\n")?;
            let symlink = git.blob(b"file")?;
            let module = format.gitlink(tag, &vec![7; format.width()])?;
            let mut rows = Vec::new();
            for (path, mode, oid) in [
                ("sub", "160000", &module),
                ("link", "120000", &symlink),
                ("empty", "040000", &empty),
                ("file", "100644", &blob),
                ("a\tč\n", "100755", &blob),
            ] {
                tree_entry(&mut rows, path, mode, oid)?;
            }
            let tree = git.tree(&rows)?;
            let listed = git.run(&["ls-tree", "-z", &tree], &[])?;
            assert_eq!(
                listed,
                format!(
                    "100755 blob {blob}\ta\tč\n\0\
                 040000 tree {empty}\tempty\0\
                 100644 blob {blob}\tfile\0\
                 120000 blob {symlink}\tlink\0\
                 160000 commit {module}\tsub\0"
                )
            );
            let id = |n| digest_bytes(HashAlg::Blake3_256, &[n]);
            let first = git.commit(&tree, &[], &id(1), 1234)?;
            let second = git.commit(&tree, &[], &id(2), 1234)?;
            let merge = git.commit(&tree, &[second.clone(), first.clone()], &id(3), 2345)?;
            let raw = git.run(&["cat-file", "commit", &merge], &[])?;
            assert!(raw.starts_with(&format!("tree {tree}\nparent {second}\nparent {first}\n")));
            assert!(raw.contains("committer wvn <wvn@localhost> 2 +0000\n"));
            git.branch("main", &merge, true)?;
            git.branch("topic", &second, false)?;
            git.run(&["fsck", "--strict", "--no-progress"], &[])?;
            assert!(git.commit(&tree, &vec![first; 65], &id(4), 3000).is_err());
        }
        Ok(())
    }

    #[test]
    fn rejects_invalid_modes_names_and_gitlinks() {
        for name in [".git", ".GiT", "sub/file", "file\0next"] {
            assert!(tree_entry(&mut Vec::new(), name, "100644", "unused").is_err());
        }
        assert!(tree_entry(&mut Vec::new(), "file", "100600", "unused").is_err());
        assert!(Format::Sha1.gitlink(1, &[1; 32]).is_err());
        assert!(Format::Sha256.gitlink(1, &[1; 20]).is_err());
        assert!(Format::Sha1.gitlink(0, &[0; 20]).is_err());
    }
}
