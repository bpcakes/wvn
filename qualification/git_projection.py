#!/usr/bin/env python3
"""Check stock Git clones against the trees in the signed 16-frame sample."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from failover import original_pack
from interop import GENESIS, ROOT, TIP, frame, ref, require


def tree_files(store, repo):
    """Read the expected leaf digests directly from the reference tree pack."""
    body = next(body for r, tag, body in frame(store, 4)[3] if r == repo and tag == 10)
    meta = body[7][1]
    objects = ref.parse_and_verify_pack((store / meta[0]).read_bytes(), meta)
    files = {}

    def visit(tree, prefix):
        for name, (tag, fields) in ref.cbor_decode(objects[(tree[1], 1)])[3]:
            if tag == 2:
                visit(fields[0], prefix + name + "/")
            else:
                require(tag == 0, "unexpected file type in signed sample")
                files[prefix + name] = fields[0]

    visit(body[2], "")
    return files


def pending_store(store, work):
    """The first two publications exist at this cut, before either landing."""
    pending = work / "pending"
    (pending / "journal").mkdir(parents=True)
    for i in range(5):
        shutil.copy(store / "journal" / f"{i}.cbor", pending / "journal")
    key, data = original_pack(store)
    for _, _, body in frame(store, 4)[3]:
        for meta in body[7]:
            path = pending / meta[0]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data if meta[0] == key else (store / meta[0]).read_bytes())
    tip = ref.domain_digest(b"wvn-jframe-v1\x00", frame(store, 4)[0])[1].hex()
    return pending, tip


def check_clone(work, bundle, fmt, expected):
    dest = work / (bundle.name + ".clone")
    subprocess.run(["git", "clone", "-q", bundle, dest], check=True)

    def git(*args):
        return subprocess.check_output(["git", "-C", dest, *args])

    git("fsck", "--strict")
    require(
        git("rev-parse", "--show-object-format").strip().decode() == fmt,
        "wrong object format",
    )
    require(git("symbolic-ref", "HEAD").strip() == b"refs/heads/main", "wrong HEAD")
    require(git("rev-list", "--all", "--count").strip() == b"1", "extra commits")
    entries = (
        git("ls-tree", "-r", "--name-only", "-z", "HEAD").decode().split("\x00")[:-1]
    )
    require(set(entries) == set(expected), "clone has missing or sibling paths")
    for path, digest in expected.items():
        raw = git("cat-file", "blob", f"HEAD:{path}")
        require(
            ref.digest_obj(raw, digest[0]) == digest, f"content mismatch for {path}"
        )
    reachable = {
        row.split()[0] for row in git("rev-list", "--objects", "--all").splitlines()
    }
    stored = git(
        "cat-file", "--batch-all-objects", "--batch-check=%(objectname)"
    ).splitlines()
    require(set(stored) == reachable, "bundle included unreachable objects")


def check_projection(binary, store, work):
    def export(repo, target, fmt="sha1", source=store, tip=TIP, reject=None):
        command = [
            binary,
            "export",
            source,
            "--repo",
            repo,
            "--output",
            target,
            "--trust-genesis",
            GENESIS,
            "--expect-tip",
            tip,
            "--object-format",
            fmt,
        ]
        # Inherited Git state must not redirect the projector to an existing repository.
        result = subprocess.run(
            command,
            check=False,
            capture_output=True,
            text=True,
            env={**os.environ, "GIT_DIR": str(work / "unrelated")},
        )
        if reject:
            require(result.returncode != 0 and reject in result.stderr, result.stderr)
            return
        require(result.returncode == 0, result.stderr)

    for repo in ("acme", "payroll"):
        expected = tree_files(store, repo)
        for fmt in ("sha1", "sha256"):
            refs = []
            for n in range(2):
                bundle = work / f"{repo}-{fmt}-{n}.bundle"
                export(repo, bundle, fmt)
                heads = subprocess.check_output(["git", "bundle", "list-heads", bundle])
                lines = [line.split() for line in heads.splitlines()]
                require(
                    sorted(ref for _, ref in lines) == [b"HEAD", b"refs/heads/main"],
                    "unexpected refs",
                )
                require(lines[0][0] == lines[1][0], "HEAD did not resolve to main")
                refs.append(heads)
                check_clone(work, bundle, fmt, expected)
            require(refs[0] == refs[1], "rebuild changed advertised refs")
            print(
                f"PASS {repo} {fmt} two identical ref sets, stock clones and all {len(expected)} files"
            )
    existing = work / "existing.bundle"
    existing.write_bytes(b"keep")
    export("acme", existing, reject="output already exists")
    require(existing.read_bytes() == b"keep", "output replaced")
    pending, tip = pending_store(store, work)
    rejected = work / "rejected.bundle"
    export("acme", rejected, source=pending, tip=tip, reject="no landed branches")
    export("acme", rejected, tip=GENESIS, reject="expected_tip")
    export("web", rejected, reject="no landed branches")
    export("missing", rejected, reject="unknown repository")
    export(
        "acme",
        pending / "inside.bundle",
        source=pending,
        tip=tip,
        reject="outside the source",
    )
    require(
        not rejected.exists() and not (pending / "inside.bundle").exists(),
        "published rejected projection",
    )
    print(
        "PASS pending publication, wrong tip, empty and missing repositories, output isolation"
    )


def fingerprint(store):
    return {
        p.relative_to(store): hashlib.sha256(p.read_bytes()).digest()
        for p in store.rglob("*")
        if p.is_file()
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", required=True, type=Path)
    parser.add_argument(
        "--wvn-git", type=Path, default=ROOT / "crates/wvn-git/target/release/wvn-git"
    )
    args = parser.parse_args()
    store = args.sample / "store"
    before = fingerprint(store)
    with tempfile.TemporaryDirectory(prefix="wvn-git-check-") as directory:
        check_projection(args.wvn_git, store, Path(directory))
    require(before == fingerprint(store), "projection changed the source store")


if __name__ == "__main__":
    main()
