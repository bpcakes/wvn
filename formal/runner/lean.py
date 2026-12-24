"""Build a dependency-ordered set of Lean modules in a clean, flat import path."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import ExitStack
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import ROOT, find_tool, interop, oracle


def audit_reports(module, expected, output):
    reports = re.findall(
        r"^'([\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
        output,
        re.MULTILINE,
    )
    if {n for n, _ in reports} != expected or len(reports) != len(expected):
        raise RuntimeError(f"Missing or unexpected reports for {module}\n{output}")
    for name, ax in reports:
        if set(filter(None, re.split(r",\s*", ax))) - {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }:
            raise RuntimeError(f"Unexpected dependencies for {name}: {ax}")


NATIVE = "PASS native wvn-spec-oracle  verified all CBOR and stream cases"


def executable():
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    cache = Path.home() / "Library/Caches/wvn-formal" / f"lean-{version}-darwin_aarch64"
    # Keep a full distribution beside an existing interpreter-only cache.
    native = cache.parent / "native" / cache.name
    return version, find_tool("LEAN", native / "bin/lean", cache / "bin/lean", "lean")


def order(proofs, build_step):
    """Submit a module only after every local import has a checked interface."""
    pending = {}
    dag = TopologicalSorter({name: proof.imports for name, proof in proofs.items()})
    dag.prepare()
    with ThreadPoolExecutor(max_workers=min(5, os.cpu_count() or 1)) as workers:
        while dag.is_active():
            for name in dag.get_ready():
                pending[workers.submit(build_step, name, proofs[name])] = name
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                future.result()
                dag.done(pending.pop(future))


def run(proofs, *, serve=False, destination=None, extra=(), lifetime=None):
    """Build once. A recording session may retain its own temporary build.

    An explicit user destination is always separate from the source tree.
    No binary needs to be exported to compare the two traversals.
    """
    if not proofs:
        return
    version, lean = executable()
    actual = subprocess.check_output(
        [lean, "--version"], cwd=ROOT, text=True, timeout=30
    )
    if f"version {version}," not in actual:
        raise RuntimeError(f"Expected Lean {version}, got {actual.strip()}")
    if not serve:
        print("Tool", actual.strip(), flush=True)
    native = "Oracle" in proofs
    if lifetime is not None and (destination is not None or serve or not native):
        raise RuntimeError("Only a verification session can retain the native build")
    if (destination is not None or serve) and not native:
        raise RuntimeError("The oracle module is missing")
    if destination is not None:
        target = Path(destination).expanduser().absolute()
        if (
            target.exists()
            or target.is_symlink()
            or target.resolve().is_relative_to(ROOT.resolve())
        ):
            raise RuntimeError("Use a new oracle output path outside formal/")
        if not target.parent.is_dir():
            raise RuntimeError("Missing oracle output directory")
    if native:
        leanc = find_tool("LEANC", Path(lean).with_name("leanc"), "leanc")

    with (
        ExitStack() as cleanup,
        ThreadPoolExecutor(max_workers=1) as vectors,
    ):
        # The independent histories need only pinned source bytes. Construct
        # them during the clean native build, once per verification process.
        history = vectors.submit(interop.prepared) if native and not serve else None
        owner = lifetime if lifetime is not None else cleanup
        build = owner.enter_context(tempfile.TemporaryDirectory(prefix="wvn-lean-"))
        temp = Path(build)
        env = {**os.environ, "LEAN_PATH": build}

        def compile_in(directory, args, stdin=None):
            proc = subprocess.run(
                [lean, "-DwarningAsError=true", *args],
                input=stdin,
                cwd=directory,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=240,
            )
            if proc.returncode:
                raise RuntimeError(proc.stdout)
            return proc.stdout

        def native_step(*args):
            proc = subprocess.run(
                [leanc, "-O1", *args],
                cwd=temp,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=600,
            )
            if proc.returncode:
                raise RuntimeError(f"Native compiler failed\n{proc.stdout}")

        def build_step(name, proof):
            args = ["-o", str(temp / (name + ".olean"))]
            if native:
                args.extend(["-c", str(temp / (name + ".c"))])
            output = compile_in(proof.path.parent, [*args, proof.path.name])
            expected = {proof.namespace + "." + n for n in proof.audit}
            audit_reports(name, expected, output)
            if native:
                native_step("-c", name + ".c", "-o", name + ".o")

        order(proofs, build_step)
        audited = set()
        for name, proof in proofs.items():
            audited.update(proof.namespace + "." + n for n in proof.audit)
            if not serve:
                print(f"PASS Lean {name}  {len(proof.audit)} axiom reports", flush=True)

        combined = "".join(f"import {name}\n" for name in proofs)
        combined += "".join(f"#print axioms {n}\n" for n in sorted(audited))
        audit_reports(
            "combined imports", audited, compile_in(ROOT, ["--stdin"], combined)
        )
        if not serve:
            print(
                f"PASS Lean {len(audited)} audited declarations including combined imports",
                flush=True,
            )
        if not native:
            return

        main = temp / "OracleMain.lean"
        main.write_text("import Oracle\ndef main := Wvn.Oracle.run\n", encoding="utf-8")
        compile_in(temp, ["-c", "OracleMain.c", main.name])
        binary = temp / "wvn-spec-oracle"
        native_step(
            "-o", binary.name, "OracleMain.c", *(name + ".o" for name in proofs)
        )
        command = [str(binary)]
        if serve:
            subprocess.run(command, cwd=temp, env=env, check=True)
            return
        history.result()
        oracle.verify(command, temp, env, extra)
        print(NATIVE, flush=True)
        if lifetime is not None:
            return binary
        if destination is not None:
            with binary.open("rb") as src, target.open("xb") as dst:
                shutil.copyfileobj(src, dst)
            target.chmod(0o755)
            print("Built", target, flush=True)
