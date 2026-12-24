"""Check positive graphs, named counterexamples and reachability witnesses."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from . import MISE, corpus, find_tool, homebrew_executable

PRIMARY = ("1", "0", "1")
ALTERNATE = ("2", "7", "7411")


def run_tlc(java, jar, model, config, expected=None, traces=False, search=PRIMARY):
    name = model.path.stem
    workers, fingerprint, seed = search
    with tempfile.TemporaryDirectory(prefix="wvn-tlc-") as work:
        model.install(work)
        (Path(work) / (name + ".cfg")).write_text(config, encoding="utf-8")
        command = [
            java,
            "-Xmx512m",
            "-XX:+UseParallelGC",
            "-Djava.io.tmpdir=" + work,
            "-cp",
            jar,
            "tlc2.TLC",
            "-workers",
            workers,
            "-fp",
            fingerprint,
            "-seed",
            seed,
            name,
        ]
        proc = subprocess.run(
            command,
            cwd=work,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=120,
        )
    out = proc.stdout
    if expected is None:
        count = re.search(
            r"([\d,]+) distinct states found, 0 states left on queue", out
        )
        if proc.returncode or not count or "No error has been found." not in out:
            raise RuntimeError(f"{name} failed or did not finish\n{out}")
        total = int(count[1].replace(",", ""))
        if total != model.states:
            raise RuntimeError(
                f"Review the {name} state count and scope. Expected {model.states:,}, got {total:,}"
            )
        return f"PASS {name}  {total:,} distinct states"
    if proc.returncode != 12:
        raise RuntimeError(f"{name} expected a trace violating {expected}\n{out}")
    mode = re.findall(r'^CONSTANT Mode = "(\w+)"$', config, re.M)
    if len(mode) != 1:
        raise RuntimeError(f"Unknown control mode for {name}")
    row = corpus.parse_trace(model, mode[0], expected, out)
    lines = [corpus.summary(row)]
    if traces:
        lines.append(out[out.index("State 1:") :].rstrip())
    if os.getenv("WVN_COLLECT_TRACES") == "1":
        lines.append(corpus.PREFIX + corpus.compact(row))
    return "\n".join(lines)


def tools():
    java_home = os.environ.get("JAVA_HOME")
    java = find_tool(
        "JAVA",
        Path(java_home) / "bin/java" if java_home else None,
        MISE / "java/temurin-25/bin/java",
        homebrew_executable("openjdk", "java"),
        "java",
    )
    jar = find_tool("TLA2TOOLS_JAR", MISE / "http-tla2tools/1.7.4/tla2tools.jar")
    return java, jar


def check_model(java, jar, model, traces, search):
    config = model.path.with_suffix(".cfg").read_text(encoding="utf-8")
    outputs = [run_tlc(java, jar, model, config, search=search)]
    for mode, invariant in model.controls.items():
        weakened = config.replace('CONSTANT Mode = "Safe"', f'CONSTANT Mode = "{mode}"')
        outputs.append(run_tlc(java, jar, model, weakened, invariant, traces, search))
    for witness in model.witnesses:
        cfg = config + "\nINVARIANT " + witness + "\n"
        outputs.append(run_tlc(java, jar, model, cfg, witness, traces, search))
    return "\n".join(outputs)


def run(models, traces=False, search=PRIMARY):
    if not models:
        return
    java, jar = tools()
    runtime = subprocess.check_output(
        [java, "-version"], text=True, stderr=subprocess.STDOUT, timeout=30
    ).splitlines()
    print("Tool Java", runtime[0], flush=True)
    print(
        "Tool tla2tools.jar SHA-256",
        hashlib.sha256(Path(jar).read_bytes()).hexdigest(),
        flush=True,
    )
    # Each JVM runs in a private directory. Keep output in catalog order.
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [
            pool.submit(check_model, java, jar, m, traces, search)
            for m in models.values()
        ]
        for job in jobs:
            print(job.result(), flush=True)
