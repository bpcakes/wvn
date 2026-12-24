"""Record both full traversals, typed executions and replay under one input digest."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, redirect_stdout
import io
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
import tempfile

from . import (
    ROOT,
    catalog,
    corpus,
    graph,
    interop,
    kernel_trace,
    language,
    lean,
    oracle,
    projection,
    protocol,
    review,
    sqlite,
    tlc,
    trace_replay,
    trace_spec,
)
from .rings import MACHINES

RESULTS = ROOT / "RESULTS.txt"
TRAVERSALS = (("Primary", tlc.PRIMARY), ("Alternate", tlc.ALTERNATE))


def inventory(suite, pins):
    return (
        f"PASS inventory  {len(suite.areas)} areas, {len(suite.proofs)} Lean files, "
        f"{len(suite.models)} bounded models, {len(pins['obligations'])} obligation groups"
    )


def suite_summary(suite, area=None):
    prefix = f"area {area}  " if area else ""
    controls = sum(len(m.controls) for m in suite.models.values())
    witnesses = sum(len(m.witnesses) for m in suite.models.values())
    return (
        f"PASS {prefix}{len(suite.models)} bounded models, {controls} negative controls,"
        f" {witnesses} reachability witnesses, {len(suite.proofs)} Lean files"
    )


def sqlite_scope(fn):
    if fn not in sqlite.CORE_CHECKS:
        raise RuntimeError("Stage 1 only accepts Ring 0 SQLite observations")
    return "core"


def single_log_totals(suite):
    """Require the complete PS-PROJ-01..08 inventory, with no auxiliary machines."""
    models = [suite.models[k] for k in MACHINES if k in suite.models]
    if not models:
        return
    if set(suite.models) != set(MACHINES) or any(m.projection is None for m in models):
        raise RuntimeError("Incomplete single-log machine or projection inventory")
    local = list(suite.proofs.values())
    if sqlite.CORE_CHECKS != sqlite.CHECKS:
        raise RuntimeError("Missing single-log SQLite experiment")

    states = sum(m.states for m in models)
    edges = sum(m.projection["edges"] for m in models)
    comparisons = sum(m.projection["compared"] for m in models)
    decisions = sum(m.projection["cases"] for m in models)
    negatives = sum(len(m.controls) for m in models)
    witnesses = sum(len(m.witnesses) for m in models)
    yield (
        f"Single-log scope  PS-PROJ-01..08, {len(models)} models, {states:,} states per traversal, "
        f"{comparisons:,}/{edges:,} changing edges compared, {decisions:,} Lean decisions"
    )
    yield (
        f"Single-log scope  {negatives} negative controls, {witnesses} reachability witnesses, "
        f"{len(sqlite.CORE_CHECKS)} core SQLite checks"
    )
    yield (
        f"Single-log scope  {len(local)} Lean files and {sum(len(p.audit) for p in local):,} "
        f"audits in {len(suite.areas)} Ring 0 areas"
    )


def graph_totals(suite):
    yield from single_log_totals(suite)
    states = sum(m.states for m in suite.models.values())
    progress = sum(len(m.progress) for m in suite.models.values())
    yield f"{states:,} distinct states summed over {len(suite.models)} separate positive model graphs per traversal"
    yield f"{progress} configured temporal properties"


def header(pins, digest, traces):
    return [
        f"wvn {pins['version']} formal verification record",
        "RFC SHA-256 " + pins["rfc_sha256"],
        "Glossary SHA-256 " + pins["glossary_sha256"],
        "Protocol SHA-256 " + pins["protocol_sha256"],
        "Vectors SHA-256 " + pins["vectors_sha256"],
        "Input SHA-256 " + digest,
        "Corpus SHA-256 " + corpus.digest(traces),
    ]


def traversal_lines():
    for label, (workers, fp, seed) in TRAVERSALS:
        yield f"PASS {label}   TLC workers {workers}, fingerprint {fp}, seed {seed}"


def validate_summary(lines, suite, pins, rows):
    """Cross-check the human report against the manifest and typed primary paths."""
    cases = {r["id"]: r for r in rows}
    expected = []
    for name, model in suite.models.items():
        expected.append(f"PASS {name}  {model.states:,} distinct states")
        expected.extend(
            corpus.summary(cases[f"{name}.control.{mode}"]) for mode in model.controls
        )
        expected.extend(
            corpus.summary(cases[f"{name}.witness.{goal}"]) for goal in model.witnesses
        )
    reported = [
        v
        for v in lines
        if v.startswith(("  control ", "  reachable "))
        or re.fullmatch(r"PASS \w+  [\d,]+ distinct states", v)
    ]
    if reported != expected:
        raise RuntimeError("Model graph or execution summaries differ from the corpus")

    proofs = [
        f"PASS Lean {name}  {len(p.audit)} axiom reports"
        for name, p in suite.proofs.items()
    ]
    count = sum(len(p.audit) for p in suite.proofs.values())
    proofs.append(f"PASS Lean {count} audited declarations including combined imports")
    if sorted(v for v in lines if v.startswith("PASS Lean ")) != sorted(proofs):
        raise RuntimeError("Incomplete Lean audit evidence")
    sql_cases = [
        v.removeprefix("PASS SQLite ").partition("  ")
        for v in lines
        if v.startswith("PASS SQLite ")
    ]
    labels = [fn.__name__ for fn in sqlite.CHECKS]
    if [key for key, _, _ in sql_cases] != labels or len(set(labels)) != len(labels):
        raise RuntimeError("Incomplete or reordered SQLite evidence")
    for fn, (_, sep, detail) in zip(sqlite.CHECKS, sql_cases, strict=True):
        source, _, claim = detail.partition(" ")
        if not sep or source != sqlite_scope(fn) or not claim.strip():
            raise RuntimeError(
                f"Missing or misclassified SQLite evidence for {fn.__name__}"
            )

    pending = review.Readiness(
        *(
            {k: r[c] for k, r in pins["obligations"].items() if r[c] != "Closed"}
            for c in ("spec", "impl")
        )
    )
    compiled = [
        line for line in lines if line.startswith("PASS native wvn-spec-oracle")
    ]
    if compiled != [lean.NATIVE]:
        raise RuntimeError("Missing or inconsistent native oracle evidence")
    if [v for v in lines if v.startswith("PASS projections ")] != [
        projection.summary(rows)
    ]:
        raise RuntimeError("Missing or stale TLC to Lean projection evidence")
    if [v for v in lines if v.startswith("PASS Safe graph ")] != list(
        graph.summaries(suite)
    ):
        raise RuntimeError("Missing or stale Safe graph comparisons")
    if [v for v in lines if v.startswith("Single-log scope ")] != list(
        single_log_totals(suite)
    ):
        raise RuntimeError("Inconsistent single-log scope")
    status = ("Spec ", "Impl ", "HOLD ", "  Spec ", "  Impl ")
    if [v for v in lines if v.startswith(status)] != list(pending.report()):
        raise RuntimeError("Inconsistent readiness decisions")
    required = [
        *interop.RESULT,
        language.SUCCESS,
        protocol.summary(pins),
        inventory(suite, pins),
        suite_summary(suite),
        *graph_totals(suite),
        trace_spec.summary(rows),
        kernel_trace.summary(rows),
        *traversal_lines(),
        oracle.summary(),
        corpus.replay_summary(rows) + " in formal/traces/corpus.json",
        f"{len(pins['changes'])} mapped RFC lines and "
        f"{sum(map(len, pins['changes'].values()))} checked evidence links",
    ]
    if any(lines.count(item) != 1 for item in required):
        raise RuntimeError("Incomplete inventory, traversal, oracle or replay evidence")


def checked_corpus(pins, digest, suite):
    if not RESULTS.is_file() or not corpus.FILE.is_file():
        raise RuntimeError("Missing verification report or trace corpus")
    raw = corpus.FILE.read_bytes()
    body, sep, checksum = RESULTS.read_bytes().rpartition(b"Record SHA-256 ")
    expected = ("\n".join(header(pins, digest, raw)) + "\n").encode()
    if (
        not sep
        or not body.startswith(expected)
        or checksum != corpus.digest(body).encode() + b"\n"
    ):
        raise RuntimeError("Stale inputs or changed record or corpus")
    lines = body.decode("utf-8").splitlines()
    try:
        rows = corpus.load(raw, suite, pins, digest, tlc.PRIMARY)
    except (ValueError, KeyError, IndexError, TypeError, RecursionError) as err:
        raise RuntimeError("Malformed verification corpus") from err
    validate_summary(lines, suite, pins, rows)
    return raw, rows


def current(pins, digest, suite):
    """The report is the commit marker for the independently hashed JSON."""
    try:
        checked_corpus(pins, digest, suite)
    except (OSError, RuntimeError, UnicodeError):
        return False
    return True


def check_stable(pins, digest):
    review.check_scope(pins)
    if catalog.inputs() != digest or review.load() != pins:
        raise RuntimeError(
            "Inputs changed during verification. Run again on a stable snapshot."
        )


def traversal(alternate, traces):
    # A worker checks only the models against the pinned manifest. The parent
    # audits the proofs, checks SQLite and links the oracle once per record.
    original = catalog.inputs()
    suite = catalog.load()
    tlc.run(suite.models, traces, TRAVERSALS[int(alternate)][1])
    if original != catalog.inputs():
        raise RuntimeError("Stage 1 inputs changed during model checking")
    print("Input SHA-256", original)


def capture(alternate, traces, progress):
    label = TRAVERSALS[int(alternate)][0]
    args = [
        sys.executable,
        "-B",
        "-c",
        "from runner.record import traversal; traversal("
        + repr(bool(alternate))
        + ","
        + repr(bool(traces))
        + ")",
    ]
    # Keep machine data separate from the human-readable trace summaries.
    env = {**os.environ, "WVN_COLLECT_TRACES": "1"}
    rows, output = [], []
    with subprocess.Popen(
        args,
        cwd=ROOT,
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    ) as proc:
        for line in proc.stdout:
            if line.startswith(corpus.PREFIX):
                rows.append(json.loads(line.removeprefix(corpus.PREFIX)))
            else:
                output.append(line)
                if line.startswith("PASS ") and (
                    "distinct states" in line or "combined imports" in line
                ):
                    print(label, line.rstrip(), file=progress, flush=True)
        if proc.wait():
            raise RuntimeError(f"{label} TLC pass failed\n{''.join(output[-60:])}")
    return "".join(output), rows


def outcomes(output):
    """Worker ordering may select a different path to the same named violation."""
    for line in output.splitlines():
        if line.startswith(
            (
                "PASS ",
                "Spec ",
                "Impl ",
                "Tool ",
                "Input SHA-256 ",
                "HOLD ",
                "  Spec ",
                "  Impl ",
            )
        ):
            yield line
        elif line.startswith("  control "):
            yield " ".join(line.split()[:3])
        elif line.startswith("  reachable "):
            yield " ".join(line.split()[:2])


def archive(path, content):
    path.parent.mkdir(exist_ok=True)
    if path.exists() and path.read_bytes() != content:
        path = path.with_stem(f"{path.stem}-{corpus.digest(content)[:16]}")
    if not path.exists():
        with path.open("xb") as f:
            f.write(content)
    if path.read_bytes() != content:
        raise RuntimeError(f"Archived evidence differs from its source at {path}")


def install(pins, digest, suite, report, data):
    """Stage both files. Replace the report last and restore prior files on error.

    A crash between replacements is detectable by --status. No mixed pair
    is accepted. Superseded inputs retain their original evidence.
    """
    check_stable(pins, digest)
    old = RESULTS.read_bytes() if RESULTS.is_file() else None
    prior = corpus.FILE.read_bytes() if corpus.FILE.is_file() else None
    if old is not None and not current(pins, digest, suite):
        match = re.match(
            rb"wvn (v[0-9]+(?:\.[0-9]+)+) formal verification record\n", old
        )
        if not match:
            raise RuntimeError(
                "Unrecognized RESULTS.txt. Preserve it before recording a run."
            )
        version = match[1].decode()
        archive(ROOT / "history" / (version + ".txt"), old)
        if prior is not None:
            archive(ROOT / "history" / (version + "-traces.json"), prior)
    corpus.FILE.parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".record-") as work:
        staged = Path(work)
        replacements = []
        for target, content, previous in (
            (corpus.FILE, data, prior),
            (RESULTS, report, old),
        ):
            src = staged / target.name
            src.write_bytes(content)
            backup = staged / (target.name + ".previous")
            if previous is not None:
                backup.write_bytes(previous)
            replacements.append((src, target, backup))
        check_stable(pins, digest)
        changed = []
        try:
            for src, target, backup in replacements:
                src.replace(target)
                changed.append((target, backup))
            checked_corpus(pins, digest, suite)
            check_stable(pins, digest)
        except BaseException:
            for target, backup in reversed(changed):
                if backup.exists():
                    backup.replace(target)
                else:
                    target.unlink(missing_ok=True)
            raise


def write(pins, digest, suite, remaining, traces):
    print("Running both complete traversals on", pins["version"], digest, flush=True)
    with (
        ExitStack() as lifetime,
        ThreadPoolExecutor(max_workers=2) as pool,
    ):
        runs = [
            pool.submit(capture, alternate, traces, sys.stdout)
            for alternate in (False, True)
        ]
        audit = io.StringIO()
        with redirect_stdout(audit):
            sqlite.run()
            binary = lean.run(suite.proofs, lifetime=lifetime)
        checks = audit.getvalue().splitlines()
        print(*checks, sep="\n", flush=True)
        version, _ = interop.evaluate()
        checks.extend(
            [
                version,
                *interop.RESULT,
                language.SUCCESS,
                protocol.summary(pins),
                inventory(suite, pins),
                suite_summary(suite),
            ]
        )
        check_stable(pins, digest)
        logs, executions, projections = [], [], []
        java, jar = tlc.tools()
        for (label, search), run in zip(TRAVERSALS, runs):
            output, rows = run.result()
            check_stable(pins, digest)
            if "Input SHA-256 " + digest not in output.splitlines():
                raise RuntimeError(f"{label} traversal used a different input")
            corpus.validate_rows(suite, rows)
            # Check the action labels and source positions before graph comparison.
            # The serialized corpus still receives separate semantic TLC replay.
            trace_spec.adapt(suite, rows)
            cases = list(projection.fixtures(rows))
            cases.extend(kernel_trace.oracle_fixtures(suite, rows))
            cases.extend(graph.fixtures(java, jar, suite, search))
            oracle.compare_batches([str(binary)], binary.parent, os.environ, cases)
            projections.append(projection.summary(rows))
            print(label, projections[-1], flush=True)
            for summary in graph.summaries(suite):
                print(label, summary, flush=True)
            print(f"\n{label} traversal\n{output}", flush=True)
            logs.append(output)
            executions.append(rows)
    if list(outcomes(logs[0])) != list(outcomes(logs[1])):
        raise RuntimeError(
            "Named outcomes differ between traversals. Review both logs."
        )

    primary, alternate = executions
    data = corpus.encode(suite, pins, digest, primary, tlc.PRIMARY)
    # Replay every action in the serialized artifact.
    rows = corpus.load(data, suite, pins, digest, tlc.PRIMARY)
    if projection.summary(rows) != projections[0]:
        raise RuntimeError(
            "Recorded projection differs from the primary witness stream"
        )
    replay = trace_replay.run(java, jar, suite, rows)
    trace_replay.validate(
        java, jar, suite, kernel_trace.roundtrip(suite, rows, stutters=True)
    )
    if alternate != primary:
        trace_replay.run(java, jar, suite, alternate)
        trace_replay.validate(
            java, jar, suite, kernel_trace.roundtrip(suite, alternate, stutters=True)
        )
    reviewed = header(pins, digest, data)
    when = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    nclaims = sum(len(v) for v in pins["changes"].values())
    reviewed.extend(
        [
            f"Recorded {when}",
            *remaining.report(),
            f"{len(pins['changes'])} mapped RFC lines and {nclaims} checked evidence links",
            "",
            "Reproduce with python3 formal/check.py --record",
            "Check freshness with python3 formal/check.py --status",
            "Check readiness with --require-spec-complete before Ring 0 Rust or --require-complete for both stages.",
            "See formal/COVERAGE.md for assumptions and formal/STORAGE.md for failure schedules.",
            "Results cover modeled rules and assumptions. Passing this run alone does not clear either stage.",
            "",
            f"Python {sys.version.split()[0]}, SQLite {sqlite3.sqlite_version}, "
            f"{(ROOT / 'lean-toolchain').read_text().strip()}",
            *graph_totals(suite),
        ]
    )
    reviewed.extend(
        line for line in [*checks, *logs[0].splitlines()] if line.startswith("Tool ")
    )
    reviewed.extend(traversal_lines())
    reviewed.extend(
        [
            replay + " in formal/traces/corpus.json",
            trace_spec.summary(rows),
            kernel_trace.summary(rows),
            projections[0],
            *graph.summaries(suite),
            "Both TLC traversals passed every control, witness and graph comparison with one audited native oracle.",
            "All distinct executions were replayed. The corpus contains the primary path for each named case.",
            "",
        ]
    )
    reviewed.extend(
        line
        for line in [*checks, *logs[0].splitlines()]
        if line.startswith(
            ("PASS ", "CONFLICT ", "DIFF ", "  control ", "  reachable ")
        )
    )
    body = ("\n".join(reviewed) + "\n").encode()
    report = body + b"Record SHA-256 " + corpus.digest(body).encode() + b"\n"
    install(pins, digest, suite, report, data)
    print(
        f"PASS current record  {pins['version']}  formal/RESULTS.txt and formal/traces/corpus.json"
    )
