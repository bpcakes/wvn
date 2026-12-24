"""Replay each exported finite execution against the actual TLA+ module."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile

from . import corpus, trace_spec


def expression(value):
    """Emit only the typed finite value language produced by corpus.Value."""
    if type(value) is int:
        return str(value)
    if type(value) is bool:
        return "TRUE" if value else "FALSE"
    if isinstance(value, str):
        return json.dumps(value, ensure_ascii=False)
    if not isinstance(value, dict) or len(value) != 1:
        raise RuntimeError(f"Unrecognized trace value {value!r}")
    key, content = next(iter(value.items()))
    if key == "record" and all(corpus.IDENT.fullmatch(k) for k in content):
        return (
            "["
            + ",".join(k + " |-> " + expression(v) for k, v in content.items())
            + "]"
        )
    if key == "interval" and len(content) == 2 and all(type(n) is int for n in content):
        return f"({content[0]}..{content[1]})"
    if key in {"set", "tuple"} and isinstance(content, list):
        start, end = ("{", "}") if key == "set" else ("<<", ">>")
        return start + ",".join(map(expression, content)) + end
    raise RuntimeError(f"Unsupported TLC constructor {key!r}")


def select(index, choices):
    return (
        "(CASE "
        + "\n      [] ".join(
            f"{index} = {i} -> ({v})" for i, v in enumerate(choices, 1)
        )
        + ")"
    )


def wrapper(model, rows):
    """Constrain concrete variables first. Check both the named action and Next.

    A unique (trace number, step number) prevents state merging. Any rejected
    initial value or impossible edge therefore lowers the required state count.
    The terminal predicate must hold up to, but excluding, the final state.
    """
    src = model.path.read_text(encoding="utf-8")
    initial = re.search(r"^Spec\s*==\s*(\w+)\s*/\\\s*\[\]\[Next\]_", src, re.M)
    if not initial:
        raise RuntimeError(f"Unrecognized initial predicate for {model.path.name}")
    fields = corpus.variables(model)
    header = [
        "---- MODULE TraceReplay ----",
        "EXTENDS Integers, Sequences, FiniteSets",
        "VARIABLES replayId, replayPos, " + ", ".join(fields),
    ]
    instances, data, starts, transitions, goals = {}, [], [], [], []
    for row in rows:
        mode = row["mode"]
        if mode not in instances:
            alias = f"Model{len(instances)}"
            instances[mode] = alias
            header.append(
                f"{alias} == INSTANCE {model.path.stem} WITH Mode <- {expression(mode)}"
            )
        alias = instances[mode]
        steps = row["steps"]
        values = [
            "<<" + ",".join(expression(s["state"][k]) for k in fields) + ">>"
            for s in steps
        ]
        data.append("<<" + ",\n".join(values) + ">>")
        starts.append(f"{alias}!{initial[1]}")
        actions = []
        for step in steps[1:]:
            if row.get("reverse") and step.get("stutter"):
                if (
                    not trace_spec.stutter_label(model.path.stem, step["action"])
                    or step["args"]
                ):
                    raise RuntimeError("Unknown or misapplied Stutter reason")
                actions.append("UNCHANGED <<" + ", ".join(fields) + ">>")
                continue
            args = step["args"]
            params = "(" + ",".join(map(expression, args)) + ")" if args else ""
            relation = f"{alias}!Next /\\ {alias}!{step['action']}{params}"
            if row.get("reverse"):
                # Different JSON encodings can denote the same TLA+ set.
                # A visible edge has to change the abstract value itself.
                relation += " /\\ ~(UNCHANGED <<" + ", ".join(fields) + ">>)"
            actions.append(relation)
        transitions.append(select("replayPos", actions))
        checks = []
        if "predicate" in row:
            checks.append(
                f"((replayPos < Len(replayData[replayId])) = {alias}!{row['predicate']})"
            )
        if row.get("reverse"):
            if mode != "Safe":
                raise RuntimeError("Reverse traces must use Safe semantics")
            invariants = sorted({"TypeOK", *model.controls.values(), *model.invariants})
            checks.extend(f"{alias}!{key}" for key in invariants)
        goals.append(" /\\ ".join(checks))
    binds = [
        f"  /\\ {k} = replayData[replayId][replayPos][{i}]"
        for i, k in enumerate(fields, 1)
    ]
    return "\n".join(
        [
            *header,
            "replayData == <<" + ",\n".join(data) + ">>",
            "ReplayValues ==",
            *binds,
            "ReplayInit ==",
            "  /\\ replayId \\in DOMAIN replayData /\\ replayPos = 1",
            "  /\\ ReplayValues",
            "  /\\ " + select("replayId", starts),
            "ReplayNext ==",
            "  /\\ replayPos < Len(replayData[replayId])",
            "  /\\ UNCHANGED replayId /\\ replayPos' = replayPos+1",
            *[
                f"  /\\ {k}' = replayData[replayId][replayPos+1][{i}]"
                for i, k in enumerate(fields, 1)
            ],
            "  /\\ " + select("replayId", transitions),
            "ReplayOutcome == " + select("replayId", goals),
            "====",
            "",
        ]
    )


def replay(java, jar, model, rows):
    expected = sum(len(row["steps"]) for row in rows)
    with tempfile.TemporaryDirectory(prefix="wvn-replay-") as work:
        root = Path(work)
        model.install(root)
        (root / "TraceReplay.tla").write_text(wrapper(model, rows), encoding="utf-8")
        (root / "TraceReplay.cfg").write_text(
            "INIT ReplayInit\nNEXT ReplayNext\nINVARIANT ReplayOutcome\nCHECK_DEADLOCK FALSE\n",
            encoding="utf-8",
        )
        proc = subprocess.run(
            [
                java,
                "-Xmx512m",
                "-XX:+UseParallelGC",
                "-Djava.io.tmpdir=" + work,
                "-cp",
                jar,
                "tlc2.TLC",
                "-workers",
                "1",
                "-fp",
                "3",
                "-seed",
                "1",
                "TraceReplay",
            ],
            cwd=work,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=180,
        )
    results = re.search(
        r"([\d,]+) distinct states found, 0 states left on queue", proc.stdout
    )
    if (
        proc.returncode
        or not results
        or int(results[1].replace(",", "")) != expected
        or "No error has been found." not in proc.stdout
    ):
        raise RuntimeError(
            f"Replay failed for {model.path.name}, expected {expected} states\n"
            + proc.stdout[-2000:]
        )


def validate(java, jar, suite, rows):
    """Check finite reverse streams under Safe semantics and every safety invariant."""
    grouped = {}
    for row in rows:
        if not row.get("reverse") or row["mode"] != "Safe" or "predicate" in row:
            raise RuntimeError("Expected finite TraceSpec streams")
        grouped.setdefault(row["model"], []).append(row)
    if not grouped:
        raise RuntimeError("Missing TraceSpec streams")
    for name, traces in grouped.items():
        replay(java, jar, suite.models[name], traces)
    print(trace_spec.summary(rows), flush=True)


def run(java, jar, suite, rows):
    corpus.validate_rows(suite, rows)
    grouped = {name: [] for name in suite.models}
    for row in trace_spec.adapt(suite, rows):
        grouped[row["model"]].append(row)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [
            pool.submit(replay, java, jar, m, grouped[name])
            for name, m in suite.models.items()
        ]
        for job in jobs:
            job.result()
    line = corpus.replay_summary(rows)
    print(line, flush=True)
    print(trace_spec.summary(rows), flush=True)
    return line
