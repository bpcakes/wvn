"""Diagnostic TLC trace adapter for §11.2. See kernel_trace for PS-PROJ-00.

The projected states are inputs. Only the implementation can establish that
they were actually obtained from its concrete state by the reviewed alpha.
"""

import json
from pathlib import Path
import re
import sys

from . import corpus, rings

FIELDS = {
    "v",
    "ordinal",
    "writer_epoch",
    "machine",
    "trace_kind",
    "pre_state_digest",
    "post_state_digest",
    "abstract_projection",
}
PROJECTION = {"tla_sha256", "cfg_sha256", "args", "before", "after"}
STUTTER = frozenset(
    {"CacheHit", "TelemetryFlush", "IdleHeartbeat", "ReadOnlyQuery", "IgnoredNoOpInput"}
)


def pairs(items):
    result = {}
    for key, value in items:
        if key in result:
            raise RuntimeError(f"Duplicate trace field {key!r}")
        result[key] = value
    return result


def scalar(value):
    raise RuntimeError(f"Unsupported JSON number {value}")


def digest(state):
    return corpus.digest(corpus.compact(state).encode("utf-8"))


def action_table(source):
    """Use only the named transitions of the local Next/Work definitions.

    Some modules group steps under Progress or Execution. Rollout and
    AttemptRace wrap Move. An arbitrary state predicate is never a label.
    """
    lines = source.splitlines()
    declared = corpus.declarations(lines)

    def body(key):
        start = declared[key][0]
        end = min((n for n, _ in declared.values() if n > start), default=len(lines) + 1)
        return "\n".join(s.partition("\\*")[0] for s in lines[start - 1 : end - 1]).partition("==")[
            2
        ]

    choices = "\n".join(body(k) for k in ("Next", "Work", "Progress", "Execution") if k in declared)
    names = set(re.findall(r"\b[A-Z]\w*\b", choices)).intersection(declared) - {"Next", "Work"}
    # A finite graph can label a choice by an existential wrapper such
    # as LogAny. TLC witnesses label its body Log and supply the argument.
    # Expose only direct, unary calls with that same bound variable.
    choice = re.compile(r"\\E\s+(\w+)\s+\\in\s+\w+\s*:\s*([A-Z]\w*)\s*\(\s*\1\s*\)")
    for name in tuple(names):
        call = choice.fullmatch(body(name).strip())
        if call and call[2] in declared and declared[call[2]][1] == 1:
            names.add(call[2])
    return {k: declared[k][1] for k in names if "'" in body(k) or re.search(r"\bMove\(", body(k))}


def descriptor(model):
    src = model.path.read_bytes()
    cfg = model.path.with_suffix(".cfg").read_bytes()
    return (
        corpus.digest(src),
        corpus.digest(cfg),
        corpus.variables(model),
        action_table(src.decode("utf-8")),
    )


def coordinates(machine, after, index):
    """Use the log coordinates present in the two writer models. Else use fixture positions."""
    if machine == "LogAppenderMachine":
        return after["len"] - 1, after["epoch"]
    if machine == "FailoverCheckpointMachine":
        return after["len"] - 1, 1 + int(after["serving"])
    return index, 1


def stutter_label(name, label):
    if type(label) is not str:
        return False
    if name in rings.MACHINES:
        return re.fullmatch(r"[a-zA-Z0-9._-]{1,128}", label) is not None
    return label in STUTTER


def event(machine, epoch, position, action, args, before, after, spec, *, stutter=False):
    """Diagnostic external tagging for NDJSON. The tag and payload stay distinct."""
    kind = {"Stutter" if stutter else "Action": action}
    return {
        "machine": machine,
        "v": 1,
        "writer_epoch": epoch,
        "ordinal": position,
        "trace_kind": kind,
        "pre_state_digest": digest(before),
        "post_state_digest": digest(after),
        "abstract_projection": {
            "tla_sha256": spec[0],
            "cfg_sha256": spec[1],
            "args": args,
            "before": before,
            "after": after,
        },
    }


def events(row, spec):
    if row["kind"] != "witness" or row["mode"] != "Safe":
        raise RuntimeError("Only Safe witnesses are positive trace examples")
    name = row["model"]
    steps = row["steps"]
    for i, step in enumerate(steps[1:]):
        pos, epoch = coordinates(name, step["state"], i)
        yield event(
            name, epoch, pos, step["action"], step["args"], steps[i]["state"], step["state"], spec
        )


def example(row, spec):
    return b"".join((corpus.compact(e) + "\n").encode() for e in events(row, spec))


def read_event(raw, suite, specs):
    if not raw.strip():
        raise RuntimeError("Empty KernelTraceEvent")
    obj = json.loads(
        raw.decode("utf-8"), object_pairs_hook=pairs, parse_float=scalar, parse_constant=scalar
    )
    if type(obj) is not dict or set(obj) != FIELDS:
        raise RuntimeError("Expected the eight diagnostic trace fields")
    name, epoch = obj["machine"], obj["writer_epoch"]
    if type(name) is not str or name not in suite.models:
        raise RuntimeError("Unknown TLA+ machine")
    n = obj["ordinal"]
    if (
        type(obj["v"]) is not int
        or obj["v"] != 1
        or type(n) is not int
        or not 0 <= n < (2**63 - 3 if name in rings.MACHINES else 2**63 - 2)
        or type(epoch) is not int
        or not 0 < epoch <= n + 1
    ):
        raise RuntimeError("Invalid trace version, ordinal or writer epoch")
    projection = obj["abstract_projection"]
    if type(projection) is not dict or set(projection) != PROJECTION:
        raise RuntimeError("Expected a complete before/after projection and model identity")
    if name not in specs:
        specs[name] = descriptor(suite.models[name])
    tla, cfg, variables, names = specs[name]
    if (projection["tla_sha256"], projection["cfg_sha256"]) != (tla, cfg):
        raise RuntimeError(f"Stale model identity for {name}")
    before, after = projection["before"], projection["after"]
    for state, field in ((before, "pre_state_digest"), (after, "post_state_digest")):
        if type(state) is not dict or sorted(state) != variables:
            raise RuntimeError(f"Incomplete abstract state for {name}")
        for value in state.values():
            corpus.validate_value(value)
        if digest(state) != obj[field]:
            raise RuntimeError(f"Trace digest mismatch in {field}")
    kind, args = obj["trace_kind"], projection["args"]
    if type(kind) is not dict or set(kind) not in ({"Action"}, {"Stutter"}):
        raise RuntimeError("Expected exactly one Action or Stutter variant")
    stutter = "Stutter" in kind
    action = kind["Stutter" if stutter else "Action"]
    if type(action) is not str or type(args) is not list:
        raise RuntimeError("Invalid action tag or arguments")
    for arg in args:
        corpus.validate_value(arg)
    unchanged = corpus.compact(before) == corpus.compact(after)
    if stutter:
        if not stutter_label(name, action) or not unchanged or args:
            raise RuntimeError(
                "Stutter requires a declared reason, no arguments and identical projected states"
            )
    else:
        if unchanged or names.get(action) != len(args):
            raise RuntimeError(f"Unknown, stuttering or misapplied action {name}.{action}")
        if corpus.compact(args) != corpus.compact(corpus.arguments(name, action, before, after)):
            raise RuntimeError(f"Action arguments do not match {name}.{action}")
    if name in rings.MACHINES[:2] and coordinates(name, after, n) != (n, epoch):
        raise RuntimeError("Trace position disagrees with writer state")
    return name, epoch, n, action, args, before, after, stutter


def parse(stream, suite, specs=None):
    """Each machine starts at Init. A merged stream has one nondecreasing log cursor."""
    if specs is None:
        specs = {}
    groups, previous = {}, (0, 1)
    for number, line in enumerate(stream, 1):
        try:
            name, epoch, n, action, args, before, after, stutter = read_event(line, suite, specs)
            key = name
            if key not in groups:
                groups[key] = dict(
                    model=name,
                    mode="Safe",
                    reverse=True,
                    steps=[dict(state=before, action=None, args=[])],
                )
            steps = groups[key]["steps"]
            pos, writer = previous
            if (
                n < pos
                or epoch < writer
                or epoch - writer > n - pos
                or corpus.compact(before) != corpus.compact(steps[-1]["state"])
            ):
                raise RuntimeError(f"Noncontiguous state or regressing log position for {name}")
            steps.append(dict(state=after, action=action, args=args))
            if stutter:
                steps[-1]["stutter"] = True
            previous = n, epoch
        except (
            RuntimeError,
            ValueError,
            UnicodeError,
            KeyError,
            TypeError,
            IndexError,
            RecursionError,
            OverflowError,
        ) as exc:
            raise RuntimeError(f"Invalid KernelTraceEvent on line {number}: {exc}") from exc
    if not groups:
        raise RuntimeError("Empty KernelTraceEvent stream")
    return list(groups.values())


def adapt(suite, rows):
    """Round-trip the actual positive traces before they are constrained in TLC."""
    specs, result = {}, []
    for row in rows:
        if row["mode"] != "Safe":
            result.append(row)
            continue
        name = row["model"]
        if name not in specs:
            specs[name] = descriptor(suite.models[name])
        raw = example(row, specs[name])
        (projected,) = parse(raw.splitlines(keepends=True), suite, specs)
        expected = [{k: s[k] for k in ("state", "action", "args")} for s in row["steps"]]
        if corpus.compact(projected["steps"]) != corpus.compact(expected):
            raise RuntimeError(f"Lossy KernelTraceEvent round trip for {row['id']}")
        result.append({**row, **projected})
    return result


def summary(rows):
    safe = [r for r in rows if r["mode"] == "Safe"]
    return (
        f"PASS TraceSpec  {len(safe)} Safe paths, "
        f"{sum(len(r['steps']) - 1 for r in safe)} projected transitions"
    )


def load(path, suite):
    if path == "-":
        return parse(sys.stdin.buffer, suite)
    with Path(path).open("rb") as stream:
        return parse(stream, suite)
