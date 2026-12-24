"""Lossless, typed TLC traces. Refuse missing steps, partial states and unknown value syntax."""
import hashlib
import json
from pathlib import Path
import re
import sys

from . import ROOT


FILE = ROOT / "traces" / "corpus.json"
FORMAT = "wvn.tlc-traces/1"
PREFIX = "WVN_TLC_ROW "
HEADER = re.compile(r"^State (\d+): <([^>\n]+)>$", re.M)
LOCATION = re.compile(r"(\w+) line (\d+), col (\d+) to line (\d+), col (\d+) of module (\w+)")
IDENT = re.compile(r"[a-zA-Z_]\w*", re.ASCII)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=False, allow_nan=False)


class Value:
    """Parse TLC values as data. No eval, source fragments or textual fallback."""
    def __init__(self, source):
        self.rest = source.strip()

    def take(self, token):
        if self.rest.startswith(token):
            self.rest = self.rest[len(token):].lstrip()
            return True
        return False

    def need(self, token):
        if not self.take(token):
            raise RuntimeError(f"Expected {token} in TLC value near {self.rest[:60]!r}")

    def pop(self):
        for token, flag in (("FALSE", False), ("TRUE", True)):
            if self.take(token):
                return flag
        if self.rest.startswith('"'):
            value, end = json.JSONDecoder().raw_decode(self.rest)
            self.rest = self.rest[end:].lstrip()
            return value
        number = re.match(r"-?\d+", self.rest)
        if number:
            lo = int(number[0])
            self.need(number[0])
            if not self.take(".."):
                return lo
            hi = re.match(r"-?\d+", self.rest)
            if hi:
                self.need(hi[0])
                return {"interval": [lo, int(hi[0])]}
        for start, end, tag in (("<<", ">>", "tuple"), ("{", "}", "set")):
            if self.take(start):
                items = []
                if not self.take(end):
                    while True:
                        items.append(self.pop())
                        if self.take(end):
                            break
                        self.need(",")
                return {tag: items}
        if self.take("["):
            fields = {}
            while True:
                field = IDENT.match(self.rest)
                if not field or field[0] in fields:
                    raise RuntimeError("Missing or repeated TLC record field")
                self.need(field[0])
                self.need("|->")
                fields[field[0]] = self.pop()
                if self.take("]"):
                    return {"record": fields}
                self.need(",")
        raise RuntimeError(f"Unrecognized TLC value {self.rest[:60]!r}")

    def parse(self):
        result = self.pop()
        if self.rest:
            raise RuntimeError(f"Trailing data after TLC value {self.rest[:60]!r}")
        return result


def variables(model):
    source = model.path.read_text(encoding="utf-8")
    found = re.findall(r"^VARIABLES?\s+([a-zA-Z_]\w*(?:\s*,\s*[a-zA-Z_]\w*)*)", source, re.M)
    if len(found) != 1:
        raise RuntimeError(f"Expected one variable list in {model.path.name}")
    return sorted(re.split(r"\s*,\s*", found[0]))


# TLC's human-readable header omits existential action arguments. Each
# field below changes at exactly the key bound by the named action.
# Replay invokes that action with the recovered values and also checks Next.
KEYS = {
    "Broadcast": dict(Sync="synced", Apply="projected", Reserve="staged", Deliver="sent"),
    "DeleteRestore": dict(Log="due", Mirror="intent", Send="issued", Complete="applied",
                          Record="definitive", Timeout="lost"),
    "Dispatch": dict(SyncControl="sync"),
    "FrameBatch": dict(External="head"),
    "Hydration": dict(Revoke="revoked", Authorize="phase", Stream="phase", Release="phase"),
    "PendingOwner": dict(Scrub="fenced"),
    "Plans": dict(Observe="observedEmpty", Admit="pending", Recover="workers", Close="done"),
    "ProjectionCut": dict(Win="journal", Project="applied", Replay="cursor"),
    "Promotion": dict(Acquire="owner"),
    "ReopenSuffix": dict(Sync="log", Apply="cursor", Finalize="finalized"),
    "RestoreVector": dict(Deliver="sent", Read="scan", Sync="synced", Close="barrier"),
    "TreeStage": dict(Put="sent"),
}


def members(value):
    if "interval" in value:
        lo, hi = value["interval"]
        if hi - lo > 4096:
            raise RuntimeError("Unexpected action argument interval")
        return set(range(lo, hi + 1))
    return set(value["set"])


def arguments(name, action, before, after):
    if (name, action) == ("Hydration", "Fetch"):
        return [after["leader"]]
    key = KEYS.get(name, {}).get(action)
    if not key:
        return []
    a, b = before[key], after[key]
    if "record" in a:
        changes = [k for k, v in a["record"].items() if b["record"][k] != v]
    else:
        changes = list(members(a) ^ members(b))
    if len(changes) != 1:
        raise RuntimeError(f"Ambiguous input for {name}.{action}")
    if (name, action) == ("ReopenSuffix", "Sync"):
        changes.append(b["record"][changes[0]]["tuple"][-1])
    return changes


def parse_trace(model, mode, predicate, output):
    name = model.path.stem
    kind = "witness" if mode == "Safe" else "control"
    label = predicate if kind == "witness" else mode
    key = f"{name}.{kind}.{label}"
    if output.count(f"Error: Invariant {predicate} is violated.") != 1:
        raise RuntimeError(f"Missing named terminal violation for {key}")
    blocks = list(HEADER.finditer(output))
    if len(blocks) < 2 or len(blocks) != len(re.findall(r"^State ", output, re.M)):
        raise RuntimeError(f"Missing or incomplete TLC state sequence for {key}")
    steps = []
    fields = variables(model)
    for i, block in enumerate(blocks):
        if int(block[1]) != i + 1:
            raise RuntimeError(f"Noncontiguous trace for {key}")
        if i == 0:
            if block[2] != "Initial predicate":
                raise RuntimeError(f"Missing initial state for {key}")
            step = {"action": None}
        else:
            origin = LOCATION.fullmatch(block[2])
            if not origin or origin[6] != name:
                raise RuntimeError(f"Missing action or foreign module in {key}")
            step = {"action": origin[1], "source": [int(v) for v in origin.groups()[1:5]]}
        stop = blocks[i+1].start() if i+1 < len(blocks) else len(output)
        body = output[block.end():stop].strip()
        if i == len(blocks)-1:
            body, sep, _ = body.partition("\n\n")
            if not sep:
                raise RuntimeError(f"Truncated TLC trace for {key}")
        state = {}
        for assignment in re.split(r"^/\\ ", body, flags=re.M):
            if not assignment.strip():
                continue
            field, sep, raw = assignment.partition(" = ")
            if not sep or field in state:
                raise RuntimeError(f"Malformed or duplicate assignment in {key}")
            state[field] = Value(raw).parse()
        if sorted(state) != fields:
            raise RuntimeError(f"{key} state {i+1} has incomplete variable coverage")
        step["args"] = arguments(name, step["action"], steps[-1]["state"], state) if i else []
        step["state"] = state
        steps.append(step)
    return dict(id=key, model=name, kind=kind, mode=mode, predicate=predicate, steps=steps)


def summary(row):
    """The report and corpus must name the same ordered actions."""
    actions = " -> ".join(step["action"] for step in row["steps"][1:])
    label = "reachable" if row["kind"] == "witness" else "control " + row["mode"]
    return f'  {label}  {row["predicate"]}  {actions}'


def replay_summary(rows):
    states = sum(len(row["steps"]) for row in rows)
    return f"PASS TLC replay  {len(rows)} executions, {states} states, {states-len(rows)} transitions"


def expected(suite):
    rows = {}
    for name, model in suite.models.items():
        for mode, predicate in model.controls.items():
            rows[f"{name}.control.{mode}"] = (name, "control", mode, predicate)
        for goal in model.witnesses:
            rows[f"{name}.witness.{goal}"] = (name, "witness", "Safe", goal)
    return rows


def inventory(suite):
    return {name: {"variables": variables(m), "tla_sha256": digest(m.path.read_bytes()),
                   "cfg_sha256": digest(m.path.with_suffix(".cfg").read_bytes())}
            for name, m in suite.models.items()}


def validate_value(v):
    if type(v) in (str, int, bool):
        return
    if isinstance(v, dict) and len(v) == 1:
        tag, items = next(iter(v.items()))
        if tag in {"tuple", "set"} and isinstance(items, list):
            if tag == "set" and len({compact(t) for t in items}) != len(items):
                raise RuntimeError("Duplicate TLC set element")
            for x in items:
                validate_value(x)
            return
        if tag == "record" and isinstance(items, dict) and items and all(IDENT.fullmatch(k) for k in items):
            for x in items.values():
                validate_value(x)
            return
        if tag == "interval" and isinstance(items, list) and len(items) == 2 and all(type(x) is int for x in items):
            return
    raise RuntimeError("Unsupported or corrupt typed TLC value")


def declarations(lines):
    # TLC points at an operator's body, either after == or on the next line.
    pattern = re.compile(r"^(\w+)(?:\s*\(([^)]*)\))?\s*==")
    result = {}
    for i, line in enumerate(lines, 1):
        m = pattern.match(line)
        if m:
            result[m[1]] = (i, len(m[2].split(",")) if m[2] else 0)
    return result


def validate_rows(suite, rows):
    pending = expected(suite)
    metadata = inventory(suite)
    sources = {n: m.path.read_text(encoding="utf-8").splitlines() for n, m in suite.models.items()}
    actions = {n: declarations(lines) for n, lines in sources.items()}
    if not isinstance(rows, list):
        raise RuntimeError("Expected an array of trace executions")
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"id", "model", "kind", "mode", "predicate", "steps"}:
            raise RuntimeError("Unexpected trace record shape")
        key = row["id"]
        identity = row["model"], row["kind"], row["mode"], row["predicate"]
        if not isinstance(key, str) or pending.pop(key, None) != identity:
            raise RuntimeError(f"Unknown, mismatched or duplicate trace {key}")
        lines = sources[row["model"]]
        steps = row["steps"]
        if not isinstance(steps, list) or len(steps) < 2:
            raise RuntimeError(f"Empty trace {key}")
        for i, step in enumerate(steps):
            fields = {"action", "state", "args"} | ({"source"} if i else set())
            if not isinstance(step, dict) or set(step) != fields or (not i and step["action"] is not None):
                raise RuntimeError(f"Invalid step for {key} at {i}")
            if not isinstance(step["state"], dict) or sorted(step["state"]) != metadata[row["model"]]["variables"]:
                raise RuntimeError(f"Missing state fields for {key} at {i}")
            for value in step["state"].values():
                validate_value(value)
            args = arguments(row["model"], step["action"], steps[i-1]["state"], step["state"]) if i else []
            if compact(step["args"]) != compact(args):
                raise RuntimeError(f"Action arguments do not match {key} at {i}")
            if i:
                start, col, end, last = step["source"]
                declared, arity = actions[row["model"]].get(step["action"], (0, -1))
                if not (all(type(v) is int for v in step["source"])
                        and 1 <= start <= end <= len(lines) and 1 <= col <= len(lines[start-1])
                        and 1 <= last <= len(lines[end-1]) and (start, col) <= (end, last)
                        and start in (declared, declared+1) and len(args) == arity):
                    raise RuntimeError(f"Invalid transition location or arity for {key} at {i}")
    if pending:
        raise RuntimeError(f"Missing TLC traces {sorted(pending)[:3]}")
    return metadata


def by_id(rows):
    """The exported corpus and the witness decision stream use the same order."""
    return sorted(rows, key=lambda row: row["id"])


def encode(suite, pins, inputs, rows, search):
    models = validate_rows(suite, rows)
    workers, fingerprint, seed = map(int, search)
    header = dict(format=FORMAT, revision=pins["version"], input_sha256=inputs, models=models,
                  traversal=dict(workers=workers, fingerprint=fingerprint, seed=seed))
    # One line per complete execution keeps diffs local to the changed traces.
    lines = ",\n".join(compact(r) for r in by_id(rows))
    return (compact(header)[:-1] + ',"traces":[\n' + lines + '\n]}\n').encode("utf-8")


def load(raw, suite, pins, inputs, search):
    rows = json.loads(raw)["traces"]
    if raw != encode(suite, pins, inputs, rows, search):
        raise RuntimeError("Trace corpus differs from the reviewed models, input or traversal")
    return rows


def export(destination, data):
    if destination == "-":
        sys.stdout.buffer.write(data)
        return
    path = Path(destination).expanduser()
    with path.open("xb") as stream:
        stream.write(data)
    print(f"Exported {FILE.name} to {path}  SHA-256 {digest(data)}")
