"""Eight-field PS-PROJ-00 events, using a review profile for abstract_projection.

Each stream describes one execution. The profile uses a map of full states,
action arguments and local model hashes. Digest commits to the deterministic
CBOR of one abstract state. Hex is a JSON transport convention for bstr.
The companion leaves the projection encoding and digest preimage open.
"""

import hashlib
import json
from pathlib import Path
import re
import sys

from . import corpus, rings, trace_spec
from .wire import decode, encode, require

REASONS = tuple(sorted(trace_spec.STUTTER))
WIDTH = {1: 32, 2: 48, 3: 64}


def digest(state, algorithm=2):
    raw = encode(state)
    if algorithm == 1:
        try:
            from blake3 import blake3
        except ImportError as exc:
            raise RuntimeError("Blake3_256 traces require the Python blake3 package") from exc
        return [1, blake3(raw).hexdigest()]
    require(algorithm in (2, 3), "Unknown trace digest algorithm")
    return [algorithm, (hashlib.sha384 if algorithm == 2 else hashlib.sha512)(raw).hexdigest()]


def raw_digest(value):
    require(type(value) is list and len(value) == 2, "Expected Digest")
    alg, hex_text = value
    require(
        type(alg) is int
        and alg in WIDTH
        and type(hex_text) is str
        and len(hex_text) == 2 * WIDTH[alg]
        and re.fullmatch(r"[a-f0-9]+", hex_text),
        "Invalid Digest",
    )
    return [alg, bytes.fromhex(hex_text)]


def cbor(row):
    require(type(row) is list and len(row) == 8, "Expected eight KernelTraceEvent fields")
    raw = encode([*row[:5], raw_digest(row[5]), raw_digest(row[6]), row[7]])
    decode(raw, depth_limit=32)
    return raw


def diagnostic(row):
    cbor(row)
    v, n, epoch, machine, tag, pre, post, projection = row
    require(type(machine) is str and machine in rings.MACHINES, "Expected a Ring 0 projection")
    require(
        type(tag) is list
        and len(tag) == 2
        and type(tag[0]) is int
        and tag[0] in (0, 1)
        and type(tag[1]) is str
        and re.fullmatch(r"[a-zA-Z0-9._-]{1,128}", tag[1]),
        "Invalid TraceKind",
    )
    require(
        type(projection) is dict and projection.keys() == trace_spec.PROJECTION,
        "Invalid abstract_projection",
    )
    before, after = projection["before"], projection["after"]
    require(type(before) is dict and type(after) is dict, "Expected projected states")
    require(
        digest(before, pre[0]) == pre and digest(after, post[0]) == post, "Bad state commitment"
    )
    return dict(
        v=v,
        ordinal=n,
        writer_epoch=epoch,
        machine=machine,
        trace_kind={("Action", "Stutter")[tag[0]]: tag[1]},
        pre_state_digest=trace_spec.digest(before),
        post_state_digest=trace_spec.digest(after),
        abstract_projection=projection,
    )


def positional(event, algorithm=2):
    projection = event["abstract_projection"]
    [(kind, label)] = event["trace_kind"].items()
    return [
        1,
        event["ordinal"],
        event["writer_epoch"],
        event["machine"],
        [{"Action": 0, "Stutter": 1}[kind], label],
        digest(projection["before"], algorithm),
        digest(projection["after"], algorithm),
        projection,
    ]


def fixtures(row, suite, *, stutters=False, offset=0, algorithm=2):
    name = row["model"]
    require(name in rings.MACHINES, "Use the diagnostic format for auxiliary models")
    spec = trace_spec.descriptor(suite.models[name])
    actions = list(trace_spec.events(row, spec))
    for i, step in enumerate(row["steps"]):
        if i:
            yield positional(actions[i - 1], algorithm)
        if stutters:
            state = step["state"]
            pos, epoch = trace_spec.coordinates(name, state, max(0, i - 1))
            reason = REASONS[(offset + i) % len(REASONS)]
            idle = trace_spec.event(name, epoch, pos, reason, [], state, state, spec, stutter=True)
            yield positional(idle, algorithm)


def example(row, suite):
    return b"".join((corpus.compact(x) + "\n").encode() for x in fixtures(row, suite))


def parse(stream, suite, specs=None):
    def events():
        for i, line in enumerate(stream, 1):
            try:
                row = json.loads(
                    line.decode("utf-8"),
                    object_pairs_hook=trace_spec.pairs,
                    parse_float=trace_spec.scalar,
                    parse_constant=trace_spec.scalar,
                )
                yield corpus.compact(diagnostic(row)).encode()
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
                raise RuntimeError(f"Bad positional trace at line {i}: {exc}") from exc

    return trace_spec.parse(events(), suite, specs)


def load(path, suite):
    if path == "-":
        return parse(sys.stdin.buffer, suite)
    with Path(path).open("rb") as stream:
        return parse(stream, suite)


def roundtrip(suite, rows, *, stutters=False):
    specs, paths = {}, []
    for i, row in enumerate(corpus.by_id(rows)):
        if row["mode"] != "Safe" or row["model"] not in rings.MACHINES:
            continue
        stream = fixtures(row, suite, stutters=stutters, offset=i, algorithm=2 + i % 2)
        (actual,) = parse((corpus.compact(x).encode() for x in stream), suite, specs)
        expected = [{k: s[k] for k in ("state", "action", "args")} for s in row["steps"]]
        visible = [s for s in actual["steps"] if not s.get("stutter")]
        require(
            corpus.compact(visible) == corpus.compact(expected)
            and len(actual["steps"]) == (1 + stutters) * len(expected),
            f"Lossy trace for {row['id']}",
        )
        paths.append(actual)
    require(paths, "No Ring 0 witnesses")
    return paths


def summary(rows):
    paths = [r for r in rows if r["mode"] == "Safe" and r["model"] in rings.MACHINES]
    require({r["model"] for r in paths} == set(rings.MACHINES), "Missing Ring 0 trace model")
    actions = sum(len(p["steps"]) - 1 for p in paths)
    return (
        f"PASS KernelTraceEvent  {len(paths)} single-log paths in {len(rings.MACHINES)} machines, "
        f"{actions} actions, {actions + len(paths)} stutters"
    )


def oracle_fixtures(suite, rows, *, algorithm=None):
    """Check the typed envelope, state preimages and declared trace kind at each step."""
    from .oracle import encode as transport

    for i, row in enumerate(corpus.by_id(rows)):
        if row["mode"] != "Safe" or row["model"] not in rings.MACHINES:
            continue
        stream = fixtures(row, suite, stutters=True, offset=i, algorithm=algorithm or 2 + i % 2)
        for j, event in enumerate(stream):

            def probe(sample, verdict, what):
                payload = transport([1, 216, cbor(sample), observations])
                return f"{row['id']} event {j} {what}", payload, transport([1, 0, verdict])

            observations = []
            for field, role in ((5, "before"), (6, "after")):
                alg, identity = raw_digest(event[field])
                point = [alg, encode(event[7][role]), identity]
                if point not in observations:
                    observations.append(point)
            yield probe(event, True, "valid")
            for field in (5, 6):
                alg, value = event[field]
                bad = event.copy()
                bad[field] = [alg, format(int(value, 16) ^ 1, f"0{len(value)}x")]
                yield probe(bad, False, f"wrong digest {field}")
            yield probe([*event[:4], [1 - event[4][0], event[4][1]], *event[5:]], False, "kind")
            yield probe([*event[:2], 0, *event[3:]], False, "zero epoch")
            yield probe([event[0], 2**63 - 4, *event[2:]], True, "last admissible frame")
            yield probe([event[0], 2**63 - 3, *event[2:]], False, "reserved ordinal")
            yield probe([event[0], 2**63 - 2, *event[2:]], False, "exhausted log")
