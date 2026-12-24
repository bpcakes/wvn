"""Cross-check selected Safe TLC decisions against executable Lean projections.

Each adapter is specific to its model's finite scope. Keep every unknown
projection out of the acceptance gate. Never treat a control as a Safe input.
"""

from collections import Counter
import hashlib
from . import corpus, finite, oracle, rings


ADAPTERS = frozenset(rings.MACHINES)


def decisions(name, action, before, after, label):
    try:
        op, args, expected = finite.MODELS[name].edge(action, before, after)
        yield (
            f"{label} {action} op={op}",
            oracle.encode([1, op, *args]),
            oracle.encode([1, 0, expected]),
        )
    except (TypeError, KeyError, IndexError, ValueError) as err:
        raise RuntimeError(f"Unmapped decision in {label}") from err


def fixtures(rows):
    for row in corpus.by_id(rows):
        if row["model"] not in ADAPTERS or row["kind"] != "witness":
            continue
        if row["mode"] != "Safe":
            raise RuntimeError("Expected a Safe witness")
        count = 0
        steps = row["steps"]
        for i, (src, dst) in enumerate(zip(steps, steps[1:]), 1):
            for case in decisions(
                row["model"],
                dst["action"],
                src["state"],
                dst["state"],
                f"{row['id']} step {i}",
            ):
                yield case
                count += 1
        if not count:
            raise RuntimeError(f"No projected decisions for {row['id']}")


def summary(rows):
    witnesses = Counter(
        row["model"]
        for row in rows
        if row["model"] in ADAPTERS and row["kind"] == "witness"
    )
    cases = list(fixtures(rows))
    content = b"".join(
        oracle.frame(raw) + oracle.frame(expected) for _, raw, expected in cases
    )
    return (
        f"PASS projections  {len(cases)} Lean decisions from {sum(witnesses.values())} Safe paths "
        f"in {len(witnesses)} models, SHA-256 {hashlib.sha256(content).hexdigest()}"
    )
