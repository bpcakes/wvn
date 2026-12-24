"""sharded MUT-POL-02. Two independently decoded policies and waiver cuts."""
from itertools import product

from .pack_vectors import TREE, EMPTY
from .protocol_vectors import change, prefix
from .wave3_vectors import (ALICE, BOB, CHECK, DIFF_ID, DIFF_SPEC, ENV_ID, POLICY, POLICY_CHECK,
                            RECEIPT, REV, SCOPE_ID, SIGNER, SPEC, SPEC_ID, envelope)
from .wire import encode, require

NAME = CHECK.encode()
CUT = [1330, 1400, 0, 0, TREE, EMPTY, SCOPE_ID, bytes(32), [SIGNER], [], True]
POLICIES = [POLICY, change(POLICY, [5, CHECK, 5], 49), change(POLICY, [5, CHECK, 5], 51),
            change(POLICY, [5, CHECK, 0], DIFF_ID)]
POLICY_IDS = [bytes.fromhex(x) for x in (
    "adc25168b0767415129b9891d5e34951f459ecda987b5a511a15239782a4cd4f",
    "6d19df5a05d6ec9981f1d39da5ed988f8d48b5c0ae69204e836675cf9ebc8984",
    "da8414187a815f6b0efef3ea15a860de67eca690a92a9db6df27f1adceb2dbd1",
    "897f8389f5ed9dcbdc5cf1bafd1245225398ad9cf4b1437f7c7996b33a4e9cea",
)]
TABLE = [[prefix("policy")+encode(v), h] for v, h in zip(POLICIES, POLICY_IDS, strict=True)]
TABLE.extend([[prefix("check-spec")+encode(SPEC), SPEC_ID], [prefix("check-spec")+encode(DIFF_SPEC), DIFF_ID]])


def inputs(body, driver=b"driver-A"):
    return [encode(body), [], [NAME], [], driver]


def edits():
    start = inputs(POLICY)
    empty = change(start, [2], [])
    for owner, n in product((False, True), (0, 1, 2, 8, 64, 65)):
        solo = 1 == n
        for slot in (1, 2, 3):
            added = change(empty, [slot], [NAME])
            yield 184, [empty, added, n, owner], solo
            yield 184, [added, empty, n, owner], solo and owner
            combined = change(added, [slot % 3 + 1], [NAME])
            yield 184, [empty, combined, n, owner], solo and owner
            yield 184, [added, added, n, owner], 1 <= n <= 64
        for body in (POLICY, *POLICIES[1:], change(POLICY, [1], [4]),
                     change(POLICY, [2], 2), change(POLICY, [3], ["cache"]),
                     change(POLICY, [4], ["local"]), change(POLICY, [5, CHECK, 5], None),
                     change(POLICY, [5, CHECK, 4], [ENV_ID, b"\xff"*32]),
                     change(POLICIES[1], [5, CHECK, 6], 2),
                     change(POLICY, [10], [["ds", "main", [CHECK], 1]]),
                     change(POLICY, [11], [["*.md", 1]])):
            for driver in (b"driver-A", b"driver-B"):
                changed = body != POLICY or driver != b"driver-A"
                lower = body == POLICIES[1] and driver == b"driver-A"
                yield 184, [start, inputs(body, driver), n, owner], (
                    1 <= n <= 64 if not changed else solo and (lower or owner))
        yield 184, [empty, inputs(POLICIES[1]), n, owner], solo and owner
    for bad in ([NAME, NAME], [b"unknown"], [b"z", NAME]):
        yield 184, [start, change(start, [2], bad), 1, True], None
    for missing in (6, 7, 8, 9):
        yield 184, [start, inputs(change(POLICY, [missing], {"unassigned": []})), 1, True], None
    both = change(POLICY, [5], {CHECK: POLICY_CHECK, "a": POLICY_CHECK})
    yield 184, [inputs(both), change(inputs(both), [2], [b"a", NAME]), 1, False], True
    yield 184, [inputs(both), change(inputs(both), [2], [NAME, b"a"]), 1, True], None


def cuts():
    active = [encode(SPEC), True, CUT, [[envelope(RECEIPT), True]]]
    diff = change(change(RECEIPT, [4], DIFF_ID), [10], bytes(32))
    other = [encode(DIFF_SPEC), True, CUT, [[envelope(diff), True]]]
    command = ["ds", "main", None, POLICY_IDS[0], POLICY_IDS[3], REV, [CHECK], "no driver"]
    roots = [[ALICE, 0, True, [4], b"A"*32], [BOB, 1, True, [5], b"B"*32]]
    view = [roots, [4, 5], 1, 1, 1330, encode(command)]
    a = [1, 1, ALICE, "one", 1300, 1331, [20, command]]
    b = [1, 1, BOB, "two", 1300, 1331, [20, command]]
    waiver = [encode(view), [NAME], b"no driver", [[envelope(a), True]]]
    args = [1, b"ds", b"main", None, REV, EMPTY, TREE, 1400, 1330, 1, True,
            [inputs(POLICY), [active]], [inputs(POLICIES[3], b"driver-B"), [other]], [NAME], None, TABLE]
    for base, cand, disabled, waive, owner, n in product((False, True), (False, True), (False, True),
                                                        (False, True), (False, True), (1, 2)):
        value = [*args[:9], n, owner, [args[11][0], [active] if base else [other]],
                 [args[12][0], [other] if cand else [active]], [NAME] if disabled else [],
                 waiver if waive else None, TABLE]
        yield 185, value, n == 1 and owner and cand and (disabled if waive else base)
    implied = change(change(args, [11, 1], []), [14], waiver)
    yield 185, implied, True
    for idx, bad in ((0, 2), (1, b"other"), (2, b"other"), (3, REV), (4, TREE), (5, TREE),
                     (6, EMPTY), (7, 1401), (8, 1331), (10, False), (13, []), (14, None), (15, TABLE[1:])):
        yield 185, change(implied, [idx], bad), False
    for idx, bad in ((0, 2), (1, 2), (2, BOB), (3, ""), (4, 1331), (5, 1330)):
        yield 185, change(implied, [14, 3, 0, 0], envelope(change(a, [idx], bad))), False
    yield 185, change(implied, [14, 3, 0, 0], envelope(b)), False
    for i, bad in enumerate(("other", "other", TREE, TREE, TREE, TREE, ["x"], "other")):
        vote = change(a, [6, 1, i], bad)
        # Internally consistent signature and expected payload, but bound
        # to a different decision. The outer decision must reject the pair.
        cut = change(view, [5], encode(vote[6][1]))
        altered = change(change(implied, [14, 0], encode(cut)), [14, 3, 0, 0], envelope(vote))
        yield 185, altered, False
    for i, bad in ((1, [4]), (2, 2), (3, 2), (4, 1329)):
        yield 185, change(implied, [14, 0], encode(change(view, [i], bad))), False
    for i, bad in ((1, [b"other"]), (2, b"other"), (3, [])):
        yield 185, change(implied, [14, i], bad), False
    for i, bad in ((0, 1329), (1, 1401), (2, 1), (4, EMPTY), (5, TREE), (6, EMPTY), (9, [SIGNER])):
        yield 185, change(implied, [12, 1, 0, 2, i], bad), False
    yield 185, change(implied, [12, 1, 0, 3, 0, 1], False), False
    yield 185, change(implied, [14, 3, 0, 1], False), False


def cases():
    yield from edits()
    yield from cuts()


if __name__ == "__main__":
    from blake3 import blake3
    for preimage, expected in TABLE:
        require(blake3(preimage).digest() == expected, "Wrong policy or CheckSpec preimage")
    print("PASS 4 policy and 2 CheckSpec reference points")
