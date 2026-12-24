"""Independent executable examples for the single-log decision kernels."""

from itertools import product
from functools import lru_cache

from . import refinement_vectors


def glob(pattern, path):
    """Reference matcher using split positions. Input is validated NFC text."""

    def match(parts, values, star, test):
        @lru_cache(None)
        def walk(i, j):
            if i == len(parts):
                return j == len(values)
            if parts[i] == star:
                return any(walk(i + 1, end) for end in range(j, len(values) + 1))
            return j < len(values) and test(parts[i], values[j]) and walk(i + 1, j + 1)

        return walk(0, 0)

    def name(p, s):
        return match(p, s, "*", lambda a, b: a == b)

    return match(pattern.split("/"), path, "**", name)


def selected(rules, path):
    for rule in reversed(rules):
        if glob(rule.removeprefix("!"), path):
            return not rule.startswith("!")
    return False


def scope_cases():
    examples = [
        [],
        ["*"],
        ["**"],
        ["a/*"],
        ["a/**"],
        ["a/**/b"],
        ["a/**/**/b"],
        ["**/b", "!a/*"],
        ["**", "!a/**", "a/*/b"],
        ["a!b", "!a!b", "!**/b"],
        ["*é*"],
        ["α/**/é"],
        ["a*b"],
        ["*a*b*"],
        ["*b", "!*a*", "ab"],
        [".wvn/**", "!.wvn/tmp/**"],
    ]
    paths = [
        list(p) for width in range(1, 4) for p in product(("a", "b", "é"), repeat=width)
    ]
    paths.extend(
        [["ab"], ["a!b"], ["α", "é"], [".wvn", "tmp", "x"], [".wvn", "policy.toml"]]
    )
    for rules in examples:
        for path in paths:
            args = [[s.encode() for s in group] for group in (rules, path)]
            yield 218, [False, *args], selected(rules, path)
        yield 218, [True, [s.encode() for s in rules], [b"z"]], True
    # Backtracking through this negative case is impractical.
    yield 218, [False, [b"**/" * 40 + b"absent"], [b"x"] * 42], False
    yield 218, [False, [b"*a" * 32 + b"b"], [b"a" * 44]], False
    points = (
        0,
        1,
        65535,
        65536,
        65537,
        1048575,
        1048576,
        1048577,
        4194303,
        4194304,
        4194305,
        8388607,
        2**63 - 2,
    )
    for f, d in product(points, repeat=2):
        pages = max(1, (max(f, d) + 65535) // 65536)
        yield 219, [f, d], [pages <= 16, pages]


def clock_cases():
    limit = 2**63 - 1
    cuts = [
        (0, 0),
        (0, 1),
        (0, 2),
        (1, 1),
        (1, 2),
        (2, 3),
        (3, 2),
        (4, 1),
        (limit - 3, limit - 2),
        (limit - 2, limit - 1),
        (limit - 1, 2),
    ]
    for (a, e), (b, f) in product(cuts, repeat=2):
        yield (
            217,
            [a, e, b, f],
            0 < e <= a + 1 < limit - 1
            and 0 < f <= b + 1 < limit - 1
            and 0 <= f - e <= b - a,
        )


def swap(row, i, new):
    return [*row[:i], new, *row[i + 1 :]]


def attempt_cases():
    a = [11, 2, 13, 1, 14, 15, 16, 1]
    b = [11, 2, 13, 2, 17, 18, 16, 2]
    for k, p, q in product(range(4), (False, True), (False, True)):
        yield 220, [k, p, q, []], [not (k == 0 and p and q), []]

    def case(es, out=None):
        return 220, [2, True, True, es], [True, out]

    first = [[0, a]]
    running = [*first, [1, a]]
    replacement = [[5], [0, b], [1, b]]
    yield case([[1, a]])
    yield case([*running, [1, a]])
    yield case([*running, *replacement])
    for step in (2, 3, 4):
        for bits in product((False, True), repeat=3 if step == 4 else 2):
            end = [step, a, *bits] + ([1] if step == 3 else [])
            for start in (first, running):
                safe = all(bits) and not (step == 2 and start == running)
                expected = ([1, 2] if start == running else [2]) if safe else None
                yield case([*start, end, *replacement], expected)
                yield case([*start, end, [5], [1, a]])
                yield case([*start, end, [0, a]])
    for i, old in enumerate(a):
        wrong = swap(a, i, old + 1)
        yield case([*running, [3, wrong, True, True, 1]])
        yield case([*first, [1, wrong]])
        yield case([*first, [2, wrong, True, True]])
    for n in (0, 2**63 - 1):
        yield case([[0, swap(a, 3, n)]])


def period_cases():
    live = [1, 2, 3, 4, 5, 6, 7, 8, 9, None, 1]

    def fail(n):
        return [swap(live, 10, n), n + 100, True, True, True]

    for count, retries, passed in product(range(11), range(10), (False, True)):
        reports = [fail(n + 1) for n in range(count)]
        stored = [] if passed else list(range(101, 101 + count))
        yield (
            221,
            [live, reports, retries, passed],
            [stored, len(stored) > retries and retries <= 8],
        )
    for i, x in enumerate(live):
        other = swap(live, i, (x or 0) + 1)
        match = i in (5, 10)
        yield (
            221,
            [live, [[other, 1, True, True, True]], 0, False],
            [[1], True] if match else [[], False],
        )
    for bad in (
        fail(1),
        swap(fail(1), 1, 102),
        swap(fail(2), 1, 101),
        *(swap(fail(2), i, False) for i in (2, 3, 4)),
    ):
        yield 221, [live, [fail(1), bad], 1, False], [[101], False]


def landing_cases():
    def window(i, k):
        items = [[j + 1, j or None, 900 + j, j + 1 == k] for j in range(k)]
        return [i, 0, None, items, k, 899 + k]

    for count, k in product((0, 1, 2, 15, 16, 17), (0, 1, 2, 63, 64, 65)):
        windows = [window(i, k) for i in range(count)]
        keys = [[i, 0] for i in range(count)]
        expected = (
            [k] * count + [7, None] if 1 <= count <= 16 and 1 <= k <= 64 else None
        )
        yield 222, [[[91, 1, 7]], windows, keys + [[91, 1], [91, 0]]], expected
    for i in range(16):
        ws = [window(j, 3) for j in range(16)]
        keys = [[j, 0] for j in range(16)]
        yield 222, [[[i, 0, 9]], ws, keys], None
        yield 222, [[], swap(ws, i, ws[(i + 1) % 16]), keys], None
        for j in range(3):
            items = ws[i][3]
            for change in (swap(items[j], 1, 999), swap(items[j], 3, j != 2)):
                yield (
                    222,
                    [[], swap(ws, i, swap(ws[i], 3, swap(items, j, change))), keys],
                    None,
                )


def replay_bisect(xs, points):
    lo, hi = 0, len(points) - 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if xs[points[mid]] is None:
            return points[lo], points[hi]
        if xs[points[mid]]:
            lo = mid
        else:
            hi = mid
    return points[lo], points[hi]


def bisect_cases():
    for mid in product((False, True, None), repeat=3):
        xs = [True, *mid, False]
        for tips in ([0, 4], [0, 2, 4], [0, 1, 3, 4], list(range(5))):
            a, b = replay_bisect(xs, tips)
            if len([i for i in tips if a < i < b]) == 0:
                a, b = replay_bisect(xs, list(range(a, b + 1)))
            for ps in ([1] * 5, [1, 1, 2, 1, 1], [1] * 4):
                auto = b if a + 1 == b and ps == [1] * 5 else None
                yield 223, [xs, tips, 4, ps], [a + 1, b, auto]
    for tips in ([], [1, 2], [0, 1], [0, 2, 2], [0, 1, 3], [0, 2, 1, 2]):
        yield 223, [[True, False, False], tips, 2, [0] * 3], None


def report_cases():
    """Rebuild the final wire pair from a separately resolved batch history."""
    from .core_vectors import UID
    from .wire import encode
    from . import core_wire as w

    def digest(i):
        return [1, i.to_bytes(32, "big")]

    def rows(xs, tips, edits=()):
        points = [
            [digest(10 + i), f"c{i}", digest(int(i in edits)), x]
            for i, x in enumerate(xs)
        ]
        ctx = [UID, "r", "main", "check:sanity", digest(99)]
        control = [*ctx, tips, points]
        visits = []

        def narrow(indices):
            lo, hi = 0, len(indices) - 1
            while hi - lo > 1:
                k = lo + (hi - lo) // 2
                j = indices[k]
                visits.append(j)
                if xs[j] is None:
                    break
                if xs[j]:
                    lo = k
                else:
                    hi = k
            return indices[lo], indices[hi], hi == lo + 1

        left, right, single = narrow(tips)
        if single:
            left, right, _ = narrow(list(range(left, right + 1)))
        changed = len({tuple(p[2]) for p in points}) != 1
        revs = [p[0] for p in points]
        session = [1, *ctx, changed, revs, tips, xs, 2, left, right, len(visits)]
        authorized = right == left + 1 and not changed
        if right == left + 1:
            answer = [0, [right, revs[right], points[right][1], authorized]]
        else:
            assert any(xs[j] is None for j in visits)
            answer = [1, [left + 1, right, revs[left + 1 : right + 1]]]
        assert w.bisect_session(session) and w.verdict(answer)
        return control, session, answer, authorized

    def case(c, s, r, ok=None):
        return 250, [encode(c), encode(s), encode(r)], ok

    for mid in product((False, True, None), repeat=3):
        for tips in ([0, 4], [0, 2, 4], [0, 1, 3, 4], list(range(5))):
            for edits in ((), (2,), (4,), range(5)):
                yield case(*rows([True, *mid, False], tips, edits))

    for v in (None, True, False):
        control, s, report, auto = rows([True, v, False], [0, 2])
        yield case(control, s, report, auto)
        yield 250, [encode(control), encode(s) + b"\x00", encode(report)], None
        yield 250, [encode(control), encode(s), encode(report) + b"\x00"], None
        for i, bad in enumerate(
            (
                2,
                "0" * 26,
                "z",
                "some",
                "other",
                digest(9),
                True,
                s[7][::-1],
                [0, 1, 2],
                [True, False, True],
                1,
                2,
                0,
                9,
            )
        ):
            yield case(control, swap(s, i, bad), report)
        for tips in (
            [],
            [1, 2],
            [0, 1],
            [0, 2, 2],
            [0, 3],
            [0, 2, 1, 2],
            [0, 4294967295, 2],
        ):
            yield case(swap(control, 5, tips), swap(s, 8, tips), report)
        yield case(control, s, [1 - report[0], report[1]])
        for i, x in enumerate(report[1]):
            bad = (
                not x
                if type(x) is bool
                else x + 1
                if type(x) is int
                else "fake"
                if type(x) is str
                else x[::-1]
            )
            yield case(control, s, [report[0], swap(report[1], i, bad)])
        if v is None:
            yield case(control, s, [0, [2, digest(12), "c2", True]])
        else:
            chosen = report[1][0]
            modified = swap(
                control[-1], chosen, swap(control[-1][chosen], 1, "changed")
            )
            yield case(swap(control, 6, modified), s, report)

    # PS-WIRE-LOG-05 slots are in committed order; unselected branches stutter.
    from .core_vectors import APPROVAL, ARGS, META

    tips = [0, 2, 4]

    def landing(points, branch="main"):
        items = [
            [
                points[i][1],
                [
                    encode(
                        swap(swap(w.canonical(APPROVAL[0]), 2, points[i][1]), 3, branch)
                    ),
                    *APPROVAL[1:],
                ],
                points[i][0],
                points[i - 1][0],
                digest(100 + i),
                None,
                digest(200 + i),
                1000,
                i in tips,
            ]
            for i in range(1, len(points))
        ]

        def entry(off):
            window = [
                "r",
                branch,
                points[off][0],
                digest(101),
                digest(101),
                items[off : off + 2],
                [],
                [],
                [],
                [META],
                None,
                None,
            ]
            return ["r", 17, [UID, window, *ARGS]]

        return entry(0), entry(2)

    for mid in product((False, True, None), repeat=3):
        control, session, answer, ok = rows([True, *mid, False], tips)
        first, last = landing(control[-1])
        assert all(w.entry(entry) for entry in (first, last))

        def batch_case(slots, want=None):
            return (
                251,
                [
                    encode(control),
                    encode([digest(10), slots]),
                    encode(session),
                    encode(answer),
                ],
                want,
            )

        yield batch_case([first, last], ok)
        yield batch_case(
            [
                landing(control[-1], "other")[0],
                first,
                [
                    "r",
                    13,
                    [
                        ["r", 0, "c", 1, "runner", digest(1), digest(2), 1],
                        [
                            digest(1),
                            None,
                            digest(1),
                            digest(2),
                            digest(3),
                            True,
                            0,
                            None,
                            None,
                            None,
                        ],
                    ],
                ],
                last,
            ],
            ok,
        )
        yield batch_case([last, first])
        yield batch_case([first])
        yield batch_case([first, first, last])
        if mid[0] is not None:
            continue
        from copy import deepcopy

        for i, bad in ((0, "sibling"), (1, "alternate"), (2, digest(8))):
            mutated = deepcopy(last)
            mutated[2][1][i] = bad
            yield batch_case([first, mutated])
        for i, bad in ((0, "stale"), (2, digest(0)), (3, digest(1)), (8, True)):
            mutated = deepcopy(last)
            mutated[2][1][5][0][i] = bad
            yield batch_case([first, mutated])


def indexed_cases():
    key = [1, 2, 3, 4, True]
    policy = [key, True, True, True, 10, 5, [7], [9]]
    snap = [12, 10, 100, 14, 15, 5, [11], [], [key]]
    row = [key, True, 0, True, True, 10, 11, 7, True, 14, 15, 5, 9, 95, 16]
    packs = [
        [1, [1, 8], []],
        [2, [2, 9], []],
        [3, [14, 10], []],
        [4, [17, 2], [[18, 4]]],
        [5, [18, 4], [[19, 5]]],
        [6, [19, 5], []],
    ]

    def ev(r):
        return [1, 2, r, [[17, 2]]]

    base = [policy, snap, packs, [], 2, 3, [ev(row)]]
    yield 224, base, True
    for i, correct in enumerate(packs):
        yield 224, swap(base, 2, packs[:i] + packs[i + 1 :]), False
        yield 224, swap(base, 3, [correct[1][0]]), False
        for wrong in range(1, 11):
            if wrong != correct[1][1]:
                pack = swap(correct, 1, [correct[1][0], wrong])
                yield 224, swap(base, 2, swap(packs, i, pack)), False
    wrong = [swap(row, 0, swap(key, i, False if i == 4 else 0)) for i in range(5)]
    for i, bad in enumerate(
        [None, False, 2, False, False, 9, 12, 8, False, 15, None, 4, 8, 94], 0
    ):
        if i:
            wrong.append(swap(row, i, bad))
    wrong.append(swap(row, 13, 101))
    yield 224, swap(base, 6, [ev(r) for r in wrong]), False
    for changed in wrong:
        yield 224, swap(base, 6, [ev(changed)]), False
    for i, delta in ((6, []), (7, [11]), (8, []), (0, 10)):
        yield 224, swap(base, 1, swap(snap, i, delta)), False
    yield 224, swap(swap(base, 1, swap(snap, 8, [])), 6, [ev(swap(row, 14, 12))]), True
    for a, b in ((1, 4), (2, 3), (3, 3), (2, 4), (2**63 - 2, 1), (2**64 - 1, 6)):
        yield 224, [*base[:4], a, b, base[6]], a + b == 5


def redact_cases():
    old = [[1, [1, 3], []], [1, [2, 3], []], [2, [3, 6], []]]
    for target, retire in product(([], [1], [1, 2], [3]), ([], [1], [2], [1, 2])):
        for kind in (3, 4):
            new = [[3, [2, kind], []]]
            now = [r for r in old if r[0] not in retire] + new
            valid = all(r[1][0] not in target for r in now) and all(
                x[1][0] in target or any(x[1] == y[1] for y in now) for x in old
            )
            yield 225, [old, [], target, retire, new], valid
    # A retained chunk also needs its dictionary.
    for replacement in ([], [[7, [3, 5], []]]):
        yield (
            225,
            [[[1, [1, 4], [[3, 5]]], [2, [3, 5], []]], [], [3], [2], replacement],
            False,
        )


def verdict_cases():
    for checks in ([], [1], [1, 2]):
        for verified in (False, True):
            for ids in (
                [],
                [9],
                [3],
                [3, 4],
                [4, 3],
                [9, 3, 4],
                [9, 7],
                [3, 3],
                list(range(128)),
                list(range(129)),
            ):
                passed = [[1, 3], [2, 4]]
                failed = [[2, 9]]
                if verified:
                    ok = ids == [check + 2 for check in checks]
                else:
                    ok = 0 < len(ids) <= 128 and 2 in checks and set(ids) == {9}
                yield 226, [9, checks, verified, ids, passed, failed], ok


def record_cases():
    from .core_vectors import D, UID, SIG, META, DIRECT, entries, command
    from .wire import encode, require

    prov = ["alice", 0, "alice", None, None, "thread", None, None]
    file = [D, D, False, True, 9]
    ent = [0, file]
    edit = [0, [*file, [D, "a/f"], None]]
    dirs = [[None, ["a"]], ["a", ["f"]]]
    page = [1, 0, {"a/f": [0, [D, True, 9]]}, dirs]
    head = [1, False, [D], 1, 2]
    all_entries = list(entries())
    release = next(e[2][1][0] for e in all_entries if e[1] == 18 and e[2][0] == 0)
    window = next(e[2][1] for e in all_entries if e[1] == 17)
    key = "packs/acme/data/" + "1" * 64 + "-" + UID + ".wdpack"
    manifest = [1, UID, None, 0, 1, D, 0, 0, 0, [D]]
    reference = ["acme", key, 2, 1, D]
    replacement = swap(META, 1, "acme")
    target = [0, ["acme", 2, key, UID]]
    delta = [0, {"a/f": edit}]
    records = [
        [1, False, False, [["f", ent]]],
        ent,
        [1, "acme", "change", None, [D], delta, D, D, False, 1, None, prov, 3],
        edit,
        prov,
        page,
        [head, [page]],
        [1, D, [["f", 0, None]]],
        [1, 1, 1, 2, [0], D],
        [1, D, "f", [D, "before"]],
        [1, 0, 2, D, "c", D, "task/a", prov],
        [1, D, 97, 0, ["f"], [[b"abc", [0]]]],
        [1, D, 0, [["f", "variable", 0, 3, 7]]],
        [1, [0], 1, [], [], {}, {}, {}, {}, [], []],
        ["acme", None, 0, "ddl/abc"],
        [1, target, UID, 0, 1],
        [1, target, UID, 0, 4],
        manifest,
        [encode(manifest), D, SIG],
        release,
        window,
        [1, 0, [], [], [reference]],
        head,
        [
            1,
            UID,
            "acme",
            "main",
            "q:test",
            D,
            False,
            [D, D],
            [0, 1],
            [True, False],
            2,
            0,
            1,
            2,
        ],
        [0, [1, D, "c", True]],
        [1, UID, [1, "acme", "c", D, D, D, [], [D], 1, "key"], DIRECT],
        [1, 0, delta[1]],
        delta,
        target,
        reference,
    ]
    yield 227, [2, encode(swap(records[2], 7, None))], False
    yield 227, [10, encode(swap(records[10], 5, None))], False
    yield 227, [17, encode(swap(manifest, 9, []))], False
    yield 227, [23, encode(swap(records[23], 7, [D]))], False
    yield 227, [24, encode([1, [1, 2, [D, D]]])], True
    for k, obj in enumerate(records):
        yield 227, [k, encode(obj)], True
        for bad in (obj[:-1], [*obj, None], None):
            yield 227, [k, encode(bad)], False
        yield 227, [k, encode(obj) + b"\xf6"], False
    d = [3, b"\1" * 64]
    for alg, n in ((1, 32), (2, 48), (3, 64)):
        z = [alg, b"\0" * n]
        for size in (0, 1, 262144, 262145):
            for chunk, rep in product((False, True), (d, z)):
                obj = [0, [z, rep, chunk, False, size]]
                yield (
                    227,
                    [1, encode(obj)],
                    (chunk if size > 262144 else not chunk and z == rep),
                )
    sub = [[0, b"0" * 20]]
    side = [[0, file], ["c", D, 1, ""]]
    other = [[2, sub], ["c", D, 2, ""]]
    ordered = sorted([side, other], key=encode)
    for value, conflict, git in (
        ([1, [b"link"]], False, False),
        ([2, [D, False, True]], False, True),
        ([3, sub], False, True),
        ([4, [None, ordered]], True, True),
    ):
        for a, b in product((False, True), repeat=2):
            yield 227, [0, encode([1, a, b, [["a", value]]])], (a, b) == (conflict, git)
    yield 227, [1, encode([4, [None, ordered[::-1]]])], False
    for names in (("x", "x"), ("a", "A"), ("b", "a"), ("f/child",), ("..",)):
        yield (
            227,
            [0, encode([1, False, False, [[name, ent] for name in names]])],
            False,
        )
    for i in (0, 1, 65536, 4294967296):
        yield 227, [11, encode([1, D, 97, 0, ["f"], [[b"abc", [i]]]])], i == 0
    for p in (1, 2, 15, 16, 17, 63, 64, 65):
        for whole in (False, True):
            for n in (1, 65536 * (p - 1) + 1):
                shape = [1, whole, [D] * p, n, 1]
                yield (
                    227,
                    [22, encode(shape)],
                    (p == 1 if whole else 1 <= p <= 64) and n <= 1048576,
                )
                yield 227, [6, encode([shape, []])], whole and p == 1
        pages = [
            [
                1,
                i,
                {f"file{i:02}": [0, [D, False, 8]]},
                [[None, ["file00"]]] if i == 0 else [],
            ]
            for i in range(p)
        ]
        yield 227, [6, encode([[1, False, [D] * p, p, 1], pages])], p == 1
    for n in (0, 1, 255, 256, 257):
        body = [
            [[1, i.to_bytes(32, "big")] for i in range(n)],
            [replacement],
            [reference],
            0,
        ]
        cmd = command(20, ["acme", *body])
        yield 204, [encode(["acme", 20, [*body, [cmd]]])], 20 if 1 <= n <= 256 else None
    # Hold the profile within its string and array limits while moving
    # the complete command just over the 256 KiB boundary.
    for target_size in (262143, 262144, 262145):
        names = [swap(reference, 1, str(i) + "p" * 59999) for i in range(4)]
        body = [[D], [replacement], [*names, swap(reference, 1, "x" * 21000)], 0]
        preliminary = command(20, ["acme", *body])
        body[2][-1][1] = "x" * (21000 + target_size - len(preliminary[0]))
        cmd = command(20, ["acme", *body])
        require(len(cmd[0]) == target_size, "command size control")
        yield (
            204,
            [encode(["acme", 20, [*body, [cmd]]])],
            20 if target_size <= 262144 else None,
        )


def grant_cases():
    def tok(i):
        return i.to_bytes(16, "big")

    for n in range(1, 11):
        xs = [
            [tok(i), tok(i - 1) if i else None, True, 30, 40, [b"acme"], True]
            for i in range(n)
        ]
        for denied in ([], *[[tok(i)] for i in range(n)]):
            for t in (29, 30, 39, 40):
                yield (
                    228,
                    [xs[-1], xs[:-1], denied, t, b"acme"],
                    not denied and 30 <= t < 40 and n <= 9,
                )
        for i in range(n):
            for field, value in (
                (1, tok(n - 1)),
                (2, False),
                (3, 36),
                (4, 35),
                (5, [b"other"]),
                (6, False),
            ):
                ys = swap(xs, i, swap(xs[i], field, value))
                yield 228, [ys[-1], ys[:-1], [], 35, b"acme"], False
        yield 228, [xs[-1], xs, [], 35, b"acme"], False
        if n > 1:
            yield 228, [xs[-1], xs[1:-1], [], 35, b"acme"], False

    def has(base, path):
        return any(b is None or path == b or path.startswith(b + b"/") for b in base)

    for allow, deny, paths in product(
        ([], [None], [b"a"], [b"a/x", b"b"]),
        ([], [None], [b"a/x"], [b"a"]),
        (
            [],
            [b"a/x"],
            [b"aa/x"],
            [b"a/xx"],
            [b"a/x/b"],
            [b"a/y", b"b"],
            [b"b", b"a/x"],
        ),
    ):
        yield (
            229,
            [allow, deny, paths],
            all(has(allow, p) and not has(deny, p) for p in paths),
        )


def custody_cases():
    a = [[], [], 1, False]
    b = [[1], [1], 2, False]
    c = [[2], [1], 3, False]
    d = [[3, 2], [3, 2], 4, True]
    for history, out in (
        ([], [[], []]),
        ([a], [[1], [1]]),
        ([a, b], [[2], [2, 1]]),
        ([a, b, c], [[3, 2], [3, 2, 1]]),
        ([a, b, c, d], [[4], [4, 3, 2, 1]]),
        # Only a HeadReconcile may consume both current heads.
        ([a, b, c, swap(d, 3, False)], None),
        ([a, b, c, swap(d, 1, [2, 1, 3])], [[4], [4, 3, 2, 1]]),
    ):
        yield 230, [history], out
    for history in (
        [a, a],
        [b],
        [a, swap(b, 0, [])],
        [a, b, swap(c, 1, [4])],
        [a, b, c, swap(d, 1, [3])],
        [a, b, c, swap(d, 2, 1)],
    ):
        yield 230, [history], None
    fork = []
    for i in range(17):
        fork.append([list(reversed(range(i))), [], i, False])
        ids = list(reversed(range(i + 1)))
        yield 230, [fork.copy()], [ids, ids] if i < 16 else None
    for active, signer, add, retire, signed in product(
        ([1], [1, 2], list(range(1, 9))),
        (1, 2, 3),
        (None, 1, 9, 10),
        (None, 1, 3, 9),
        (False, True),
    ):
        hist = [*active, 10]
        new = [] if add is None else [add]
        after = new + [k for k in active if k != retire]
        ok = (
            signed
            and signer in (1, 2)
            and add not in hist
            and (retire is None or retire in active)
            and 1 <= len(after) <= 8
        )
        yield (
            231,
            [1, active, signer, add, retire, signed, [2], hist],
            [after, new + hist] if ok else None,
        )
    for live, votes in product(
        ([], [1], [1, 1], [1, 2], [1, 2, 3]),
        ([], [1], [1, 1], [1, 2], [1, 3], [1, 2, 3]),
    ):
        ok = (
            len(set(live)) == len(live)
            and set(votes) <= set(live)
            and len(set(votes)) >= max(1, min(2, len(live)))
        )
        yield 232, [live, votes], ok
    xs = [[1, 0, 101], [2, 1], [3, 2], [4, 3, 10], [5, 4, 50, 10], [6, 5, 50, 0]]
    for i in range(7):
        yield 233, [xs[:i]], i
        yield 233, [[*xs[:i], [i, 6], *xs[i:]]], 6
    for i in range(6):
        yield 233, [[*xs[:i], *xs[i + 1 :]]], None if i < 5 else 5
    for field in (1, 2):
        for v in (0, 1, 2, 49, 50, 51):
            expected = (field == 1 and v == 50) or (field == 2 and v in (0, 1))
            yield 233, [[*xs[:5], swap(xs[5], field + 1, v)]], 6 if expected else None
    for now in (101, 86400001, 86400002, 86400003, (1 << 63) - 1):
        yield 233, [[*xs[:2], [now, 4, 1, None]]], 5 if now == 86400003 else None
    for pin in (None, 0, 9, 10, 11):
        yield 233, [[*xs[:4], [50, 4, 1, pin]]], 5 if pin is None or pin >= 10 else None


def nested_cases():
    from . import core_wire as w
    from .core_vectors import CLAIMS, D, SIG, ORIGIN, TARGET, entries
    from .wire import encode, require

    for i, value, accepted in (
        (10, ["a", "b"], False),
        (10, [D, [2, bytes(48)]], True),
        (10, [[2, bytes(48)], D], False),
        (10, [D, D], False),
        (10, ["b", "a"], False),
        (10, ["r", "r"], False),
        (11, 2047, True),
        (12, 1000, False),
        (13, 0, False),
        (13, w.M - 1, True),
    ):
        claims = swap(CLAIMS, i, value)
        require(w.claims(claims) == accepted, "claims checks")
        yield 203, [4, encode(claims)], accepted
    for keys, accepted in (
        ([], True),
        (["a", "aa"], True),
        (["z", "aa"], True),
        (["a/q", "a/r"], True),
        (["a", "a/b"], False),
        (["x", "x-", "x/y"], False),
        (["Readme/a", "readme/b"], False),
        (["A", "a/b"], False),
        (["Ω/a", "ω/B"], False),
        (["ſrc/one", "src/two"], False),
        (["ß/z", "ss/z"], True),
        (["ẞ/z", "ß/w"], False),
        (["x/A", "y/a"], True),
        (["d/./x"], False),
        (["/driver"], False),
        (["b//c"], False),
        (["a" * 255], True),
        (["b" * 256], False),
    ):
        rules = sorted(keys)
        caller = [1, [[[encode(CLAIMS), SIG]], [[rules, []]], SIG]]
        require(w.caller(caller) == accepted, "grant path set")
        yield 203, [22, encode(caller)], accepted
        rows = {path: [D, False] for path in keys}
        spec = encode([1, "q:test", ["q"], True, False, False, True, rows, [], None, 0])
        require(w.check(w.canonical(spec)) == accepted, "driver path set")
        yield 203, [14, spec], accepted
    receipt = [
        1,
        "r",
        D,
        "q:test",
        D,
        1,
        "linux",
        "x86",
        D,
        D,
        None,
        True,
        0,
        D,
        0,
        True,
        True,
        4,
        {},
        None,
        5,
        7,
        None,
    ]
    for i, v, ok in (
        (15, False, False),
        (16, False, False),
        (14, 1, False),
        (20, 7, True),
        (20, 8, False),
        (21, 4, False),
        (21, 8, True),
    ):
        value = swap(receipt, i, v)
        raw = encode(value)
        require(w.receipt(w.canonical(raw)) == ok, "receipt checks")
        yield 203, [8, raw], ok
    for ok in (True, False):
        report = [1, ORIGIN, 1, [1, [ok]]]
        require(w.recover(report) == ok, "NeverStarted tombstone")
        yield 203, [16, encode(report)], ok
    base = {t: [r, t, b] for r, t, b in entries()}

    def case(x, ok=False):
        raw = encode(x)
        require(w.entry(w.canonical(raw)) == ok, f"scope label checks {x[1]}")
        return 204, [raw], x[1] if ok else None

    for item in entries():
        scope, tag, body = item
        if tag in (2, 7, 12, 13, 14, 17, 20) or (tag == 18 and body[0] == 0):
            yield case(["other", tag, body])
        if tag == 19 and body[0] == 1:
            yield case(["other", tag, body])
    body = base[14][2]
    yield case(["r", 14, swap(body, 2, 0)])
    yield case(["r", 14, swap(body, 3, D)])
    yield case(["r", 14, swap(swap(body, 2, 0), 3, D)], True)
    yield case(["r", 14, swap(body, 4, swap(TARGET, 0, "z"))])
    landing = base[17][2]
    window = landing[1]
    from .core_vectors import command

    foreign = swap(window, 0, "other")
    with_pins = swap(foreign, 9, [swap(window[9][0], 1, "other")])
    item = window[5][0]
    approval = item[1]
    raw_foreign = encode(swap(w.canonical(approval[0]), 1, "other"))
    with_records = swap(with_pins, 5, [swap(item, 1, swap(approval, 0, raw_foreign))])
    for scope, other, ok in (
        ("r", window, True),
        ("r", swap(window, 1, "stable"), False),
        (None, window, False),
        ("r", with_records, False),
        ("other", foreign, False),
        ("other", with_pins, False),
        ("other", with_records, True),
        (None, with_records, False),
    ):
        yield case([scope, 17, swap(landing, 1, other)], ok)
        yield case([scope, 17, swap(landing, 1, [window, other])])
    yield case(["r", 17, swap(landing, 1, swap(window, 5, [swap(item, 0, "c2")]))])
    window = swap(swap(window, 2, D), 3, D)
    fields = ["r", "main", D, D, D, D, ["q:test"], [["s", "main", "q:test"]], "why"]
    for i, val, ok in (
        (0, "s", False),
        (1, "other", False),
        (2, None, False),
        (3, [1, bytes(32)], False),
        (4, [1, bytes(32)], False),
        (8, "why", True),
        (6, ["q:other"], False),
        (7, [["s", "next", "q:test"]], False),
        (8, "other", False),
    ):
        override = [fields[6], fields[7], [command(17, swap(fields, i, val))], "why"]
        yield case(["r", 17, swap(landing, 1, swap(window, 10, override))], ok)
    for t in (10, 14, 15):
        yield case(["other", t, base[t][2]])
    for tag in (10, 14, 15):
        pos = {10: 7, 14: 5, 15: 11}[tag]
        current = base[tag][2]
        yield case(
            ["r", tag, swap(current, pos, [swap(current[pos][0], 1, "foreign")])]
        )
    body = base[20][2]
    for i, replacement in enumerate(([[1, b"x" * 32]], [], ["new"], 3)):
        yield case(["r", 20, swap(body, i, replacement)])


def mixed_cases():
    from hashlib import sha384, sha512
    from .core_vectors import entries, issue, effect, D, SIG
    from .wire import encode

    genesis, claim = tuple(entries())[:2]
    auxiliary = [
        None,
        21,
        ["sys.packs", 1, "task/a", b"", [], [], "module-id", None],
    ]
    a = issue(idem="one")
    b = issue(v=2, idem="two")
    c = issue(repo="other", idem="three")
    e = effect()

    def case(batches, result=None, *, alg=2, mutate=None):
        rows = []
        frames = []

        def sample(label, body):
            msg = b"wvn-" + label + b"-v1\0" + body
            result = {2: sha384, 3: sha512}[alg](msg).digest()
            rows.append([alg, msg, result])
            return [alg, result]

        last = anchor = None
        epoch = 1
        for n, batch in enumerate(batches):
            level = []
            seeds = {"r": b"r" * 32, "other": b"o" * 32}
            for pos, x in enumerate(batch):
                where = n.to_bytes(8, "big") + pos.to_bytes(2, "big")
                scope = x[0]
                if scope is None:
                    tag = sample(b"jscope-global", where)
                else:
                    tag = sample(b"jscope-repo", seeds[scope] + where + encode(scope))
                pair = [
                    tag,
                    sample(b"jbody", seeds.get(scope, b"") + where + encode(x)),
                ]
                level.append(sample(b"jentry", where[-2:] + encode(pair)))
            while len(level) > 1:
                nxt = []
                for pos in range(0, len(level), 2):
                    pair = level[pos : pos + 2]
                    nxt.append(
                        sample(b"jmerkle", encode(pair)) if len(pair) == 2 else pair[0]
                    )
                level = nxt
            if batch == [claim]:
                epoch = 2
            head = [
                1,
                n,
                last,
                epoch,
                "node" if epoch == 1 else "new",
                n * 10000,
                len(batch),
                level[0],
            ]
            last = sample(b"jframe", encode(head))
            anchor = anchor or last
            frames.append(
                [
                    alg,
                    encode([encode(head), D, SIG, batch]),
                    [[k.encode(), v] for k, v in seeds.items()],
                ]
            )
        if mutate:
            mutate(anchor, frames, rows)
        output = None if result is None else [len(frames), epoch, n * 10000, *result]
        return 234, [b"r", b"release", anchor, frames, rows], output

    gen = [genesis]
    groups = [gen, [auxiliary, c, a, e], [claim], [b]]
    expected = [2, 1, [1, 2]]
    for alg in (2, 3):
        yield case(groups, expected, alg=alg)
        yield case([gen, [auxiliary]], [0, 0, []], alg=alg)
        yield case([gen, [a, c, e], [b]], [2, 1, [1, 2]], alg=alg)
        yield case([gen, [c, e], [auxiliary]], [0, 1, []], alg=alg)
        yield case([gen, [a, b]], alg=alg)  # dependent same-counter writes in one frame
        yield case([gen, [a], [a]], alg=alg)
        yield case([gen, [a, issue(repo="other", idem="one")]], [1, 0, [1]], alg=alg)
        yield case([gen, [a, issue(name="other", idem="one")]], alg=alg)
        yield case([gen, [a], [effect(repo="other", idem="one")]], [1, 1, [1]], alg=alg)
        yield case([gen, [a], [effect(idem="one")]], alg=alg)
        yield case([gen, [a, e], [effect(idem="e2")]], [1, 2, [1]], alg=alg)
        yield case([gen, [a, e, effect(idem="e2")]], alg=alg)
        yield case([gen, [a, issue(name="another", v=3, idem="new")]], alg=alg)
        yield case([gen, gen], alg=alg)
        yield case([gen, [claim], [claim]], alg=alg)
        yield case([[a]], alg=alg)
        yield case(
            [gen, [*[issue(name=f"q/{i}", idem=f"i{i}") for i in range(63)], a]],
            [1, 0, [1]],
            alg=alg,
        )
    for mutate in (
        lambda anchor, frames, rows: anchor.__setitem__(1, b"x" * 48),
        lambda anchor, frames, rows: frames[1].__setitem__(0, 3),
        lambda anchor, frames, rows: frames[1].__setitem__(1, frames[1][1] + b"\0"),
        lambda anchor, frames, rows: frames[1].__setitem__(2, []),
        lambda anchor, frames, rows: frames[1][2][0].__setitem__(1, b"r" * 31),
        lambda anchor, frames, rows: frames.pop(1),
        lambda anchor, frames, rows: frames.append(frames[-1]),
        lambda anchor, frames, rows: rows.append([2, rows[0][1], b"z" * 48]),
        lambda anchor, frames, rows: rows[0].__setitem__(1, b"x" + rows[0][1]),
        lambda anchor, frames, rows: rows[0].__setitem__(2, b"z" * 48),
        lambda anchor, frames, rows: rows[-1].__setitem__(2, b"x" * 32),
    ):
        yield case(groups, mutate=mutate)
    # Omit each leaf, pair or header observation independently.
    n = len(case(groups)[1][-1])
    for i in range(n):
        yield case(groups, mutate=lambda anchor, frames, rows: rows.pop(i))


def segment_cases():
    # Build segment boundaries from parent rows in increasing vertex order.
    # Check every ordered DAG on at most five vertices.
    for n in range(6):
        for edges in range(1 << (n * (n - 1) // 2)):
            rows = [
                [v + 20, [u for u in range(v) if edges & (1 << (v * (v - 1) // 2 + u))]]
                for v in range(n)
            ]
            starts = [i for i, (_, ps) in enumerate(rows) if ps != [i - 1]]
            ends = [i - 1 for i in starts[1:] + [n]]
            want = [[1, 0, i, j, rows[i][1], rows[j][0]] for i, j in zip(starts, ends)]
            yield 240, [rows], want[::-1]
    for bad in (
        [[0, [0]]],
        [[0, []], [0, [0]]],
        [[0, []], [1, [0, 0]]],
        [[0, [1]], [1, []]],
    ):
        yield 240, [bad], None
    for n in (64, 65, 66):
        for parents in (list(range(n)), list(reversed(range(n)))):
            for hops in (0, 3):
                rows = (
                    [[v, []] for v in range(n)]
                    + [[n, parents]]
                    + [[n + i + 1, [n + i]] for i in range(hops)]
                )
                pieces = [
                    [1, 0, n, n + hops, parents[i : i + 64], n + hops]
                    for i in range(0, n, 64)
                ]
                tail = [[1, 0, j, j, [], j] for j in reversed(range(n))]
                yield 240, [rows], pieces + tail if n <= 65 else None


def dag_reader_cases():
    """Encode rows independently from low endpoints in publication order."""
    from .wire import encode

    def name(i):
        alg = i % 3
        return [1 + alg, (i + 1).to_bytes((32, 48, 64)[alg], "big")]

    for _, (vertices,), expected in segment_cases():
        if expected is None:
            continue
        digests = [name(i) for i in range(len(vertices))]
        mapping = {n: i for i, (n, _) in enumerate(vertices)}
        parents = [ps for _, ps in vertices]
        packets = [encode([*row[:5], digests[mapping[row[5]]]]) for row in expected]
        # Independently derive unsplit rows by walking backward along
        # exact predecessor edges. The numeric head is the source index.
        joined = []
        high = len(vertices) - 1
        while high >= 0:
            low = high
            while low > 0 and parents[low] == [low - 1]:
                low -= 1
            joined.append([1, 0, low, high, parents[low], high])
            high = low - 1
        yield 358, [digests, parents, packets], joined
        if not vertices or len(vertices) < 64:
            continue
        for wrong in (
            packets[1:],
            [packets[1], packets[0], *packets[2:]],
            [packets[0], *packets],
            [packets[0][:-1], *packets[1:]],
            [packets[0] + b"\0", *packets[1:]],
        ):
            yield 358, [digests, parents, wrong], None
        for ids in (
            digests[1:],
            [digests[1], *digests[1:]],
            [*digests[:-1], [1, b"bad"]],
        ):
            yield 358, [ids, parents, packets], None
        _, _, low, high, ps, head = expected[0]
        row = [1, 0, low, high, ps, digests[mapping[head]]]
        for idx, w in (
            (0, 0),
            (1, 1),
            (2, low - 1),
            (3, (1 << 63) - 1),
            (4, ps[::-1]),
            (4, [*ps, low]),
            (4, [*ps[1:], ps[1]]),
            (5, name(500)),
            (5, digests[0]),
        ):
            yield (
                358,
                [digests, parents, [encode(swap(row, idx, w)), *packets[1:]]],
                None,
            )
        if len(parents[low]) == 65:
            # Even a lossless but noncanonical 63+2 split is rejected.
            wrong = [
                encode(swap(row, 4, parents[low][:63])),
                encode(swap(row, 4, parents[low][63:])),
            ]
            yield 358, [digests, parents, wrong + packets[2:]], None


def blame_cases():
    from itertools import groupby

    parents = [[], [], [0, 1], [2]]
    meta = [
        [90, 10, 100, None, 4],
        [91, 11, 101, None, 0],
        [92, 12, 102, 7, 5],
        [93, 13, 103, 8, 2],
    ]
    vs = [[m, None, p] for m, p in zip(meta, parents, strict=True)]
    left = [[0, 1], None, [[12, []], [14, []]]]
    right = [[1, 1], None, [[12, []], [13, []]]]
    locations = [[0, 1, 0], [0, 1, 1], [1, 1, 0], [1, 1, 1]]
    for reverse, copy in product((False, True), (None, 0, 1)):
        order = locations[::-1] if reverse else locations
        for seq in product((12, 13, 14, 15), repeat=3):
            mixed = [
                [2, 1],
                None if copy is None else [copy, 1],
                [[val, order] for val in seq],
            ]
            renamed = [
                [3, 2],
                [2, 1],
                [[val, [[2, 1, i]]] for i, val in enumerate(seq)] + [[16, [[2, 1, 0]]]],
            ]
            origin = {
                12: copy if copy is not None else 0,
                13: 1 if copy != 0 else 2,
                14: 0 if copy != 1 else 2,
                15: 2,
            }
            labels = [origin[x] for x in seq] + [3]
            start, expected = 0, []
            for at, run in groupby(labels):
                count = len(list(run))
                expected.append([1, start, count, *meta[at]])
                start += count
            yield 241, [vs, [left, right, mixed, renamed], [3, 2]], expected
    tie = [[2, 1], None, [[12, locations[::-1]]]]
    for base, ps, first in (
        (None, [1, 0], 1),
        (None, [0, 1], 0),
        (1, [0, 1], 1),
        (0, [1, 0], 0),
        (1, [1, 0, 1], 1),
    ):
        rows = [*vs[:2], [meta[2], base, ps]]
        yield 241, [rows, [left, right, tie], [2, 1]], [[1, 0, 1, *meta[first]]]
    for base, ps in ((3, [1]), (None, [0] * 65), (None, [2])):
        yield 241, [[*vs[:2], [meta[2], base, ps]], [left, right, tie], [2, 1]], None
    badmeta = swap(meta[0], 2, None)
    yield 241, [[[badmeta, None, []], *vs[1:]], [left, right, tie], [2, 1]], None
    yield 241, [vs, [[[0, 1], None, []]], [0, 1]], []
    for fs in (
        [],
        [left, left],
        [[[4, 1], None, []]],
        [[[0, 1], [0, 1], []]],
        [[[0, 1], None, [[1, [[1, 1, 0]]]]]],
        [[[0, 1], None, [[1, [[0, 1, 0]]]]]],
    ):
        yield 241, [vs, fs, [0, 1]], None
    mixed = [[2, 1], None, [[12, locations]]]
    renamed = [[3, 2], [2, 1], [[12, [[2, 1, 0]]]]]
    for fs in ([mixed], [left, mixed], [left, right, renamed], [left, renamed]):
        yield 241, [vs, fs, fs[-1][0]], None


def syntax_cases():
    # Parser observations are explicitly separate from the byte projection.
    for lang, form in product(range(4), range(7)):
        for top, wildcard, prior, same in product((False, True), repeat=4):
            group = 2 if same else 1
            lhs = [4, form, 2, top, wildcard, prior, b"x", b"xx", b"x"]
            rhs = [1, form, 2, top, wildcard, prior, b"y", b"y", b"yy"]
            trivia = [3, 7, 0, False, False, False, b"\n", b"\n", b"\n"]
            legal = (
                (lang == form and lang < 2)
                or (lang == 2 and form in (2, 3) and top)
                or (lang == 2 and form == 4 and not wildcard)
                or (lang == 3 and form == 5 and not wildcard and prior and same)
            )
            for flip in (False, True):
                parts = [lhs, trivia, rhs]
                if flip:
                    parts = [[*r[:-2], r[-1], r[-2]] for r in parts]
                yield (
                    348,
                    [14, lang, group, parts],
                    [[4, b"xx"], [3, b"\n"], [1, b"yy"]] if legal else None,
                )
    good = [1, 0, 1, True, False, True, b"a", b"b", b"a"]
    yield 348, [13, 0, 1, [good]], None
    yield 348, [14, 0, 1, [good, good]], None
    yield 348, [14, 0, 1, [[*good[:-1], b"c"]]], None
    for size, binary, utf8 in product(
        (0, 1, 2, 3, 2**26 - 1, 2**26, 2**26 + 1, 2**36), (False, True), (False, True)
    ):
        yield 349, [size, binary, utf8], size <= 64 << 20 and utf8 and not binary
    for raw in (
        b"",
        b"+",
        b"0\xff1",
        b"ab",
        b"ababab",
        b"abc",
        b"x\0yz",
        b"\xc0\x80",
        b"\xf0\x9f\x94",
        "Käß🦆".encode(),
    ):
        for binary in (False, True):
            try:
                raw.decode("utf8")
                keep = not binary
            except UnicodeDecodeError:
                keep = False
            triples = [raw[i : i + 3] for i in range(len(raw) - 2)] if keep else []
            for i in range(len(raw) + 1):
                yield (
                    349,
                    [raw, binary, i],
                    [keep, len(triples), triples[i] if i < len(triples) else None],
                )


def train_cases():
    yield from attempt_cases()
    yield from period_cases()
    yield from landing_cases()
    yield from bisect_cases()
    yield from report_cases()
    yield from indexed_cases()
    yield from redact_cases()
    yield from verdict_cases()
    yield from record_cases()
    yield from grant_cases()
    yield from custody_cases()
    yield from nested_cases()
    yield from mixed_cases()
    yield from syntax_cases()
    yield from segment_cases()
    yield from dag_reader_cases()
    yield from blame_cases()


def cases():
    yield from scope_cases()
    yield from clock_cases()
    yield from train_cases()
    yield from refinement_vectors.cases()
