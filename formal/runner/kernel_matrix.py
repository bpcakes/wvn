"""Cross products of decisions in the Ring 0 kernel.

The model returns one answer per wire request. Python derives expected
answers from a fault set or a permission table, independently of Lean.
"""

from itertools import product

from . import restack_vectors


def roles():
    # Bit i grants role i. Only the GlobalAdmin bit can be inherited.
    allow = {0: 63, 10: 7, 11: 7, 12: 31, 15: 23, 16: 7, 17: 7, 18: 39, 19: 39, 21: 39}
    for global_mask, local, tag in product((0, 1, 62, 63), range(64), range(22)):
        effective = local | global_mask & 1
        roles = [n for n in range(6) if effective & (1 << n)]
        yield (
            339,
            [global_mask, local, tag],
            [roles, bool(effective & allow.get(tag, 0))],
        )


def receipt_matrix():
    """Each of eleven conditions can fail in isolation or together.
    Use absolute, self-relative and distinct relative base snapshots.
    Exercise complete and missing qualifications at exact and other roots.
    """
    key = [1, 2, 3, 4, True]
    catalog = [
        [1, [1, 8], []],
        [2, [2, 9], []],
        [3, [14, 10], []],
        [4, [17, 2], [[18, 4]]],
        [5, [18, 4], [[19, 5]]],
        [6, [19, 5], []],
        # The alternate scope and complementary evidence both have storage.
        [7, [15, 10], []],
        [8, [21, 8], []],
        [9, [22, 9], []],
    ]
    for mode, strict, qualified, different in product(
        range(3), (False, True), (False, True), (False, True)
    ):
        policy = [key, strict, strict, mode != 0, 10, 5, [7], [9]]
        point = [
            12,
            12 if mode == 1 else 10,
            100,
            14,
            16,
            5,
            [11],
            [],
            [key] if qualified else [],
        ]
        base = [None, 14, 16][mode]
        valid = [
            key,
            True,
            0,
            True,
            True,
            10,
            11,
            7,
            strict,
            14,
            base,
            5,
            9,
            95,
            20 if different else 12,
        ]
        # Faults 0..9 independently invalidate the first ten conditions.
        # The roots, strictness and qualification vary condition 11.
        bad = (
            (5, 9),
            (6, 12),
            (0, [1, 2, 0, 4, True]),
            (7, 8),
            (8, not strict),
            (9, 15),
            (10, None if mode else 16),
            (11, 4),
            (12, 8),
            (13, 94),
        )

        def evidence(mask, other=False):
            row = valid.copy()
            for i, (index, changed) in enumerate(bad):
                if mask & 1 << i:
                    row[index] = changed
            first = 21 if other else 1
            return [first, first + 1, row, [[17, 2]]]

        for mask in range(1024):
            answer = mask == 0 and (not different or strict and qualified)
            yield 224, [policy, point, catalog, [], 2, 3, [evidence(mask)]], answer
            # Attempts have distinct roots of evidence. A union of two
            # partial proofs must never substitute for a complete row.
            complement = evidence(mask ^ 1023, True)
            opposite = mask == 1023 and (not different or strict and qualified)
            yield (
                224,
                [policy, point, catalog, [], 2, 3, [evidence(mask), complement]],
                answer or opposite,
            )

        for expired, erased, revoked, source in product(
            (0, 1), range(8), range(3), range(4)
        ):
            if not any((expired, erased, revoked, source)):
                continue
            cut = point.copy()
            cut[2] += expired
            if revoked == 1:
                cut[6] = []
            if revoked == 2:
                cut[7] = [11]
            # Repository generation, scope generation, both or neither advance.
            gens = [2 + (source & 1), 3 + (source >> 1)]
            tomb = [d for i, d in enumerate((1, 2, 19)) if erased & (1 << i)]
            ok = not any((expired, erased, revoked, source)) and (
                not different or strict and qualified
            )
            yield 224, [policy, cut, catalog, tomb, *gens, [evidence(0)]], ok


def clocks():
    """The fold has no wall clock. Only the admission side can test the
    host gap. Both sides independently reject exhausted log counters.
    """
    day = 86400000
    limit = 2**63 - 1
    ceiling = limit - 100000000
    ticks = [-1, 0, 1, 9999, 10000, 10001]
    for boundary in (3600000, day // 2, day, day * 2):
        ticks.extend((boundary - 1, boundary, boundary + 1))
    clocks = [
        1,
        day,
        ceiling - 1 - day,
        ceiling - 10001,
        ceiling - 10000,
        ceiling - 1,
        ceiling,
    ]
    for n, prev, long, tier, interval, gap in product(
        (1, 2, limit - 3, limit - 2),
        clocks,
        (False, True),
        range(4),
        ticks,
        (-1, 0, day - 1, day, day + 1),
    ):
        t = prev + interval
        if n == 1 and long:
            continue
        wall = prev + gap
        space = n < limit - 2 and prev + 10000 < ceiling and prev <= t < ceiling
        cap = (3600000, day, day, limit)[tier]
        long_next = interval > day // 2
        ok = space and interval <= cap and (not long_next or not long or tier >= 2)
        replay = [n + 1, t, long_next] if ok else None
        online = replay if gap <= day or tier == 3 else None
        yield 340, [n, prev, long, t, tier, wall], [replay, online]
    for t in (0, day, 2 * day, ceiling - 1, ceiling):
        item = [1, t, False] if t < ceiling else None
        yield 340, [0, 0, False, t, 1, t], [item, item]


def inventories():
    """Page counts only. No allocation proportional to the inventory."""
    maximum = (1 << 63) - 1
    for width in (65536, 16384):
        cap = 65536 * width
        for offset in (
            0,
            1,
            width - 1,
            width,
            width + 1,
            cap - 1,
            cap,
            cap + 1,
            maximum - 1,
            maximum,
        ):
            for p, e, r in (
                (offset, 0, 0),
                (0, offset, 0),
                (0, 0, offset),
                (offset, offset, offset),
            ):
                for a, b, c in (
                    (0, 0, 0),
                    (1, 0, 0),
                    (0, 1, 1),
                    (1, 0, 1),
                    (128, 256, 512),
                    (512, 0, 0),
                    (maximum, 0, 0),
                ):
                    args = [width, p, e, r, a, b, c]
                    if maximum in args:
                        yield 352, args, None
                        continue

                    def dense(n):
                        whole, tail = divmod(n, width)
                        return max(1, whole + bool(tail))

                    before = dense(max(p, e, r))
                    after = dense(max(p - c + a, e + b, r + c))
                    ok = c <= p and before <= 65536 and after <= 65536
                    yield 352, args, [before, after if ok else None]
    for width in (0, 1, 65535, 65537):
        yield 352, [width, 1, 0, 0, 0, 0, 0], None


def owner_roles():
    """Branch authorization and owner consent are separate obligations."""
    from copy import deepcopy
    from .wire import encode

    key = [1, b"0" * 32]
    check = [key, "linux", 1, ["main"], [key], 100, None]
    branch = [False, False, 4, 2, 1, [0, 1, 2, 3, 5], True, True, ["a"], [], []]
    policy = [1, [0, 4], 2, [], [], {"a": check}, {}, {"prod": branch}, {}, [], []]
    bootstrap = [
        1,
        [0],
        1,
        [],
        [],
        {},
        {},
        {"main": [False, False, 8, 4, 0, [0, 1, 2], False, False, [], [], []]},
        {},
        [],
        [],
    ]
    tighten = deepcopy(policy)
    tighten[5]["a"][5] = 50
    publish = deepcopy(policy)
    publish[5]["b"] = check
    publish[7]["prod"][9].append("b")
    proposed = deepcopy(policy)
    proposed[1] = [1, 2]
    weaken = deepcopy(policy)
    weaken[5]["a"][5] = 200
    both = deepcopy(publish)
    both[5]["a"][5] = 50
    # Base and candidate can impose different duties even if the
    # incoming rule is weaker. Test the old role, Human and Sponsor
    # rules independently and together.
    relaxed = deepcopy(policy)
    relaxed[7]["prod"][6:8] = [False, False]
    limited = deepcopy(relaxed)
    limited[7]["prod"][5] = [1]
    stale = deepcopy(relaxed)
    stale[7] = {"wrong": stale[7]["prod"]}
    for old, new, exempt, name in (
        (policy, policy, True, "prod"),
        (policy, tighten, True, "prod"),
        (policy, publish, True, "prod"),
        (policy, proposed, False, "prod"),
        (policy, weaken, False, "prod"),
        (policy, both, False, "prod"),
        (bootstrap, policy, False, "prod"),
        (policy, proposed, False, "other"),
        (policy, relaxed, False, "prod"),
        (relaxed, policy, False, "prod"),
        (limited, relaxed, False, "prod"),
        (relaxed, limited, False, "prod"),
        (stale, relaxed, False, "prod"),
        (relaxed, stale, False, "prod"),
        (bootstrap, bootstrap, True, "other"),
    ):
        for mask, kind, separate in product(range(64), range(2), (False, True)):
            roles = [i for i in range(6) if mask & (1 << i)]

            def permits(cfg):
                row = cfg[7].get(name)
                if row is None:
                    if cfg != bootstrap:
                        return False
                    row = bootstrap[7]["main"]
                return (
                    bool(set(row[5]) & set(roles))
                    and (not row[6] or kind == 0)
                    and (not row[7] or separate)
                )

            branch_ok = permits(old) and permits(new)
            keep = (
                branch_ok
                and bool(set(roles) - {5})
                and (exempt or bool(set(roles) & set(old[1])))
            )
            yield (
                356,
                [encode(old), encode(new), name.encode(), roles, kind, separate],
                keep,
            )
    for roles, kind in (([6], 0), ([], 2), ([2**32], 1)):
        yield 356, [encode(policy), encode(policy), b"prod", roles, kind, True], None


def declared_policy():
    """Compare every typed field in the source-facing Check and branch tables."""
    import tomllib
    from copy import deepcopy
    from .wire import encode

    key = [1, b"0" * 32]
    check = [key, "linux", 1, ["debug"], [key], 120, 3]
    branch = [False, False, 8, 4, 0, [0, 1], True, True, ["a"], ["a"], []]
    policy = [1, [0, 4], 2, [], [], {"a": check}, {}, {"main": branch}, {}, [], []]
    raw = encode(policy)
    source = tomllib.loads("""
        [checks.a]
        platform = "linux"
        assurance = 1
        variants = ["debug"]
        max_age_ms = 120
        min_discovered_tests = 3

        [branches.main]
        auto_enqueue = false
        auto_land = false
        max_batch_size = 8
        max_parallel_lanes = 4
        assurance = 0
        approver_roles = [0, 1]
        require_human_sponsor = true
        independent_sponsor_approval = true
        ready_checks = ["a"]
        landing_checks = ["a"]
        carry_forward = []
    """)
    # Digest text syntax is outside the wire contract. Provide these two
    # fields directly in the normalized representation.
    settings = [
        [0, "a", "check_spec_digest", key],
        [0, "a", "approved_env_fingerprints", [key]],
    ]
    for k, table in enumerate(("checks", "branches")):
        for name, fields in source[table].items():
            settings.extend([k, name, field, value] for field, value in fields.items())
    yield 375, [raw, encode(settings)], True
    yield 375, [raw, encode([])], True
    yield 375, [raw, encode(list(reversed(settings)))], True
    other = [1, b"1" * 32]
    for col, name, edits in (
        (5, "a", [other, "mac", 0, ["release"], [other], 121, None]),
        (7, "main", [True, True, 9, 3, 1, [0], False, False, [], [], ["b"]]),
    ):
        for index, value in enumerate(edits):
            altered = deepcopy(policy)
            altered[col][name][index] = value
            yield 375, [encode(altered), encode(settings)], False
    for k, name, field, value in settings:
        item = [k, name, field, value]
        yield 375, [raw, encode([item])], True
        for bad in (
            [k, "missing", field, value],
            [k, name, field + "_", value],
            [k, name, field, None],
        ):
            yield 375, [raw, encode([item, bad])], False
    for bad in (
        [2, "main", "auto_land", False],
        [True, "main", "auto_land", False],
        [1, "main", "auto_land", 0],
        [1, "main", "assurance", False],
        [],
        None,
    ):
        yield 375, [raw, encode([bad])], False
    for bad in (raw[:-1], raw + b"\x00", encode([])):
        yield 375, [bad, encode([])], False
    for bad in (b"", encode({}), encode(settings)[:-1]):
        yield 375, [raw, bad], None


def cases():
    yield from declared_policy()
    yield from owner_roles()
    yield from restack_vectors.cases()
    yield from inventories()
    yield from clocks()
    yield from roles()
    yield from receipt_matrix()
