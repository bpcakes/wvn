"""Compute Runner eligibility strictly before an observed ordinal.

The input comes from previously authenticated control slots. This is the
Runner projection only. The operator verifier checks role, command time and
signature. Admission, non-reuse and disjointness are separate premises.
"""

from . import core_wire as w
from .wire import encode, require


def commands(accesses):
    """Keep control commands only, including the ones in a filtered log."""
    return [
        (head[1], tag, b[0][0])
        for head, (_, tag, b), _ in accesses
        if tag in (4, 6, 7, 8)
    ]


def snapshots(rows, needed):
    """Materialize immutable values for each requested prefix length."""
    identities, keys, grants, dead, retired, result = {}, {}, set(), set(), set(), {}
    order = iter(sorted(rows, key=lambda row: row[0]))
    pending = next(order, None)
    for n in sorted(set(needed)):
        while pending is not None and pending[0] < n:
            _, tag, raw = pending
            cmd = w.canonical(raw)
            require(w.command(tag)(cmd), "Runner control input")
            _, f = cmd[-1]
            if tag == 6:
                name, kid, _, platform, assurance = f
                require(name not in identities, "Runner identity re-use")
                identities[name] = (platform, assurance)
                keys[name] = {tuple(kid)}
            elif tag == 7 and f[0] == 1:
                allow, repo, name = f[1]
                require(name in identities, "unknown Runner grant")
                (grants.add if allow else grants.discard)((repo, name))
            elif tag == 4 and f[0][0] == 2:
                (_, name), add, remove = f
                require(name in identities, "unknown Runner rotation")
                if add is not None:
                    keys[name].add(tuple(add[0]))
                if remove is not None:
                    retired.add(tuple(remove))
            elif tag == 8:
                kind, revoked = f[0]
                if kind == 2:
                    dead.add(revoked[0])
                elif kind == 0:
                    retired.add(tuple(revoked))
            pending = next(order, None)
        result[n] = {
            (repo, name, kid): identities[name]
            for repo, name in grants
            if name not in dead
            for kid in keys[name]
            if kid not in retired
        }
    return result


def eligible(cut, repo, origin):
    require(origin[0] == repo, "Runner Repository")
    actual = cut.get((repo, origin[4], tuple(origin[5])))
    require(actual is not None, "Runner grant at required ordinal")
    return actual


def cases(fixture):
    rows = commands(
        [
            (w.canonical(f[0]), e, None)
            for raw in fixture.frames
            for f in [w.canonical(raw)]
            for e in f[3]
        ]
    )
    enroll = next(w.canonical(cmd)[-1][1] for _, t, cmd in rows if t == 6)
    name, first, _, platform, assurance = enroll
    repo = "acme"
    key = w.canonical(fixture.frames[5])[3][-1][2][0][5]
    grant = [repo.encode(), name.encode(), key, platform.encode(), assurance]
    questions = [[i, j, grant] for i in range(17) for j in (3, 4, 6, 13, 16)]
    questions.extend(
        [
            [6, 13, [*grant[:k], v, *grant[k + 1 :]]]
            for k, v in (
                (0, b"payroll"),
                (0, b"web"),
                (1, b"run_2"),
                (2, first),
                (2, [1, bytes(32)]),
                (3, b"darwin"),
                (4, 0),
            )
        ]
    )

    def example(trail):
        cuts = snapshots(trail, {k for a, b, _ in questions for k in (a, b)})

        def member(cut, who):
            r, n, kid, p, a = who
            return cuts[cut].get((r.decode(), n.decode(), tuple(kid))) == (
                p.decode(),
                a,
            )

        answers = []
        for i, j, who in questions:
            a, b = member(i, who), member(j, who)
            answers.append([a, b, i < j and a and b])
        return 283, [trail, questions], answers

    base = example(rows)
    require(
        not base[-1][0][0] and not base[-1][15][0] and base[-1][20][0],
        "key becomes active after rotation",
    )
    yield base
    filtered = [
        row
        for row in rows
        if not (row[1] == 7 and w.canonical(row[2])[-1][1][1][1] != repo)
    ]
    sub = example(filtered)
    require(
        sub[-1][:85] == base[-1][:85] and not sub[-1][85][0],
        "foreign grant independence",
    )
    yield sub

    # Synthetic mutations of accepted command projections. They do not
    # claim new operator signatures or replace any published slot.
    def command(n, t, arg):
        raw = encode([1, 1, "usr_alice", f"cut{n}", 1005, 5000, [t, arg]])
        return n, t, raw

    def toggle(n, state):
        return command(n, 7, [1, [state, repo, name]])

    for n in (5, 6, 7, 12, 13, 14):
        for end in (
            command(n, 8, [[0, key], "retire"]),
            command(n, 8, [[2, [name, True]], "stop"]),
            command(n, 4, [[2, name], None, key]),
            toggle(n, False),
        ):
            trial = example([*rows, end])
            require(
                trial[-1][33] == [n >= 6, n >= 13, n >= 13],
                "distinct recording and reuse prefixes",
            )
            yield trial
            yield example([*rows, end, toggle(n + 1, True)])
    delayed = [(10 if t == 7 else i, t, raw) for i, t, raw in rows]
    late = example(delayed)
    require(late[-1][33] == [False, True, False], "retroactive grant")
    yield late
    yield 283, [[*rows, (12, 8, rows[0][2])], questions], None
