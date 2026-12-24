"""Independent expected answers for signed RecordSettlement and CheckSatisfied.

Use only OpenSSL observations made on this fixture, and actual physical
Pack bytes. The success flags distinguish admissible physical evidence
from reuse at a particular policy cut. A whole parity execution need not
be a reusable narrow Receipt.
"""

from .protocol_vectors import DOMAINS
from . import core_wire as w
from .content_fixtures import GEAR, observation, published, witnesses
from .wire import require, encode


def tree_nodes(members, *roots):
    """Dependency order of the reachable Tree DAG, sharing repeated nodes."""
    done, result = set(), []
    work = [(d, False) for d in reversed(roots)]
    while work:
        d, expanded = work.pop()
        if tuple(d) in done:
            continue
        if expanded:
            done.add(tuple(d))
            result.append(d)
            continue
        work.append((d, True))
        for _, (tag, value) in reversed(w.canonical(members[(*d, 1)])[3]):
            if tag == 2:
                work.append((value[0], False))
    return result


def swap(items, i, value):
    return [*items[:i], value, *items[i + 1 :]]


def report_cases(reply, cs, point, prior, msg, obs):
    """The compared payload boundary is after signature verification."""

    def case(want, payload=msg, lease=reply, log=prior, facts=obs):
        return 288, [encode(lease), cs, point, list(log), payload, list(facts)], want

    value = w.canonical(msg)
    _, origin, inputs, (status, field) = value
    require(w.settlement(value), "signed payload")
    yield case(True)
    yield case(False, lease=None)
    yield case(False, facts=obs[:1])
    yield case(False, facts=obs[1:])
    yield case(False, encode(swap(value, 1, swap(origin, 3, origin[3] + 1))))
    yield case(False, msg[:-1])
    yield case(False, lease=swap(reply, 3, swap(inputs, 6, inputs[6] + 1)))
    cancelled = encode([1, origin, inputs, [2, [1, True, "cancelled"]]])
    yield case(True, cancelled)
    yield case(False, encode([1, origin, [2, [1, True, "cancelled"]]]))
    yield case(False, cancelled, lease=swap(reply, 3, swap(inputs, 2, [1, bytes(32)])))
    yield case(reply[2] is None, cancelled, log=[])
    other = [1, b"\x77" * 32]
    mutations = [
        other,
        other,
        other,
        other,
        other,
        not inputs[5],
        inputs[6] + 1,
        None
        if inputs[7]
        else ["acme", "main", "other", 1, other, other, "a:b", other, other, None, 1],
        other,
    ]
    for i, bad in enumerate(mutations):
        yield case(False, encode(swap(value, 2, swap(inputs, i, bad))))
    if status == 0:
        body = w.canonical(field[0])
        for k, arg in [
            (1, "else"),
            (2, other),
            (3, "other:name"),
            (4, other),
            (8, other),
            (9, other),
            (11, not body[11]),
            (12, body[12] + 1),
        ]:
            changed = [encode(swap(body, k, arg)), field[1]]
            yield case(False, encode(swap(value, 3, [0, changed])))
    elif status == 1:
        for i in [1, 2, 3, 4, 5]:
            yield case(
                False,
                encode(
                    swap(
                        value, 3, [1, swap(field, i, other if i != 5 else mutations[7])]
                    )
                ),
            )


def request_sample(origin, inputs):
    return observation(
        origin[6][0], b"wvn-job-req-v1\0" + encode([1, *origin[:3], *inputs])
    )


def queue_request(fixture):
    """Exercise all 11 fields of the published QueueTarget and the exact base."""
    raw = fixture.queue
    _, origin, inputs, (_, failure) = w.canonical(raw)
    target = inputs[7]
    spec = inputs[4]
    check = w.canonical(fixture.check)
    spec_hash = observation(1, b"wvn-check-spec-v1\0" + fixture.check)
    observation_row = request_sample(origin, inputs)
    require(
        failure[2] == inputs[1]
        and failure[5] == target
        and spec_hash[-1] == spec[-1]
        and observation_row[-1] == origin[6][-1],
        "rebound queue request",
    )
    lease = [1, origin, None, inputs, check, 5000, None, None]
    yield from report_cases(lease, spec, 200, [], raw, [observation_row, spec_hash])
    for i, x in enumerate(
        [
            "other",
            "out",
            "foreign",
            888,
            *[[1, bytes(32)]] * 2,
            "x:z",
            *[[1, bytes(32)]] * 3,
            origin[3] + 1,
        ]
    ):
        altered = swap(failure, 5, swap(target, i, x))
        payload = encode([1, origin, inputs, [1, altered]])
        yield (
            288,
            [encode(lease), spec, 200, [], payload, [observation_row, spec_hash]],
            False,
        )
    yield (
        288,
        [
            encode(lease),
            spec,
            200,
            [],
            encode([1, origin, inputs, [1, swap(failure, 2, None)]]),
            [observation_row, spec_hash],
        ],
        False,
    )


def lease_cases(fixture, members):
    """Exercise the actual five job origins, before and after the writer change."""
    prior = []
    attempts = []
    for n, wire in enumerate(fixture.frames):
        frame = w.canonical(wire)
        header = w.canonical(frame[0])
        for r, tag, body in frame[3]:
            if tag == 13:
                prior.append([n, header[3], encode([r, tag, body])])
                continue
            if tag != 14:
                continue
            sid, origin, status, _, _, _ = body
            msg = w.canonical(members[(*sid, 8)])[0]
            _, o, inputs, (kind, payload) = w.canonical(msg)
            require(o == origin and kind == status, "fixture outcome")
            cs = inputs[4]
            raw = members[(*cs, 11)]
            spec = w.canonical(raw)
            trace = next(
                (k for k, _, d in prior if w.canonical(d)[2][0] == origin), None
            )
            req = request_sample(origin, inputs)
            spec_hash = observation(cs[0], b"wvn-check-spec-v1\0" + raw)
            require(
                [req[0], req[2]] == origin[6] and [spec_hash[0], spec_hash[2]] == cs,
                "lease request observations",
            )
            skip = origin[1] == 0 and inputs[5] and spec[3] and spec[6]
            attempts.append((origin[3], skip, trace))
            ordinal = None if skip else trace
            reply = [1, origin, ordinal, inputs, spec, 5000, None, None]
            entries = [[k, d] for k, _, d in prior]
            yield from report_cases(reply, cs, n, entries, msg, [req, spec_hash])
            for endpoint in (n, 2):
                prefix = fixture.frames[:endpoint]
                yield 381, [prefix, encode(reply), cs, [req, spec_hash]], endpoint == n
            yield (
                381,
                [fixture.frames[:n], encode(reply[:-1]), cs, [req, spec_hash]],
                False,
            )
            if ordinal is not None:
                yield (
                    381,
                    [fixture.frames[:ordinal], encode(reply), cs, [req, spec_hash]],
                    False,
                )
            for epoch in [header[3], header[3] + 1]:
                yield (
                    299,
                    [
                        encode([r, tag, body]),
                        msg,
                        raw,
                        n,
                        epoch,
                        list(prior),
                        [req, spec_hash],
                    ],
                    True,
                )

            def example(
                expected, data=reply, cut=n, rows=entries, obs=(req, spec_hash)
            ):
                return 248, [encode(data), cs, cut, list(rows), list(obs)], expected

            yield example(True)
            yield example(True, swap(reply, 5, 5001))
            yield example(
                False,
                swap(reply, 2, (trace if trace is not None else 0) if skip else None),
            )
            yield example(False, swap(reply, 4, swap(spec, 6, not spec[6])))
            yield example(False, obs=[req])
            if not skip:
                yield example(False, cut=trace)
                yield example(False, rows=[])
                yield example(False, rows=[[trace, encode([r, 13, [origin, cs]])]])
    require(
        attempts
        == [
            (1, True, None),
            (2, False, 5),
            (3, True, None),
            (4, False, 9),
            (5, True, None),
        ],
        "parity and release dispatch ordinals",
    )


def augmented(reader, kind, body, serial):
    from .log_fixtures import pack, incarnation
    from .content_fixtures import preimage

    p = encode(body)
    sample = observation(1, preimage(kind, p))
    d = [1, sample[-1]]
    data, meta = pack("acme", incarnation(1, serial), [(d, kind, p)])
    rows = reader[0] + [[encode(meta), data]]
    extra = [sample, *witnesses(data)]
    return d, [rows, reader[1], reader[2] + extra, *reader[3:]]


def policies(members):
    (alg, mid, _), raw = next((k, v) for k, v in members.items() if k[2] == 13)
    p = w.canonical(raw)
    actual = {}
    for (a, b, kind), v in members.items():
        if kind != 9:
            continue
        row = w.canonical(w.canonical(v)[0])
        entry = [row[4], row[6], row[5], [row[7]], [row[13]], 100, None]
        require(actual.setdefault(row[3], entry) == entry, "consistent policy proposal")
    require(
        set(dict(p[5].items))
        == set(actual)
        == {"rust:compile", "release:mobile", "smoke:boot"}
        and all(cfg[:5] == actual[name][:5] for name, cfg in p[5].items),
        "populated checks",
    )
    return [alg, mid], p, swap(p, 5, actual)


def configured_cases(members, controls, actions, ctx, reader, shape):
    original, p, patch = policies(members)
    yield 268, [encode(p), encode(p)], [True, True, True]
    yield 268, [encode(p), encode(patch)], [True, True, False]
    key, known = augmented(reader, 13, patch, 100)
    root, spec, scope, _ = shape[0]
    snapshot = [1355, root, scope, root, scope, 0, 0, ctx[1], []]
    decision = [b"acme", b"rust:compile", key, snapshot, ctx[2], None]

    def trial(want, window=decision, ev=actions[0], source=known):
        return 269, [window, ev, source], want

    yield trial(True)
    yield trial(True, swap(decision, 2, original))
    yield trial(False, swap(decision, 2, [1, bytes(32)]))
    yield trial(False, swap(decision, 1, b"smoke:boot"))
    yield trial(False, ev=actions[1])
    other = [1, bytes(32)]
    for i, val in enumerate([1356, shape[2][0], other, root, other, 1, 1, []]):
        yield trial(i in (3, 4), swap(decision, 3, swap(snapshot, i, val)))
    old = patch[5]["rust:compile"]
    for i, val in enumerate([other, "macos", 0, ["other"], [other], 99, 2]):
        changed = {**patch[5], "rust:compile": swap(old, i, val)}
        d, catalog = augmented(reader, 13, swap(patch, 5, changed), 121 + i)
        yield trial(False, swap(decision, 2, d), source=catalog)
    # Changing a path outside the selection is safe only while *all*
    # qualification evidence and all current runner grants remain live.
    tree = w.canonical(members[(*root, 1)])
    cross = swap(tree, 3, sorted([["guide.md", [1, [b"main.rs"]]], *tree[3]]))
    cand, all_rows = augmented(known, 1, cross, 200)
    valid = [encode(controls), 0, 0, *actions]
    delta = [*decision[:3], swap(snapshot, 1, cand), [*ctx[2], cand], valid]
    yield trial(True, delta, source=all_rows)
    yield trial(False, swap(delta, 5, None), source=all_rows)
    yield trial(False, swap(delta, 5, swap(valid, 2, 1)), source=all_rows)
    for i in range(len(reader[5])):
        uses = reader[5][:i] + reader[5][i + 1 :]
        yield trial(False, delta, source=swap(all_rows, 5, uses))
    edited = swap(cross, 3, sorted([["guide.rs", [1, [b"main.rs"]]], *tree[3]]))
    touched, with_change = augmented(known, 1, edited, 201)
    changed = [*decision[:3], swap(snapshot, 1, touched), [*ctx[2], touched], valid]
    yield trial(False, changed, source=with_change)


def failing_release(fixture, members, actions, ctx, known, shape):
    """Reuse the actual signed deterministic failure at a hypothetical release
    cut on its negative fixture. No such release was published in the chain.
    """
    _, _, patch = policies(members)
    pid, all_rows = augmented(known, 13, patch, 203)
    root, _, scope, _ = shape[2]
    action = actions[2]
    sid = w.canonical(action[0])[2][0]
    _, _, (_, (prior, pins, *caller)) = w.canonical(fixture.frames[11])[3][0]
    rel = swap(swap(swap(prior, 5, root), 6, pid), 12, ["rust:compile"])
    now = 1400
    context = [now, 0, ctx[1], pid]
    cfg = [
        b"acme",
        b"rust:compile",
        pid,
        [now, root, scope, root, scope, 0, 0, ctx[1], []],
        tree_nodes(members, root),
        None,
    ]

    def example(want, b=rel, ids=None, entry=action, source=all_rows):
        pub = encode(["acme", 18, [0, [b, pins, *caller]]])
        fail = encode(["acme", 18, [1, [rel[2], 2, [sid] if ids is None else ids]]])
        return 271, [pub, fail, context, [[cfg, entry]], source], want

    yield example(True)
    yield example(False, prior)
    yield example(False, swap(rel, 12, []))
    yield example(False, swap(rel, 5, prior[5]))
    yield example(False, ids=[prior[7]])
    yield example(False, entry=actions[0])
    yield example(False, source=swap(all_rows, 1, [sid]))
    yield example(False, source=swap(all_rows, 5, all_rows[5][:-1]))


def resolution_cases(tool, temp, fixture, members, actions, ctx, reader, shape):
    """Single-step history on the two signed qualification fixtures.

    New landing and policy records are synthetic. Upstream admissions and the
    assignment of a compiled policy to a revision are explicit inputs.
    """
    from .log_fixtures import FixtureKey, incarnation

    repo = "acme"
    name = "rust:compile"
    base = w.canonical(fixture.frames[4])[3][0][2]
    first, good, intent = base[1:4]
    failing = shape[2][0]
    _, _, patch = policies(members)
    pid, catalog = augmented(reader, 13, patch, 213)
    rev = w.canonical(members[(*first, 6)])
    cid = "next"
    body = [
        1,
        repo,
        cid,
        first,
        [first],
        [0, {"main.rs": [4, []]}],
        failing,
        intent,
        True,
        1,
        None,
        rev[-2],
        1300,
    ]
    second, src = augmented(catalog, 6, body, 214)
    original = w.canonical(fixture.frames[8])[3][0]
    approve = original[2][1][5][0][1]
    signer = FixtureKey(tool, temp, 2, "alice_root")
    require(signer.kid == approve[1][1], "fixture approver")
    msg = encode(
        [
            1,
            repo,
            cid,
            "main",
            second,
            failing,
            first,
            "usr_alice",
            "usr_alice",
            0,
            "review",
            1302,
        ]
    )
    item = [
        cid,
        [msg, [0, signer.kid], signer.sign("approval", msg)],
        second,
        first,
        failing,
        None,
        intent,
        1310,
        True,
    ]
    required = [w.canonical(part[0]) for part in src[0]]

    def land(line=item):
        win = [repo, "main", first, pid, pid, [line], [], [], [], required, None, None]
        return [
            repo,
            17,
            [incarnation(1, 215), win, *original[2][2:4], "new", *original[2][-2:]],
        ]

    require(w.entry(land()), "branch fixture")
    header = [incarnation(1, 216), repo, "main", name, first]
    tips = [0, 1]

    def probe(n):
        root, _, scope, _ = shape[n]
        snap = [1355, root, scope, good, shape[0][2], 0, 0, ctx[1], []]
        return [pid, [b"acme", name.encode(), pid, snap, ctx[2], None], [actions[n]]]

    start, stop = probe(0), probe(2)

    def trial(
        want,
        pair=(start, stop),
        input_rows=src,
        step=item,
        results=(True, False),
        policy=pid,
        assessment=first,
        changed=False,
        answer=None,
    ):
        keys = [pid, pid if not changed else good]
        pts = [
            [first, base[0], keys[0], results[0]],
            [second, cid, keys[1], results[1]],
        ]
        path = [*header, tips, pts]
        history = [first, [land(step)]]
        session = [
            1,
            *header,
            changed,
            [first, second],
            tips,
            list(results),
            2,
            0,
            1,
            0,
        ]
        report = [0, [1, second, cid, not changed if answer is None else answer]]
        return (
            280,
            [
                encode(path),
                encode(history),
                assessment,
                policy,
                list(pair),
                input_rows,
                encode(session),
                encode(report),
            ],
            want,
        )

    yield trial(True)
    yield trial(None, answer=False)
    yield trial(None, policy=first)
    yield trial(None, assessment=second)
    yield trial(None, changed=True)
    b = swap(stop, 0, good)
    yield trial(False, pair=(start, b), changed=True)
    yield trial(None, pair=(start, b), changed=True, answer=True)
    yield trial(None, pair=(stop, start))
    yield trial(None, pair=(start,))
    yield trial(None, pair=(start, stop, stop))
    yield trial(None, results=(False, True))
    for k, val in ((2, first), (3, second), (4, good), (6, first), (8, False)):
        yield trial(None, step=swap(item, k, val))
    for i, b in enumerate((start, stop)):

        def change(*, cfg=b[1], rows=b[2]):
            return trial(None, pair=swap([start, stop], i, [pid, cfg, rows]))

        yield change(rows=[])
        yield change(rows=[actions[1]])
        yield change(cfg=swap(b[1], 1, b"smoke:boot"))
        for j, value in (
            (0, 1356 if not i else 1),
            (1, good if i else failing),
            (2, first),
            (7, []),
        ):
            yield change(cfg=swap(b[1], 3, swap(b[1][3], j, value)))
    for i in (0, 1, 4):
        yield trial(None, input_rows=swap(src, 5, src[5][:i] + src[5][i + 1 :]))
    for d in [pid, first, second, shape[0][2], shape[2][2]]:
        yield trial(None, input_rows=swap(src, 1, [d]))


def control_leases(tool, temp, controls, shape, reader, actions, members, trial):
    """Re-sign the negative job. No fixture pin, ID or signature is borrowed."""
    from .content_fixtures import preimage
    from .log_bytes import Signatures, index
    from .log_fixtures import FixtureKey, incarnation, named, pack

    runner = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
    verified = Signatures(tool, temp)
    verified.enroll(runner.kid, runner.vk)
    repo, _, fields = controls
    prior_id = fields[8]
    source = actions[2]
    slot = w.canonical(source[0])[2]
    old = slot[5][0]
    command = w.canonical(members[(*prior_id, 8)])[0]
    _, origin, lease, (_, report) = w.canonical(command)
    require(
        lease[5] and origin[5] == runner.kid and report[1] == fields[9],
        "signed negative",
    )
    for i, (strict, same) in enumerate(
        ((True, False), (False, False), (True, True), (False, True))
    ):
        root, _, scope_id, _ = shape[0 if same else 2]
        inputs = swap(swap(swap(lease, 5, strict), 0, root), 3, scope_id)
        use = request_sample(origin, inputs)
        job = swap(origin, 6, [use[0], use[2]])
        result = swap(swap(report, 1, root), 4, scope_id)
        msg = encode([1, job, inputs, [1, result]])
        sig = runner.sign("settlement", msg)
        verified.verify("settlement", msg, runner.kid, sig)
        sid = named("settlement", msg)
        groups = [
            ((a, d), role, raw)
            for (a, d, role), raw in index(source[3][0])[1].items()
            if role != 8 and (not same or role == 11)
        ]
        if same:
            # The passing run is a sibling. Repeat all used scope rows here.
            groups.extend(
                ((a, d), role, raw)
                for (a, d, role), raw in index(actions[0][3][0])[1].items()
                if role in (10, 14)
            )
        signed = encode([msg, sig])
        groups.append((sid, 8, signed))
        data, meta = pack(repo, incarnation(1, 2000 + i), groups)
        index(data)
        entry = encode([repo, 14, [sid, job, 1, None, None, [meta]]])
        negative = [entry, *source[1:3], [data], *source[4:]]
        current = [
            [encode(meta), data] if m == encode(old) else [m, b] for m, b in reader[0]
        ]
        facts = [*reader[2], *witnesses(data)]
        for obs in (use, observation(1, preimage(8, signed))):
            if obs not in facts:
                facts.append(obs)
        live = [
            current,
            reader[1],
            facts,
            *reader[3:5],
            [*reader[5][:4], verified.observed[-1][1][5]],
        ]
        pins = [meta if m == old else m for m in fields[11]]
        qualified = swap(swap(swap(fields, 9, root), 8, sid), 11, pins)
        yield trial(
            strict and not same,
            body=qualified,
            rows=[*actions[:2], negative],
            read=live,
        )


def qualification_cases(fixture, packs, members, samples, verified, tool, temp, codec):
    controls = w.canonical(fixture.frames[7])[3][0]
    fields = controls[2]
    base = w.canonical(fixture.frames[4])[3][0][2]
    rev, root = base[1:3]
    prior = [[encode(m), packs[encode(m)]] for m in base[7]]
    require([rev, root] == fields[4:6], "qualification revision")
    payload, _, _, entries = w.canonical(fixture.frames[6])
    h = w.canonical(payload)
    uses = []
    actions = []
    catalog = list(prior)
    blobs = w.canonical(members[(*root, 1)])[3]
    blob = dict(blobs)["main.rs"][1][0]
    asset = dict(blobs)["asset.bin"][1][0]
    shape = []
    for item in entries:
        sid, origin, kind, rid, _, added = item[2]
        msg, _ = w.canonical(members[(*sid, 8)])
        sig = verified[DOMAINS.index("settlement"), msg]
        binds = sig[4]
        uses.append(sig[5])
        if kind == 0:
            claim, _ = w.canonical(members[(*rid, 9)])
            uses.append(verified[DOMAINS.index("receipt"), claim][5])
            row = w.canonical(claim)
            shape.append([row[8], row[4], row[9], not row[11]])
        else:
            body = w.canonical(msg)[3][1]
            shape.append([body[1], body[3], body[4], False])
        actions.append(
            [encode(item), sig[1], prior, [packs[encode(m)] for m in added], h[3], h[5]]
        )
        catalog.extend([[encode(m), packs[encode(m)]] for m in added])
    require(len(actions) == 3 and len(uses) == 5, "qualification cohort")
    live = [b"acme", b"run_1", sig[0], b"linux", 1]
    ctx = [1275, [live], tree_nodes(members, root, fields[9]), 0, 0, 0]
    reader = [catalog, [], [*samples.values(), binds], codec, GEAR, uses]
    from . import check_history

    yield from check_history.cases(fixture, members, actions, reader, tool, temp)

    def trial(want, *, body=fields, snap=ctx, rows=actions, read=reader):
        return 266, [encode(swap(controls, 2, body)), snap, *rows, read], want

    yield trial(True)
    yield from control_leases(
        tool, temp, controls, shape, reader, actions, members, trial
    )
    pins = fields[11]
    for index, row in enumerate(pins):
        for j in (6, 8, 9):
            edited = swap(row, j, row[j] + 1)
            yield trial(False, body=swap(fields, 11, swap(pins, index, edited)))
    yield trial(False, body=swap(fields, 11, [*pins, pins[0]]))
    yield trial(False, body=swap(fields, 11, []))
    for i, parts in enumerate(shape):

        def probe(want, req=parts, state=reader, trees=ctx[2]):
            return 267, [b"acme", *req, trees, state], want

        yield probe(True)
        yield probe(False, swap(parts, 3, not parts[3]))
        yield probe(False, swap(parts, 2, shape[(i + 1) % 3][2]))
        yield probe(False, trees=[])
        yield probe(False, state=swap(reader, 1, [parts[2]]))
        yield probe(i == 2, state=swap(reader, 1, [blob]))
        stripped = [s for s in reader[2] if [s[0], s[2]] != asset]
        require(len(stripped) + 1 == len(reader[2]), "whole-file observation")
        yield probe(i != 1, state=swap(reader, 2, stripped))
    yield from resolution_cases(
        tool, temp, fixture, members, actions, ctx, reader, shape
    )
    yield from configured_cases(members, controls, actions, ctx, reader, shape)
    yield from failing_release(fixture, members, actions, ctx, reader, shape)
    other = [1, bytes(32)]
    for i, val in enumerate(
        (
            "wrong:check",
            other,
            "other",
            0,
            other,
            fields[9],
            fields[7],
            fields[6],
            other,
            root,
            "missing other.rs",
        )
    ):
        yield trial(False, body=swap(fields, i, val))
    for k, val in enumerate((1259, [], [root], 1, 1, 1)):
        yield trial(False, snap=swap(ctx, k, val))
    for k, val in enumerate((b"payroll", b"retired", other, b"other", 0)):
        yield trial(False, snap=swap(ctx, 1, [swap(live, k, val)]))
    yield trial(False, rows=[actions[1], actions[0], actions[2]])
    for i, item in enumerate(actions):
        # A sibling offering the same bytes does not replace the entry's own visibility.
        yield trial(False, rows=swap(actions, i, swap(item, 3, [])))
    for i in range(len(uses)):
        yield trial(False, read=swap(reader, 5, uses[:i] + uses[i + 1 :]))
    for i in range(len(catalog)):
        yield trial(False, read=swap(reader, 0, catalog[:i] + catalog[i + 1 :]))
    for d in (blob, *fields[6:9]):
        yield trial(False, read=swap(reader, 1, [d]))


def selections(bundle):
    """A Release may select fewer build artifacts. A selected pair must match."""
    ((name, value),) = bundle[11].items
    require(name == "app/mobile.ipa" and value[0] == 0, "Release fixture artifact")
    yield {}, True
    yield {"other.ipa": value}, False
    yield {name: [0, swap(value[1], 4, "other")]}, False


def release_cases(
    fixture, members, action, history, observed, verify, claim, live, codec
):
    def entry(n):
        return w.canonical(fixture.frames[n])[3][0]

    publish, verdict = entry(11), entry(13)
    bundle, pins, *caller = publish[2][1]
    require(len(pins) == 3, "pinned release")
    root = claim[8]
    reader = [history, [], observed, codec, GEAR, verify]
    pid, _, policy = policies(members)
    other_policy, aug = augmented(reader, 13, policy, 101)
    require(bundle[6] == pid, "release binds declared policy")
    check = claim[3].encode()
    build = check == b"release:mobile"
    clock = 1340 if build else 1365
    cfg = [
        b"acme",
        check,
        pid,
        [clock, root, claim[9], root, claim[9], 0, 0, [live], []],
        tree_nodes(members, root),
        None,
    ]

    def publication(data=bundle, required=pins):
        return encode(["acme", 18, [0, [data, required, *caller]]])

    zero = [1, bytes(32)]
    if build:

        def example(
            want,
            pub=publication(),
            branch=b"main",
            land=entry(8),
            cut=cfg,
            sources=reader,
        ):
            return 270, [pub, branch, encode(land), cut, action, sources], want

        yield example(False, cut=swap(cfg, 2, other_policy), sources=aug)
        yield example(True)
        for i in range(len(pins)):
            yield example(False, publication(required=pins[:i] + pins[i + 1 :]))
        yield example(False, publication(required=pins + pins[:1]))
        for i, val in (
            (1, "payroll"),
            (3, "unknown"),
            (4, zero),
            (5, zero),
            (6, zero),
            (7, zero),
            (8, zero),
            (12, []),
        ):
            yield example(False, publication(swap(bundle, i, val)))
        # Operation 270 isolates eligibility and pins. The signed request
        # and the full history are validated separately in operation 324.
        for selected, matches in selections(bundle):
            yield example(matches, publication(swap(bundle, 11, selected)))
        yield example(False, branch=b"trunk")
        yield example(False, land=w.canonical(fixture.frames[8])[3][1])
        yield example(False, sources=swap(aug, 5, verify[:1]))
        yield example(False, sources=swap(aug, 1, [bundle[11].items[0][1][1][0]]))
        return
    context = [clock, 0, [live], pid]
    rid, _, ids = verdict[2][1]

    def finish(keys=ids, code=1):
        return encode(["acme", 18, [1, [rid, code, keys]]])

    def example(
        want, raw=finish(), pub=publication(), ctx=context, rows=None, sources=reader
    ):
        return (
            271,
            [pub, raw, ctx, [[cfg, action]] if rows is None else rows, sources],
            want,
        )

    yield example(
        False,
        ctx=swap(context, 3, other_policy),
        rows=[[swap(cfg, 2, other_policy), action]],
        sources=aug,
    )
    yield example(True)
    yield example(False, finish(code=2))
    yield example(False, finish([zero]))
    yield example(False, finish([]), rows=[])
    yield example(False, finish(ids * 2), rows=[[cfg, action]] * 2)
    empty = publication(swap(bundle, 12, []))
    yield example(True, finish([]), pub=empty, rows=[])
    yield example(False, finish([], 2), pub=empty, rows=[])
    yield example(False, pub=empty)
    yield example(False, pub=publication(swap(bundle, 12, ["release:mobile"])))
    yield example(False, ctx=swap(context, 0, clock + 1))
    yield example(False, ctx=swap(context, 1, 1))
    yield example(False, ctx=swap(context, 2, []))
    yield example(False, ctx=swap(context, 3, zero))
    yield example(False, rows=[[swap(cfg, 0, b"payroll"), action]])
    yield example(False, sources=swap(aug, 5, verify[1:]))


def declared_cases(
    fixture, action, history, observations, signatures, claim, enrolled, codec
):
    """Read the governing policy bound by the landing and release entries."""
    from . import runner_prefix
    from .log_bytes import index

    members = {key: b for _, p in history for key, b in index(p)[1].items()}
    frames = [w.canonical(raw) for raw in fixture.frames]
    headers = [w.canonical(f[0]) for f in frames]
    commands = runner_prefix.commands(
        [(h, e, None) for h, f in zip(headers, frames, strict=True) for e in f[3]]
    )
    i, j = {"rust:compile": (6, 8), "release:mobile": (10, 11), "smoke:boot": (12, 13)}[
        claim[3]
    ]
    require(
        action[0] == encode(frames[i][3][0]) and action[-1] == headers[i][5],
        "committed settlement ordinal",
    )
    root, now = claim[8], headers[j][5]
    identity = (claim[1], enrolled[1].decode(), tuple(claim[2]))
    for cut in runner_prefix.snapshots(commands, [i, j]).values():
        require(cut.get(identity) == (claim[6], claim[5]), "both enrollment cuts")
    # Read the one policy from the actual TreePack declared at ordinal 4.
    declared = frames[4][3][0][2][7][1]
    require(encode(declared) == history[1][0], "declared configuration Pack")
    [((alg, d, _), raw)] = [
        (k, v) for k, v in index(history[1][1])[1].items() if k[2] == 13
    ]
    policy = [alg, d]
    check = dict(w.canonical(raw)[5].items).get(claim[3])
    require(
        check
        == [
            claim[4],
            claim[6],
            claim[5],
            [claim[7]],
            [claim[13]],
            None,
            1 if claim[3] == "smoke:boot" else None,
        ],
        "fixture policy declaration",
    )
    reader = [history, [], observations, codec, GEAR, signatures]
    decision = [
        b"acme",
        claim[3].encode(),
        policy,
        [now, root, claim[9], root, claim[9], 0, 0, [enrolled], []],
        tree_nodes(members, root),
        None,
    ]

    def admit(want, rows=commands, k=i, n=j, cfg=decision, src=reader):
        return 284, [rows, k, n, cfg, action, src], want

    yield admit(True)
    yield admit(False, k=j)
    yield admit(False, n=i)
    yield admit(False, rows=[])
    yield admit(False, cfg=swap(decision, 2, [1, bytes(32)]))
    yield admit(False, src=swap(reader, 5, signatures[:1]))
    yield admit(False, src=swap(reader, 0, history[:1] + history[2:]))
    # Prior permission lost at use, absent at recording, and only lost
    # after use. Mutations here start at the authenticated-command boundary.
    for t, permit in ((i - 1, False), (i, False), (j - 1, False), (j, True)):
        revoke = encode(
            [1, 1, "usr_alice", "revoke", 1000, 5000, [8, [[0, claim[2]], "retire"]]]
        )
        yield admit(permit, rows=[*commands, (t, 8, revoke)])
    yield admit(False, rows=[(i if t == 7 else k, t, bs) for k, t, bs in commands])

    if i == 6:
        return
    publication = encode(frames[11][3][0])
    if i == 10:
        yield (
            270,
            [publication, b"main", encode(frames[8][3][0]), decision, action, reader],
            True,
        )
    else:
        ctx = [now, 0, [enrolled], policy]
        yield (
            271,
            [publication, encode(frames[13][3][0]), ctx, [[decision, action]], reader],
            True,
        )


def observations(fixture, owner="acme"):
    """The same Store at the decision prefix, before tag 20."""
    from .log_bytes import index

    admitted = {
        encode(meta)
        for frame in fixture.frames
        for repo, tag, body in w.canonical(frame)[3]
        if repo == owner and tag in (10, 14)
        for meta in body[7 if tag == 10 else 5]
    }
    packs = {}
    samples = {}
    members = {}
    codec = []
    for op, args, size in published(fixture):
        if op != 235 or size is None:
            continue
        encoded, raw = args[1][0]
        if encoded not in admitted:
            continue
        if encoded not in packs:
            packs[encoded] = raw
            members.update(index(raw, codec=codec)[1])
        for obs in args[2]:
            samples[tuple(obs[:2])] = obs
    for (a, d, k), raw in members.items():
        if k == 2:
            _, whole, size, parts = w.canonical(raw)
            content = b"".join(members[(*chunk, 4)] for chunk, _ in parts)
            call = observation(whole[0], content)
            require(
                len(content) == size and call[2] == whole[1], "reconstructed WholeBlob"
            )
            samples[tuple(call[:2])] = call
        if k != 8:
            continue
        settlement = w.canonical(w.canonical(raw)[0])
        origin, inputs = settlement[1:3]
        item = request_sample(origin, inputs)
        require(item[2] == origin[6][1], "observed job hash")
        samples[tuple(item[:2])] = item
    return packs, members, samples, codec


def cases(fixture, signatures, tool, temp):
    packs, members, samples, codec = observations(fixture)
    yield from queue_request(fixture)
    yield from lease_cases(fixture, members)
    verified = {(kind, req[3]): req for kind, req in signatures}
    yield from qualification_cases(
        fixture, packs, members, samples, verified, tool, temp, codec
    )
    history = []
    for frame in fixture.frames:
        encoded_header, _, _, entries = w.canonical(frame)
        header = w.canonical(encoded_header)
        prior = list(history)
        # Later presence is deliberately insufficient at the original ordinal.
        for repo, tag, body in entries:
            if repo == "acme" and tag in (10, 14):
                for m in body[7 if tag == 10 else 5]:
                    history.append([encode(m), packs[encode(m)]])
        for item in entries:
            repo, tag, body = item
            if tag != 14 or body[2] != 0:
                continue
            sid, origin, _, rid, _, added = body
            settlement, _ = w.canonical(members[(*sid, 8)])
            payload, _ = w.canonical(members[(*rid, 9)])
            a = verified[DOMAINS.index("settlement"), settlement]
            b = verified[DOMAINS.index("receipt"), payload]
            c = w.canonical(payload)
            require(a[0] == b[0] == c[2] and a[1] == b[1], "one enrolled signer")
            raw_key = a[1]
            observed = [*samples.values(), a[4]]
            verify = [a[5], b[5]]
            build = origin[1] == 2
            spec, env = members[(*c[4], 11)], members[(*c[13], 12)]
            identity = [repo.encode(), origin[2].encode(), c[4], b"linux", 1]
            enrolled = [repo.encode(), b"run_1", origin[5], b"linux", 1]
            policy = [identity, spec, [b"default"], [c[13]], None, 100]
            action = [
                encode(item),
                raw_key,
                prior,
                [packs[encode(m)] for m in added],
                header[3],
                header[5],
            ]
            if origin[3] != 2:
                yield from declared_cases(
                    fixture, action, list(history), observed, verify, c, enrolled, codec
                )
            if origin[3] in (4, 5):
                yield from release_cases(
                    fixture,
                    members,
                    action,
                    history,
                    observed,
                    verify,
                    c,
                    enrolled,
                    codec,
                )
            snap = [c[21] + 100, c[8], c[9], c[8], c[9], 0, 0, [enrolled], []]
            accept = [True, True]
            inadmissible = [False, False]
            stale = [True, False]

            def example(
                expected,
                *,
                cfg=policy,
                view=snap,
                environment=env,
                entry=action,
                catalog=history,
                erased=None,
                uses=verify,
                inputs=observed,
            ):
                return [
                    242,
                    [
                        cfg,
                        view,
                        environment,
                        entry,
                        catalog,
                        erased or [],
                        inputs,
                        codec,
                        GEAR,
                        uses,
                    ],
                    expected,
                ]

            if origin[3] == 2:
                # Whole-tree parity uses a strict CheckSpec with a non-strict Receipt.
                # Physical evidence is available but equality of effective modes fails.
                yield example(stale)
                continue
            yield example(accept)
            if build:
                blob = c[18].items[0][1][1][0]
                yield example(inadmissible, erased=[blob])
                yield example(inadmissible, catalog=history[1:])
                yield example(stale, cfg=swap(policy, 1, fixture.check))
                continue
            if origin[3] != 1:
                continue
            yield from driver_cases(tool, temp, example(accept))
            other = [1, b"\x77" * 32]
            # Change either clock, grant, identity, live environment, taint,
            # candidate, qualification or generation without touching the signatures.
            for field, value in (
                (0, c[21] + 101),
                (0, c[21] - 1),
                (2, other),
                (5, 1),
                (6, 1),
                (5, (1 << 63) - 1),
                (7, []),
                (7, [swap(enrolled, 1, b"other")]),
                (7, [swap(enrolled, 2, other)]),
                (7, [swap(enrolled, 3, b"other")]),
            ):
                yield example(stale, view=swap(snap, field, value))
            changed = swap(snap, 1, other)
            yield example(stale, view=changed)
            yield example(accept, view=swap(changed, 8, [identity]))
            yield example(stale, view=swap(changed, 8, [swap(identity, 2, other)]))
            yield example(stale, view=swap(swap(snap, 5, (1 << 63) - 2), 6, 1))
            for field, value in (
                (0, b"other"),
                (1, b"other"),
                (2, other),
                (3, b"other"),
                (4, 0),
            ):
                yield example(stale, cfg=swap(policy, 0, swap(identity, field, value)))
            for field, value in (
                (2, [b"other"]),
                (3, [other]),
                (4, c[17] + 1),
                (5, 99),
            ):
                yield example(stale, cfg=swap(policy, field, value))
            yield example(accept, cfg=swap(policy, 4, c[17]))
            yield example(stale, environment=fixture.build_env)
            yield example(inadmissible, inputs=[s for s in observed if s[2] != c[4][1]])
            for mid in (sid, rid, c[8], c[9], c[4], c[13]):
                yield example(inadmissible, erased=[mid])
            scope = w.canonical(members[(*c[9], 10)])
            yield example(inadmissible, erased=[scope[2][0]])
            for removed in (sid, rid, c[9], c[13], scope[2][0]):
                yield example(
                    inadmissible, inputs=[s for s in observed if s[2] != removed[1]]
                )
            yield example(inadmissible, entry=swap(action, 3, []))
            yield example(accept, entry=swap(action, 4, header[3] + 1))
            yield example(inadmissible, entry=swap(action, 4, 0))
            yield example(
                inadmissible, entry=swap(action, 5, (1 << 63) - 1 - 100000000)
            )
            yield example(inadmissible, catalog=prior)
            yield example(inadmissible, catalog=history + history)
            for i in (0, 1):
                yield example(inadmissible, uses=[verify[i]])
                yield example(
                    inadmissible, uses=swap(verify, i, swap(verify[i], 5, False))
                )
                yield example(
                    inadmissible, uses=swap(verify, i, swap(verify[i], 2, b"foreign"))
                )
            # The frame must bind the complete JobOriginKey inside SignedSettlement.
            for i, value in (
                (1, 1),
                (2, "x"),
                (3, 19),
                (4, "other"),
                (5, other),
                (6, other),
                (7, 42),
            ):
                other_entry = swap(item, 2, swap(body, 1, swap(origin, i, value)))
                yield example(inadmissible, entry=swap(action, 0, encode(other_entry)))


def driver_cases(tool, temp, base):
    """Sign both positive and structurally unusable driver examples.

    Bind a new job request, CheckSpec, Receipt and settlement for each
    case. Keeping all four identities current isolates the path rule.
    This family is independent of the signed history fixtures.
    """
    from .log_fixtures import FixtureKey, named, pack, incarnation
    from .log_bytes import Signatures, index

    cfg, cut, env, action, _, erased, obs, codec, gear, _ = base[1]
    wire, vk, prior, [old_pack], epoch, now = action
    repo, tag, body = w.canonical(wire)
    _, origin, status, receipt_id, target, _ = body
    _, members = index(old_pack)
    payload = w.canonical(w.canonical(members[(*receipt_id, 9)])[0])
    scope_id = payload[9]
    scope = members[(*scope_id, 10)]
    page_id = w.canonical(scope)[2][0]
    page = members[(*page_id, 14)]
    files = w.canonical(page)[2]
    blob = files.items[0][1][1][0]
    directory = temp / "driver-examples"
    directory.mkdir()
    runner = FixtureKey(tool, directory, 1, "runner_1_rot_mldsa")
    require(runner.kid == origin[5] and encode(runner.vk) == vk, "test identity")
    verifier = Signatures(tool, directory)
    verifier.enroll(runner.kid, runner.vk)
    from . import environment_vectors

    yield from environment_vectors.signed(base, runner, verifier)
    for i, (keys, usable) in enumerate(
        (
            (["z", "aa"], True),
            (["a/x", "a/y"], True),
            (["a", "a/b"], False),
            (["x", "x-", "x/y"], False),
            (["Readme/a", "readme/b"], False),
            (["Ω/a", "ω/B"], False),
            (["ß/a", "ss/b"], True),
            (["ẞ/a", "ß/b"], False),
        )
    ):
        spec = encode(swap(w.canonical(cfg[1]), 7, {k: [blob, False] for k in keys}))
        require(w.check(w.canonical(spec)) == usable, "expected driver shape")
        check_id = named("check-spec", spec)
        # Match the fixture's job request convention for a strict Check.
        args = [
            payload[8],
            None,
            payload[8],
            scope_id,
            check_id,
            True,
            0,
            None,
            None,
            None,
        ]
        request = encode([1, repo, *origin[1:3], *args])
        source = swap(origin, 6, named("job-req", request))
        receipt = encode(swap(payload, 4, check_id))
        signed = [receipt, runner.sign("receipt", receipt)]
        result = encode([1, source, args, [0, signed]])
        settled = [result, runner.sign("settlement", result)]
        verifier.verify("settlement", result, runner.kid, settled[1])
        verifier.verify("receipt", receipt, runner.kid, signed[1])
        uses = [row[1][5] for row in verifier.observed[-2:]]
        rid = named("receipt", receipt)
        sid = named("settlement", result)
        raw, meta = pack(
            repo,
            incarnation(1, 100 + i),
            [
                (scope_id, 10, scope),
                (rid, 9, encode(signed)),
                (sid, 8, encode(settled)),
                (check_id, 11, spec),
                (payload[13], 12, env),
                (page_id, 14, page),
            ],
        )
        if usable:
            index(raw)
        entry = encode([repo, tag, [sid, source, status, rid, target, [meta]]])
        identity = swap(cfg[0], 2, check_id)
        policy = [identity, spec, *cfg[2:]]
        action = [entry, vk, prior, [raw], epoch, now]
        catalog = [*prior, [encode(meta), raw]]
        inputs = [*obs, *witnesses(raw)]
        for domain, value in (
            ("job-req", request),
            ("check-spec", spec),
            ("receipt", receipt),
            ("settlement", result),
        ):
            inputs.append(observation(1, f"wvn-{domain}-v1\0".encode() + value))
        yield [
            242,
            [policy, cut, env, action, catalog, erased, inputs, codec, gear, uses],
            [usable, usable],
        ]
