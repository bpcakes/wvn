"""Replay freshness, custody, scope, lease, and authenticated writer boundaries."""

from itertools import product
from . import core_wire as w
from .content_fixtures import observation
from .log_bytes import (
    declared_seeds,
    header_root,
    index,
    physical,
    read_stream,
    slots_for_history,
)
from .log_fixtures import components, incarnation, named
from .wire import encode, rejects, require


def replace(items, i, value):
    return [*items[:i], value, *items[i + 1 :]]


def frame_cases(fixture, uses, *, controls=True):
    from .log_interop import hash_inputs

    by_body = {r[3]: r for tag, r in uses if tag == 14}
    rows = list(hash_inputs(fixture.frames))
    require(len(by_body) == len(rows) == len(fixture.frames), "writer observations")
    anchor = rows[0][0]
    prev = None
    for i, (_, src, hashes) in enumerate(rows):
        frame = w.canonical(src[1])
        writer = w.canonical(frame[0])[4].encode()
        key, vk, _, _, pub, u = by_body[frame[0]]
        live = [] if i == 0 else [[writer, key, vk]]
        args = [src, anchor, prev, live, [*hashes, pub], u]
        yield [244, args, True]
        header = w.canonical(frame[0])
        mine = rows[i][0]
        if i:
            prior = w.canonical(w.canonical(fixture.frames[i - 1])[0])
            cursor = [i, prior[3], prior[5], rows[i - 1][0]]
        else:
            cursor = [0, 0, 0, None]
        standby = frame[-1][0][1] == 1
        put = [*args, cursor, standby, mine]
        yield 301, put, [0, i + 1, header[3], header[5]]
        if controls and i in (0, 4, 15):
            for other in (None, rows[1][0]):
                yield 301, [*put[:-1], other], [1 if standby else 2, *cursor[:3]]
            yield 301, replace(put, 7, not standby), None
            yield 301, replace(put, 6, replace(cursor, 0, i + 1)), None
            yield 301, replace(put, 6, replace(cursor, 3, mine)), None
            yield 301, replace(put, 5, replace(u, 5, False)), None
        if controls:
            yield [244, replace(args, 5, replace(u, 5, False)), False]
            yield [
                244,
                replace(args, 3, []) if i else replace(args, 1, rows[1][0]),
                False,
            ]
            if i in (0, 1, 4, 13, 15):
                for at in (0, 1, 2, len(hashes) - 1, len(hashes)):
                    yield [
                        244,
                        replace(args, 4, args[4][:at] + args[4][at + 1 :]),
                        False,
                    ]
                if prev:
                    yield [244, replace(args, 3, [[b"other", key, vk]]), False]
                if prev and i != 15:
                    yield [244, replace(args, 2, b"old"), False]
                yield [244, replace(args, 5, replace(u, 3, u[3] + b"x")), False]
        prev = writer
    for meta in fixture.catalog:
        ep, n = physical(meta)
        value = meta[0].split("-")[-1].split(".")[0]
        yield [245, [ep, value.encode()], [True, ep, n]]


def scope_limits():
    # Reconstruct the oversized historical single-slice case. Replay
    # actual bytes through the revised greedy page builder below.
    names = [f"l{i:04d}" for i in range(8192)]
    link = [1, [b"a" * 4096]]
    rows = [[n, link] for n in names]
    tree = [1, False, False, rows]
    ordered = [[None, names]]
    single = [1, 0, dict(rows), ordered]
    too_big = encode(single)
    require(w.tree(tree) and not w.page(w.canonical(too_big)), "single page rejected")
    require(len(encode(tree)) == 33660935 < 50 << 20, "Tree cap witness")
    require(len(too_big) == 33701900, "single page size")
    cost = len(encode(names[0])) + len(encode(link))
    n = ((24 << 20) - 7) // cost
    require(
        len(encode([1, 0, dict(rows[: n + 1]), []])) > 24 << 20, "maximal first page"
    )
    pages = [[1, 0, dict(rows[:n]), []], [1, 1, dict(rows[n:]), ordered]]
    require(all(w.page(w.canonical(encode(p))) for p in pages), "two greedy pages")
    yield (
        282,
        [
            8192,
            1,
            [
                [[True, n, cost], []],
                [[True, 8192 - n, cost], [len(encode(ordered[0]))]],
            ],
        ],
        True,
    )
    yield 282, [8192, 1, [[[True, 8192, cost], [len(encode(ordered[0]))]]]], False
    yield [219, [8192, 1], [True, 1]]
    yield [219, [65537, 3], [True, 2]]
    yield [219, [16 * 8192, 17], [True, 2]]
    yield [219, [1048576, 1048576], [True, 16]]
    yield [219, [1048577, 1], [False, 17]]
    # A newly introduced file can change a sibling's selected set even
    # when the pre-image of that set did not intersect the update.
    for leaf, want in ((b"a.rs", True), (b"b.rs", True), (b"x.c", False)):
        yield [218, [False, [b"src/*.rs"], [b"src", leaf]], want]


def projections(fixture):
    slots = list(slots_for_history(fixture.frames))
    seeds = declared_seeds(slots, None)
    filtered = list(read_stream(fixture.streams[1], 16))
    check = {"global stub": 0, "local stub": 0, "outside filter": 0}
    for n, (*_, exposed) in enumerate(filtered):
        originals = slots[n][-1]
        pairs = components(seeds, n, [v for _, v in originals])
        expect = w.canonical(slots[n][0])[-1]

        def recompute(rows):
            return header_root(rows, {"acme": seeds["acme"]}, n, "acme")

        require(recompute(exposed) == expect, "filtered root")
        for i, ((tag, _), (_, entry)) in enumerate(
            zip(exposed, originals, strict=True)
        ):
            if tag:
                bad = originals[i]
                why = "outside filter"
            else:
                bad = [1, pairs[i]]
                why = "global stub" if entry[0] is None else "local stub"
            rejects(recompute, replace(exposed, i, bad), why)
            check[why] += 1
    require(all(check.values()), "all three scope label controls")
    for raw in fixture.streams:

        def drain(data):
            return list(read_stream(data, 16))

        rejects(drain, raw + b"X", "stream tail")
        rejects(drain, raw[:-1], "stream length")
        rejects(drain, b"\0" * 4 + raw[4:], "stream length")


def lease_cases(fixture):
    tree = named("tree", b"candidate")
    scope = named("scope", b"example")
    signer = named("pubkey", b"test")
    h = named("rev", b"revision")
    for kind, strict, effective, safe in product(
        range(4), (True, False), (True, False), (True, False)
    ):
        skip = kind == 0 and strict and safe and effective
        external = h if kind == 3 else None
        spec = w.canonical(fixture.check)
        spec[3], spec[6] = strict, safe
        spec_id = named("check-spec", encode(spec))
        spec_call = observation(1, b"wvn-check-spec-v1\0" + encode(spec))
        li = [tree, None, tree, scope, spec_id, effective, 2, None, external, None]
        req = [1, "acme", kind, spec[1], *li]
        request = named("job-req", encode(req))
        job_call = observation(1, b"wvn-job-req-v1\0" + encode(req))
        origin = ["acme", kind, spec[1], 1, "runner", signer, request, 1]
        offer = [1, origin, None if skip else 7, li, spec, 60000, None, None]
        prior = ["acme", 13, [origin, li]]
        history = [] if skip else [[7, encode(prior)]]
        known = [spec_call, job_call]
        inputs = [encode(offer), spec_id, 8, history, known]
        yield 248, inputs, True
        yield (
            248,
            replace(inputs, 0, encode(replace(offer, 2, 7 if skip else None))),
            False,
        )
        q = ["acme", "main", "c", 1, h, tree, spec[1], spec_id, scope, None, 1]
        different = [
            h,
            h,
            h,
            h,
            h,
            not effective,
            3,
            q,
            None if external else h,
            h,
        ]
        for j, value in enumerate(different):
            changed = replace(offer, 3, replace(li, j, value))
            yield 248, replace(inputs, 0, encode(changed)), False
        for obs in known:
            yield 248, replace(inputs, 4, [obs]), False
        if not skip:
            yield 248, replace(inputs, 2, 7), False
            yield 248, replace(inputs, 3, []), False
            other = replace(prior, 2, [replace(origin, 3, 2), li])
            yield 248, replace(inputs, 3, [[7, encode(other)]]), False
            yield 248, replace(inputs, 3, [[6, encode(prior)]]), False

        passed = encode(
            [
                1,
                "acme",
                signer,
                spec[1],
                spec_id,
                0,
                "linux",
                "x86",
                tree,
                scope,
                None,
                effective,
                2,
                h,
                0,
                True,
                True,
                4,
                {},
                None,
                51,
                60,
                None,
            ]
        )
        failure = [1, tree, None, spec_id, scope, None, 1, True, True, 0, None, None]
        for k, result in enumerate(
            ([passed, [1, bytes(4627)]], failure, [1, True, "cancelled"], [1, 60, True])
        ):
            settlement = [1, origin, li, [k, result]]
            entry = ["acme", 14, [h, origin, k, h if k == 0 else None, None, []]]
            row = encode(entry)
            msg = encode(settlement)
            evidence = [] if skip else [[7, 1, encode(prior)]]

            def trial(
                expect=False,
                slot=row,
                raw=msg,
                prior_rows=evidence,
                cut=8,
                epoch=1,
                hashes=known,
            ):
                return (
                    299,
                    [slot, raw, encode(spec), cut, epoch, prior_rows, hashes],
                    expect,
                )

            yield trial(True)
            yield trial(True, epoch=2)
            yield trial(epoch=0)
            yield trial(raw=encode([1, origin, [k, result]]))
            yield trial(slot=encode(replace(entry, 2, replace(entry[2], 4, q))))
            yield trial(raw=encode(replace(settlement, 1, replace(origin, 7, 2))))
            yield trial(prior_rows=[[7, 1, encode(prior)]] if skip else [])
            for j, value in enumerate(different):
                yield trial(raw=encode(replace(settlement, 2, replace(li, j, value))))
            for obs in known:
                yield trial(hashes=[obs])
            if not skip:
                yield trial(cut=7)
                yield trial(prior_rows=[[7, 2, encode(prior)]])
                yield trial(
                    prior_rows=[
                        [7, 1, encode(["acme", 13, [origin, replace(li, 0, h)]])]
                    ]
                )
            if k == 3:
                for bad in (
                    [1, 60, False],
                    [1, True, True],
                    [1, 60, 1],
                    [1, 2**63 - 1, True],
                    [1, 60],
                ):
                    yield trial(raw=encode(replace(settlement, 3, [3, bad])))
                yield trial(slot=encode(replace(entry, 2, replace(entry[2], 2, 2))))
            if k == 1:
                for pos, value in enumerate([2, h, h, h, h, q]):
                    yield trial(
                        raw=encode(
                            replace(settlement, 3, [1, replace(result, pos, value)])
                        )
                    )
            if k == 0:
                for pos, value in [(8, h), (9, h), (11, not effective), (12, 3)]:
                    payload = encode(replace(w.canonical(passed), pos, value))
                    yield trial(
                        raw=encode(replace(settlement, 3, [0, [payload, result[1]]]))
                    )

    # Fixed-arity request and response schemas are distinct from admission.
    settled = next(
        w.canonical(value)
        for raw in fixture.packs
        for (_, _, kind), value in index(raw)[1].items()
        if kind == 8
    )
    recover = [encode([1, origin, 22, [1, [True]]]), [1, bytes(4627)]]
    messages = [
        [1, "runner", signer, "linux", 1, ["debug"], 4000, 2048],
        offer,
        [1, "acme", 0, [tree]],
        [1, [[tree, 1, b"x"]]],
        [1, origin, 30],
        [1, False, 31],
        [1, origin],
        recover,
        [1, settled, None, []],
        [1, 15, h],
        [
            1,
            incarnation(1, 1),
            [1, "acme", "change", h, tree, h, [], [h], 1, "key"],
            [0, [signer, [1, bytes(4627)]]],
        ],
    ]
    tests = [x for pair in w.RPC for x in pair] + [w.submit]
    for i, (shape, v) in enumerate(zip(tests, messages, strict=True)):
        for message, ok in (
            (v, True),
            (v[:-1], False),
            ([*v, None], False),
            (None, i == 1),
        ):
            raw = encode(message)
            require(shape(w.canonical(raw)) == ok, f"RPC tuple {i}")
            yield [247, [i, raw], ok]
    yield [247, [10, encode(replace(messages[-1], 2, None))], False]
    yield [247, [7, encode([encode([1, origin, 22, [1, [False]]]), recover[1]])], False]


def effect_cases(fixture, tool, temp, *, probe=True):
    """Retry admission on authenticated job bodies, independently of RPC recovery."""
    from .consumer_vectors import pinned
    from .frame_access import Footprints, independent, reads
    from .log_fixtures import FixtureKey, signed_branch

    retry = fixture.extensions["retry"]
    first, settlement, second = [w.canonical(raw)[3][0] for raw in retry.frames[16:19]]
    origin, inputs = first[2]
    sid, _, tag, _, _, _ = settlement[2]
    raw, _ = w.canonical(index(retry.packs[-1])[1][(*sid, 8)])
    msg = w.canonical(raw)
    require(
        tag == 3 and msg == [1, origin, inputs, [3, [1, 12060, True]]],
        "signed NeverStarted",
    )
    require(named("settlement", raw) == sid, "settlement ID")

    def request(o, args):
        return observation(o[6][0], b"wvn-job-req-v1\0" + encode([1, *o[:3], *args]))

    facts = [request(origin, inputs)]

    def emit(rows, expect=False, hashes=facts):
        return 359, [rows, hashes], expect

    a = [16, encode(first), None]
    stop = [17, encode(settlement), raw]
    b = [18, encode(second), None]
    valid = [a, stop, b]
    for i in range(4):
        yield emit(valid[:i], True)
    yield emit(valid, hashes=[])
    for before in (
        [stop],
        [a, a],
        [a, b],
        [b, a],
        [a, stop, a],
        [a, stop, stop],
        [a, stop, b, b],
        [a, [16, *stop[1:]], b],
        [a, stop, [17, *b[1:]]],
        [[16, a[1], raw]],
        [a, [17, stop[1], None]],
        [a, [17, stop[1], encode([1, origin, 12060, [1, [True]]])], b],
    ):
        yield emit(before)
    for payload in (
        [1, 12060, False],
        [1, -1, True],
        [1, 2**63 - 1, True],
        [1, 12060, 1],
        [1, 12060, True, True],
    ):
        yield emit([a, [17, stop[1], encode([*msg[:3], [3, payload]])], b])
    cancelled = encode([*msg[:3], [2, [1, True, "cancelled"]]])
    closed = [17, encode([*settlement[:2], replace(settlement[2], 2, 2)]), cancelled]
    yield emit([a, closed], True)
    yield emit([a, closed, b])
    for place, value in (
        (2, "another"),
        (3, 92),
        (4, "elsewhere"),
        (5, named("pubkey", b"other")),
        (7, 3),
    ):
        other = replace(origin, place, value)
        other_row = replace(settlement[2], 1, other)
        yield emit(
            [
                a,
                [
                    17,
                    encode([*settlement[:2], other_row]),
                    encode(replace(msg, 1, other)),
                ],
                b,
            ]
        )
    for repo in ("acme", "payroll"):
        for job in ("deploy:prod", "deploy:blue"):
            for op in (inputs[8], named("rev", b"different")):
                new = replace(inputs, 8, op)
                o = [repo, 3, job, *second[2][0][3:]]
                o[6] = named("job-req", encode([1, *o[:3], *new]))
                item = encode([repo, 13, [o, new]])
                for n in (16, 18):
                    yield emit(
                        [a, [n, item, None]],
                        repo != origin[0] or op != inputs[8],
                        facts + [request(o, new)],
                    )
    if not probe:
        return
    require(pinned(temp, retry, 0) and pinned(temp, retry, 1), "retry fork")
    alice = FixtureKey(tool, temp, 2, "alice_root")
    node = FixtureKey(tool, temp, 1, "node_standby_mldsa")
    media = {m[0]: p for m, p in zip(fixture.catalog, fixture.packs, strict=True)}
    for siblings in ([first, second], [second, first]):
        require(
            not independent([reads(Footprints(), e) for e in siblings]),
            "missing RepoExternalOp reservation",
        )
        fork = signed_branch(
            fixture, 16, [(12050, siblings)], media, fixture.requests, alice, None, node
        )
        reason = "PS-MUT-00 intra-frame footprint conflict between entry 0 and 1"
        require(
            not pinned(temp, fork, 0, denial=reason), "same-operation dispatch fence"
        )


def boundaries(fixture):
    projections(fixture)
    yield from scope_limits()
    yield from lease_cases(fixture)
    for epoch, n in product((1, 2, w.M - 1), (1, 2, 1 << 63, (1 << 64) - 1)):
        value = incarnation(epoch, n).encode()
        yield [245, [epoch, value], [True, epoch, n]]
        yield [245, [epoch + 1, value], [False, epoch, n]]
    yield [245, [1, b"Z" * 26], None]
    yield [245, [1, b"0" * 26], [False, 0, 0]]
    yield [245, [1, b"not-a-fixed-id"], None]
    for seen, age, elapsed in product(
        (1, 2, 3), (9999, 10000, 10001), (10499, 10500, 10501)
    ):
        yield [
            246,
            [seen, 2, 4, age + 4, elapsed + 4, 500],
            [seen >= 2, seen >= 2, seen < 2 and age < 10000, elapsed > 10500],
        ]
    for writer, end, now, clock in product(
        (0, 1, 2),
        (1800010, 1800011),
        (9, 10, 1800009, 1800010),
        (9, 10, 1800009, 1800010),
    ):
        good = writer == 1 and end <= 1800010 and 10 <= now < end and 10 <= clock < end
        yield [249, [1, writer, 10, end, now, clock], good]


def frame_retries(fixture):
    """Check logical operation and attempt reservations on both job records.

    Use the retry stream's authenticated inputs. The modified rows probe the
    frame decision after authentication, independently of signing and grants.
    """
    from itertools import permutations

    retry = fixture.extensions["retry"]
    first, settlement, second = [w.canonical(raw)[3][0] for raw in retry.frames[16:19]]
    origin, args = first[2]
    sid = settlement[2][0]
    raw, _ = w.canonical(index(retry.packs[-1])[1][(*sid, 8)])
    require(
        named("settlement", raw) == sid and settlement[2][2] == 3, "retry frame source"
    )
    a, b, stop = (
        [encode(first), None],
        [encode(second), None],
        [encode(settlement), raw],
    )

    def sample(o, li):
        return observation(o[6][0], b"wvn-job-req-v1\0" + encode([1, *o[:3], *li]))

    facts = [sample(origin, args)]

    def peer(repo, name, attempt, op):
        fields = replace(args, 8, op)
        o = [repo, 3, name, attempt, *origin[4:]]
        o[6] = named("job-req", encode([1, *o[:3], *fields]))
        facts.append(sample(o, fields))
        return [encode([repo, 13, [o, fields]]), None]

    foreign = peer("payroll", origin[2], origin[3], args[8])
    other = peer(origin[0], "deploy:blue", origin[3], named("rev", b"blue"))
    same_effect = peer(origin[0], "deploy:blue", 99, args[8])
    same_attempt = peer(origin[0], origin[2], origin[3], named("rev", b"other"))

    def run(fs, ok, cp=0, *, usable=True, cached=None, intact=True):
        return (
            372,
            [fs, facts, [cp, intact, fs[:cp] if cached is None else cached]],
            [usable, ok],
        )

    valid = [[16, [a]], [17, [stop]], [18, [b]]]
    for cut in range(4):
        for end in range(cut, 4):
            yield run(valid[:end], True, cut)
        yield run(valid, True, cut, intact=False, usable=False)
    yield run(valid, True, 4, usable=False)
    yield run(valid, True, 2, cached=[[16, [a]]], usable=False)
    yield run(valid, True, 2, cached=[[16, [a, b]]], usable=False)
    yield run([valid[0], valid[2]], False, 2, cached=valid[:2], usable=False)
    yield run([valid[0], valid[2]], False, 1, cached=[[16, [foreign]]], usable=False)
    yield run([valid[0], valid[2]], False, 1)
    yield run([[16, [a]], [16, [stop]]], False, 1)
    yield run([[16, [a]], [18, [stop]], [17, [b]]], False, 2)
    for slots, ok in (
        ([a, other, foreign], True),
        ([a, same_attempt, foreign], False),
        ([a, other, b], False),
        ([a, foreign, same_effect], False),
    ):
        for ordered in permutations(slots):
            yield run([[16, list(ordered)]], ok)
            if ok:
                yield run([[16, list(ordered)], *valid[1:]], True, 1)
    for pair, ok in (
        ([stop, foreign], True),
        ([stop, b], False),
        ([stop, stop], False),
        ([stop, other], True),
        ([stop, same_effect], False),
    ):
        for ordered in (pair, pair[::-1]):
            yield run([valid[0], [17, ordered], valid[2]], ok, 1)
    # A signed settlement cannot be promoted across the frame boundary by
    # changing only the checkpoint. A separate job in the frame is fine.
    cancelled = encode([*w.canonical(raw)[:3], [2, [1, True, "cancelled"]]])
    closed = [encode([*settlement[:2], replace(settlement[2], 2, 2)]), cancelled]
    terminal = [valid[0], [17, [closed, other]]]
    yield run(terminal, True, 2)
    yield run([*terminal, valid[2]], False, 2)
    yield run([*terminal, valid[2]], False, 2, cached=valid[:2], usable=False)
