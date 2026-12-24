"""PS-MUT-REL-01. Exercise both explicit Release outcomes at real cuts.

The published chain is immutable. Alternatives repeat its prefix through
publication, issue an actual test settlement, and replace only ordinals
12 and 13. The check name is unchanged between candidate Trees.
"""

from .protocol_vectors import DOMAINS
from . import core_wire as w
from .log_fixtures import FixtureKey, incarnation, named, pack, signed_branch
from .log_bytes import index
from .wire import encode, require


def alternate(base, media, keys, same_tree):
    alice, writer, runner = keys
    slots = [w.canonical(raw)[3] for raw in base.frames]
    smoke = slots[12][0][2]
    sid, origin, _, _, _, (meta,) = smoke
    old = index(media[meta[0]])[1]
    lease = w.canonical(w.canonical(old[(*sid, 8)])[0])[2]
    requested = slots[11][0][2][1][0]
    require(
        requested[12] == [origin[2]]
        and requested[5] == lease[0]
        and origin[5] == runner.kid,
        "Release Check and Runner",
    )
    spec = lease[4]
    if same_tree:
        scope_members = old
    else:
        negative = slots[6][2][2]
        source = index(media[negative[5][0][0]])[1]
        earlier = w.canonical(w.canonical(source[(*negative[0], 8)])[0])[2]
        lease[0], lease[3] = earlier[0], earlier[3]
        require(lease[0] != requested[5], "distinct candidate")
        scope_members = source
    origin[6] = named("job-req", encode([1, *origin[:3], *lease]))
    failure = [
        1,
        lease[0],
        lease[1],
        spec,
        lease[3],
        None,
        3,
        True,
        True,
        0,
        None,
        None,
    ]
    body = encode([1, origin, lease, [1, failure]])
    settlement = named("settlement", body)
    evidence = [
        (settlement, 8, encode([body, runner.sign("settlement", body)])),
        (spec, 11, old[(*spec, 11)]),
        *(
            ([a, d], k, raw)
            for (a, d, k), raw in scope_members.items()
            if k in {10, 14}
        ),
    ]
    payload, add = pack(
        "acme", incarnation(1, 99), sorted(evidence, key=lambda x: x[0][1])
    )
    record = ["acme", 14, [settlement, origin, 1, None, None, [add]]]
    verdict = ["acme", 18, [1, [requested[2], 2, [settlement]]]]
    return signed_branch(
        base,
        12,
        [(1355, [record]), (1365, [verdict])],
        {**media, add[0]: payload},
        base.requests,
        alice,
        writer,
    )


def histories(tool, temp, base):
    from .consumer_vectors import pinned

    keys = [
        FixtureKey(tool, temp, alg, key)
        for alg, key in (
            (2, "alice_root"),
            (1, "node_primary_mldsa"),
            (1, "runner_1_rot_mldsa"),
        )
    ]
    media = {m[0]: p for m, p in zip(base.catalog, base.packs, strict=True)}
    for use_candidate in (True, False):
        branch = alternate(base, media, keys, use_candidate)
        reason = (
            None
            if use_candidate
            else "PromoteOrFailRelease(FailedChecks) settlement tree/spec/scope/runner mismatch"
        )
        for i in [0, 1]:
            require(
                pinned(temp, branch, i, denial=reason) == use_candidate,
                "release failure must match the candidate Tree",
            )
        yield use_candidate, branch


def sequence(fixture, observed):
    from .receipt_vectors import tree_nodes, observations, GEAR
    from .caller_vectors import snapshot, cut

    from .history_fold import logged_preimage
    from .content_fixtures import observation

    packs, members, samples, codec = observations(fixture)
    frames = [w.canonical(raw) for raw in fixture.frames]
    headers = [w.canonical(f[0]) for f in frames]
    rows = [f[3] for f in frames]
    pub, verdict = rows[11][0], rows[13][0]
    bundle, _, actor, sponsor, idem, req, _ = pub[2][1]
    require(actor == sponsor == "usr_alice", "publication principal")
    repo, tip, tree, policy = b"acme", *bundle[4:7]
    observed = {(t, c[3]): c for t, c in observed}
    item = observation(tip[0], b"wvn-req-v1\0" + encode(logged_preimage(pub)))
    require(item[2] == req[1], "release request preimage")
    samples[tuple(item[:2])] = item
    command = observed[5, encode([1, "acme", 18, actor, sponsor, idem, req])]
    key = [command[0], w.canonical(command[1])]
    live = snapshot([headers[11][5], [], [[actor.encode(), 0]], [], []], {}, [], [key])
    caller = cut(live, [[actor.encode(), key[0]]], [key], [])
    history = []
    operations = [command[5]]
    jobs = []
    for n, es in enumerate(rows[:13]):
        prior = list(history)
        for r, t, b in es:
            if r == "acme" and t in (10, 14):
                history.extend(
                    [encode(m), packs[encode(m)]] for m in b[7 if t == 10 else 5]
                )
        if n not in (10, 12):
            continue
        (slot,) = es
        sid, job, result, rid, _, added = slot[2]
        msg, _ = w.canonical(members[(*sid, 8)])
        request = observed[DOMAINS.index("settlement"), msg]
        operations.append(request[5])
        samples[tuple(request[4][:2])] = request[4]
        if result == 0:
            claim, _ = w.canonical(members[(*rid, 9)])
            operations.append(observed[DOMAINS.index("receipt"), claim][5])
        lease = w.canonical(msg)[2]
        i = n + 1
        clock = headers[i][5]
        runner = [repo, b"run_1", job[5], b"linux", 1]
        decision = [
            repo,
            job[2].encode(),
            policy,
            [clock, tree, lease[3], tree, lease[3], 0, 0, [runner], []],
            tree_nodes(members, tree),
            None,
        ]
        action = [
            encode(slot),
            request[1],
            prior,
            [packs[encode(m)] for m in added],
            headers[n][3],
            headers[n][5],
        ]
        if n == 10:
            start = [
                i,
                encode(pub),
                caller,
                b"main",
                list(fixture.frames[:i]),
                encode(rows[8][0]),
                decision,
                [n, 0, action],
                tree_nodes(members, tree),
                len(history),
            ]
        else:
            jobs.append([decision, action])
            end = [
                i,
                encode(verdict),
                [clock, 0, [runner], policy],
                jobs,
                [0, list(fixture.frames[start[0] : i]), [[n, 0, None]]],
            ]
    return [start, end, [history, [], list(samples.values()), codec, GEAR, operations]]


def alternatives(tool, temp, fixture, authority):
    from .log_bytes import Signatures

    verified = authority.crypto.observed
    yield 1, sequence(fixture, verified)
    for same_tree, branch in histories(tool, temp, fixture):
        crypto = Signatures(tool, temp)
        signer = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
        crypto.enroll(signer.kid, signer.vk)
        sid, origin, _, _, _, (pack_meta,) = w.canonical(branch.frames[12])[3][0][2]
        raw = branch.packs[branch.catalog.index(pack_meta)]
        msg, sig = w.canonical(index(raw)[1][(*sid, 8)])
        crypto.verify("settlement", msg, origin[5], sig)
        yield 2 if same_tree else 0, sequence(branch, [*verified, *crypto.observed])


def selected_artifacts(tool, temp, fixture, authority):
    """Authenticate each selection all the way through publication and verdict."""
    from .history_fold import logged_preimage
    from .log_bytes import Signatures
    from .receipt_vectors import selections
    from .consumer_vectors import pinned

    alice = FixtureKey(tool, temp, 2, "alice_root")
    writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
    crypto = Signatures(tool, temp)
    crypto.enroll(alice.kid, alice.vk)
    media = {m[0]: p for m, p in zip(fixture.catalog, fixture.packs, strict=True)}

    def tail():
        batch = []
        for raw in fixture.frames[11:14]:
            h, _, _, entries = w.canonical(raw)
            batch.append((w.canonical(h)[5], entries))
        return batch

    original = tail()[0][1][0][2][1][0]
    for artifacts, allowed in selections(original):
        batch = tail()
        event = batch[0][1][0]
        row = event[2][1]
        row[0][11] = artifacts
        actor, sponsor, idem = row[2:5]
        request = encode(logged_preimage(event))
        row[5] = named("req", request)
        data = encode([1, "acme", 18, actor, sponsor, idem, row[5]])
        sig = alice.sign("caller-auth", data)
        row[6] = [0, [alice.kid, sig]]
        crypto.verify("caller-auth", data, alice.kid, sig)
        branch = signed_branch(
            fixture,
            11,
            batch,
            media,
            {**fixture.requests, idem: request},
            alice,
            writer,
        )
        reason = (
            None
            if allowed
            else f"PublishRelease artifact {next(iter(artifacts))!r} was NOT produced by build_receipt_id"
        )
        for ix in (0, 1):
            require(
                pinned(temp, branch, ix, denial=reason) == allowed,
                "declared Release artifacts",
            )
        start, end, sources = sequence(
            branch, [*authority.crypto.observed, crypto.observed[-1]]
        )
        yield 324, [start, end, sources], 1 if allowed else None


def cases(tool, temp, fixture, authority):
    from .receipt_vectors import swap

    yield from selected_artifacts(tool, temp, fixture, authority)
    for result, args in alternatives(tool, temp, fixture, authority):
        start, end, sources = args
        # A null result is no publication. Zero is published but this
        # verdict fails. One and two are the two terminal outcomes.
        yield 324, args, result
        if result == 0:
            continue
        yield 324, [start, swap(end, 0, start[0]), sources], 0
        yield 324, [start, swap(end, 2, swap(end[2], 3, [1, bytes(32)])), sources], 0
        yield 324, [start, end, swap(sources, 5, sources[5][:-1])], 0
        if result == 2:
            continue
        mutated = w.canonical(start[1])
        mutated[2][1][0][11] = {}
        # The old request signature cannot be retained when taking a subset.
        yield 324, [swap(start, 1, encode(mutated)), end, sources], None
        extra = end[4]
        # An alternative index cannot legitimate a genuine byte string.
        for ix, val in (
            (0, 1),
            (1, extra[1][1:]),
            (2, []),
            (2, [[10, 0, None]]),
            (2, [[12, 1, None]]),
        ):
            yield 324, [start, swap(end, 4, swap(extra, ix, val)), sources], 0
        # The closed Release appears in the same authenticated log. A second
        # decision must not turn a terminal state back into PendingChecks.
        yield (
            324,
            [
                start,
                swap(
                    swap(end, 0, end[0] + 1),
                    4,
                    swap(extra, 1, [*extra[1], fixture.frames[end[0]]]),
                ),
                sources,
            ],
            0,
        )
        for wrong in ((10, 1), (9, 0)):
            yield 324, [swap(start, 7, [*wrong, start[7][2]]), end, sources], None
        source = b"wvn-req-v1\0"
        no_req = [a for a in sources[2] if not a[1].startswith(source)]
        require(len(no_req) < len(sources[2]), "missing hash control")
        yield 324, [start, end, swap(sources, 2, no_req)], None
        for k, bad in ((3, b"other"), (4, start[4][1:]), (8, []), (9, start[-1] - 1)):
            yield 324, [swap(start, k, bad), end, sources], None
        yield 324, [start, end, swap(sources, 5, sources[5][1:])], None
        for erased in (w.canonical(start[1])[2][1][0][4], start[8][0]):
            yield 324, [start, end, swap(sources, 1, [erased])], None


def lineage_cases(fixture):
    """Project post-admission windows. The added records vary only structural
    data for the lineage fold. Signature and policy admission have separate tests.
    """
    from copy import deepcopy

    original = w.canonical(fixture.frames[8])[3][0]
    target = [original[0].encode(), b"main"]
    original_window = original[2][1]
    require(original_window[1] == "main" and original_window[2] is None, "new branch")
    data = original_window[5][0]
    first = data[2]
    base = [original]
    keys = [first]

    def make(prior, revisions, ret=None):
        e = deepcopy(original)
        window = e[2][1]
        window[2] = prior
        window[3] = window[4] if prior is not None else None
        window[5] = []
        window[-1] = ret
        for i, k in enumerate(revisions):
            x = deepcopy(data)
            x[2:4] = [k, prior]
            x[5] = x[4]
            x[-1] = i == len(revisions) - 1
            window[5].append(x)
            prior = k
        require(w.entry(e), "tag 17 structure")
        return e

    def case(es, out, t=target):
        return 357, [t, [encode(e) for e in es]], out

    yield case([], [[], []])
    yield case(base, [keys, keys])
    yield case(base, [[], []], [b"payroll", b"main"])
    yield case(base, [[], []], [target[0], b"fork"])
    yield case([*base, original], None)
    ds = [named("req", bytes([i])) for i in range(18)]
    # A fork inherits its actual first-parent path, including a base
    # inside a multi-item window. Only local landings become releasable.
    def fork(prior, target, *, initial=False, ret=None):
        e = make(prior, [target], ret)
        win = e[2][1]
        win[1] = "fork"
        if initial:
            win[2] = win[3] = None
        vote = w.canonical(win[5][0][1][0])
        vote[3] = "fork"
        win[5][0][1][0] = encode(vote)
        require(w.entry(e), "fork records")
        return e

    side = [target[0], b"fork"]
    trunk = [*base, make(first, ds[:2])]
    cut = fork(ds[0], ds[3], initial=True)
    visible = [first, ds[0], ds[3]]
    yield case([cut], None, side)
    yield case([*trunk, cut], [visible, [ds[3]]], side)
    yield case([*trunk, cut], [[first, *ds[:2]], [first, *ds[:2]]])
    for span in (visible, [first], [first, ds[3]], [first, *ds[:2], ds[3]]):
        ret = [first, span, [], True]
        undo = fork(ds[3], ds[4], ret=ret)
        yield case([*trunk, cut, undo], [[*visible, ds[4]], [ds[4]]] if span == visible else None, side)
    yield case([*trunk, make(ds[1], ds[3:5], [first, [first, *ds[:2]], [], True])], None)

    for size in (1, 2, 4):
        seq = keys + ds[:size]
        done = [*base, make(first, ds[:size])]
        yield case(done, [seq, seq])
        yield case(done[1:], None)
        yield case([*done, make(first, [ds[-1]])], None)
        later = ds[size : size + 1]
        yield case([*done, make(seq[-1], later)], [seq + later, seq + later])
        for i, d in enumerate(seq):
            span = seq[i:]
            after = seq + later
            kept = seq[:i] + later
            one = [d, [d], [], True]
            yield case(
                [*done, make(seq[-1], later, one)],
                [after, kept] if len(span) == 1 and len(later) == 1 else None,
            )
            full = [d, span, [], True]
            added = make(seq[-1], later, full)
            yield case([*done, added], [after, kept])
            yield case(
                [*done, added, make(later[-1], [ds[-1]])],
                [after + [ds[-1]], kept + [ds[-1]]],
            )
            yield case(
                [*done, make(seq[-1], later, [d, span, [ds[-1]], False])], [after, kept]
            )
            for bad in (
                [ds[-1], span, [], True],
                [d, span, [ds[-1]], True],
                [d, span + [ds[-1]], [], True],
            ):
                yield case([*done, make(seq[-1], later, bad)], None)
            if len(span) > 2:
                yield case(
                    [*done, make(seq[-1], later, [d, [d, seq[-1]], [], True])], None
                )
