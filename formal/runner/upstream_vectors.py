"""Receipt binding across a downstream cut, including its filtered disclosure."""

from . import core_wire as w
from .consumer_vectors import pinned
from .content_fixtures import GEAR, observation
from .disclosure_vectors import bundle_parts, mats
from .log_bytes import Signatures, index
from .log_fixtures import (
    FixtureKey,
    digest,
    incarnation,
    named,
    pack,
    signed_branch,
    seed_map,
)
from .receipt_vectors import observations, swap, tree_nodes
from .wire import encode, require


def commitment(source, alg=1):
    # Synthetic public nonces for reproducible decisions. Only the first
    # four fields are CBOR encoded, following the 32-byte opening.
    require(len(source) == 5 and len(source[4]) == 32, "opening width")
    return named("upstream-bind", source[4] + encode(source[:4]), alg)


def history(f, owner, writer, signer):
    """Reuse the two landed branches and sign a fresh downstream Check."""
    catalog = {m[0]: p for m, p in zip(f.catalog, f.packs, strict=True)}
    source = w.canonical(f.frames[8])[3]
    local, remote = [e[2][1] for e in source]
    up = [*remote[:2], remote[5][-1][2], remote[5][-1][4], bytes(range(32))]
    require(up[:2] == ["payroll", "main"] and local[0] == "acme", "source and target")
    prior = w.canonical(f.frames[6])[3][0][2]
    items = index(catalog[prior[5][0][0]])[1]
    old = w.canonical(w.canonical(items[(*prior[0], 8)])[0])
    _, origin, lease, _ = old
    lease[-1] = commitment(up)
    origin[3] = 37
    origin[6] = named("job-req", encode([1, *origin[:3], *lease]))
    body = w.canonical(w.canonical(items[(*prior[3], 9)])[0])
    require(signer.kid == body[2] and local[5][-1][4] == body[8], "receipt identity")
    body[-3:] = [1295, 1306, lease[-1]]
    rec = encode(body)
    rid = named("receipt", rec)
    receipt = [rec, signer.sign("receipt", rec)]
    settlement = encode([1, origin, lease, [0, receipt]])
    sid = named("settlement", settlement)
    payload = encode([settlement, signer.sign("settlement", settlement)])
    raw, meta = pack(
        "acme",
        incarnation(1, 582),
        sorted([(rid, 9, encode(receipt)), (sid, 8, payload)], key=lambda x: x[0][1]),
    )
    event = ["acme", 14, [sid, origin, 0, rid, None, [meta]]]
    catalog[meta[0]] = raw
    branch = signed_branch(f, 9, [(1310, [event])], catalog, f.requests, owner, writer)
    return branch, event, body, local[4], up


def lease_openings(sample, origin, up, opened, members, sid):
    from .receipt_vectors import request_sample

    history = sample.frames[:9]
    _, saved, inputs, _ = w.canonical(w.canonical(members[(*sid, 8)])[0])
    require(
        saved == origin and inputs[9] == commitment(up), "signed upstream commitment"
    )
    key = inputs[4]
    spec = members[(*key, 11)]
    fingerprint = observation(key[0], b"wvn-check-spec-v1\0" + spec)

    def offer(value, ok, *, cut=history, request=inputs, observations=()):
        observed = request_sample(origin, request)
        job = swap(origin, 6, [observed[0], observed[2]])
        raw = [1, job, None, request, w.canonical(spec), 5000, value, None]
        return 381, [cut, encode(raw), key, [observed, fingerprint, *observations]], ok

    yield offer(up, True, observations=[opened])
    yield offer(None, False, observations=[opened])
    yield offer(up, False)
    yield offer(up, False, cut=history[:2], observations=[opened])
    for i, other in enumerate(["web", "stable", up[3], up[2], b"x" * 32]):
        changed = swap(up, i, other)
        sample = observation(
            1, b"wvn-upstream-bind-v1\0" + changed[4] + encode(changed[:4])
        )
        yield offer(changed, False, observations=[sample, opened])
    for bad in (up[:4], [*up, None], [*up[:4], b"x" * 31], [*up[:4], b"x" * 33]):
        yield offer(bad, False, observations=[opened])
    local = swap(inputs, 9, None)
    yield offer(None, True, request=local)
    yield offer(up, False, request=local, observations=[opened])


def cases(tool, temp, f, probe=True):
    principal = FixtureKey(tool, temp, 2, "alice_root")
    writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
    runner = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
    sample, event, claim, policy, up = history(f, principal, writer, runner)
    if probe:
        for i in range(3):
            require(pinned(temp, sample, i), "upstream proof view")
    packs, members, obs, calls = observations(sample)
    sid, origin, _, rid, _, added = event[2]
    verify = Signatures(tool, temp)
    verify.enroll(runner.kid, runner.vk)
    for k, key, name in ((8, sid, "settlement"), (9, rid, "receipt")):
        body, sig = w.canonical(members[(*key, k)])
        verify.verify(name, body, runner.kid, sig)
    (_, signed), (_, rec) = verify.observed
    live = [[m, p] for m, p in packs.items()]
    at_record = [a for a in live if a[0] != encode(added[0])]
    point = [encode(event), signed[1], at_record, [packs[encode(added[0])]], 1, 1310]
    opened = observation(
        1, b"wvn-upstream-bind-v1\x00" + up[4] + encode(up[:4])
    )
    reader = [
        live,
        [],
        [*obs.values(), signed[4], opened],
        calls,
        GEAR,
        [signed[5], rec[5]],
    ]
    root, scope = claim[8:10]
    cfg = [
        b"acme",
        claim[3].encode(),
        policy,
        1311,
        root,
        scope,
        root,
        scope,
        tree_nodes(members, root),
    ]
    public = commitment(up)
    require(claim[22] == public, "downstream opening")
    yield from lease_openings(sample, origin, up, opened, members, sid)
    row = [9, 0, point]
    target = [b"acme", b"main"]

    def trial(
        accept=False,
        *,
        history=sample.frames,
        entry=row,
        ctx=cfg,
        dst=target,
        key=rid,
        src=up,
        store=reader,
    ):
        args = [history, ctx, entry, dst, key, encode(src), store]
        require(len(encode([1, 344, *args])) < (4 << 20), "upstream probe width")
        return 344, args, [accept, False] if store[2] else None

    yield trial(True)
    yield trial(store=swap(reader, 2, reader[2][:-1]))
    yield trial(
        store=swap(
            reader,
            2,
            reader[2][:-1]
            + [
                observation(
                    1, b"wvn-upstream-bind-v1\x00" + seed_map()[up[0]] + encode(up[:4])
                )
            ],
        )
    )
    for i, x in enumerate(["other", "topic", digest(b"rev"), digest(b"tree"), bytes(32)]):
        yield trial(src=swap(up, i, x))
    yield trial(history=sample.frames[:-1])
    yield trial(entry=swap(row, 0, 8))
    yield trial(key=sid)
    yield trial(dst=[b"acme", b"topic"])
    yield trial(dst=[b"payroll", b"main"])
    for i, x in [
        (1, b"unrelated:check"),
        (2, digest(b"policy")),
        (3, 1299),
        (4, digest(b"tip")),
        (5, digest(b"scope")),
        (8, []),
    ]:
        yield trial(ctx=swap(cfg, i, x))
    for i, x in [(0, at_record), (2, []), (5, [rec[5]]), (5, [signed[5]])]:
        yield trial(store=swap(reader, i, x))

    # Parse the exact bytes available to a downstream recipient. Signatures
    # are opaque. The old opening, all four individual fields and the
    # upstream seed are absent from this filtered fixture.
    for secret in (encode(up[0]), up[2][1], up[3][1], seed_map()[up[0]], up[4]):
        require(secret not in sample.bundle(1), "literal source in downstream bundle")
    _, media = bundle_parts(sample, 1, "acme")
    _, policies, _ = mats("acme", media)
    require(not any(policies.values()), "no downstream opt-in")
    projected = {key: raw for p, _ in media for key, raw in index(p)[1].items()}
    for key, k, j in [(sid, 8, 2), (rid, 9, 22)]:
        rec = w.canonical(w.canonical(projected[(*key, k)])[0])
        value = rec[j][-1] if k == 8 else rec[j]
        require(value == public and w.digest(value), "downstream commitment")

        raw = projected[(*key, k)]
        yield from audit(k, raw, public, up)
        if k == 8:
            dispatch = ["acme", 13, [rec[1], rec[2]]]
            yield from audit(13, encode(dispatch), public, up)
        yield 345, [k, raw[:-1]], None
    # Compare against an ordinary Check with no upstream binding.
    original = w.canonical(f.frames[6])[3][0][2]
    for key, k in [(original[0], 8), (original[3], 9)]:
        yield 345, [k, members[(*key, k)]], [None]
    yield 345, [13, encode(w.canonical(f.frames[5])[3][-1])], [None]


def audit(k, raw, expected, opening):
    yield 345, [k, raw], [expected]
    for malformed in (opening, opening[:4], [1, b"x" * 48], [4, b"x" * 32]):
        obj = w.canonical(raw)
        if k == 13:
            obj[2][1][-1] = malformed
        else:
            fields = w.canonical(obj[0])
            if k == 8:
                fields[2][-1] = malformed
            else:
                fields[-1] = malformed
            obj[0] = encode(fields)
        yield 345, [k, encode(obj)], None
