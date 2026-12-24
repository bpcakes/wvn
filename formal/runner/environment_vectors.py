"""PS-MUT-CHK-01, condition 3. Exercise real packs and a signed Receipt."""

from . import core_wire as w
from .content_fixtures import GEAR, observation, witnesses
from .wire import encode, require
from .receipt_vectors import augmented, swap


def inputs():
    reader = [[], [], [], [], GEAR, []]
    refs = []
    for i, values in enumerate(
        (
            {"PROFILE": "sample", "TMPDIR": "$WVN_RUN_DIR/temp"},
            {"PROFILE": "sample", "TMPDIR": "$WVN_RUN_DIR/temp"},
            {"PROFILE": "other", "TMPDIR": "$WVN_RUN_DIR/temp"},
            {"PROFILE": "sample", "TMPDIR": "unmapped"},
            {},
        )
    ):
        d, reader = augmented(reader, 3, [1, bytes([i]) * 32, values], 410 + i)
        refs.append(d)
    tool, sandbox, fixture = ([1, bytes([n]) * 32] for n in (33, 34, 35))
    obj = [1, ["tool", "--build"], refs[0], tool, sandbox, [["base", fixture]]]
    fingerprints = [swap(obj, 2, ref) for ref in (*refs, None)]
    for i, value in (
        (1, ["tool"]),
        (3, sandbox),
        (4, tool),
        (5, []),
        (5, [["base", sandbox]]),
    ):
        fingerprints.append(swap(fingerprints[1], i, value))
    keys = []
    for i, row in enumerate(fingerprints):
        key, reader = augmented(reader, 12, row, 420 + i)
        keys.append(key)
    require(len(set(map(encode, keys))) == len(keys), "distinct environment records")
    return reader, refs, keys, fingerprints


def cases():
    reader, refs, ids, rows = inputs()
    invalid = {3, 4, 5}
    for i, x in enumerate(ids):
        for j, y in enumerate(ids):
            good = i == j or {i, j} == {0, 1}
            yield 380, [b"acme", x, [y], reader], [good, i not in invalid]
    for removed in ([], [refs[0]], [refs[1]], refs[:2], [refs[2]]):
        cut = swap(reader, 1, removed)
        for allowed in ([], [0], [1], [2, 1], [2, 0], [6, 7, 8, 9]):
            ok = 0 in allowed or (
                1 in allowed and not any(k in removed for k in refs[:2])
            )
            yield (
                380,
                [b"acme", ids[0], [ids[i] for i in allowed], cut],
                [ok, refs[0] not in removed],
            )
    for index in (0, 1, 5, 6):
        cut = swap(reader, 0, reader[0][:index] + reader[0][index + 1 :])
        yield 380, [b"acme", ids[0], [ids[1]], cut], [False, index in (1, 6)]


    yield from historical(reader, refs, ids)


def historical(reader, refs, ids):
    """Keep the original slot directory, repack survivors at new keys and
    withhold all erased payloads. An exact approval, checked equality and
    reliance on later erasure are deliberately different results.
    """
    from .archive_vectors import describe
    from .log_bytes import index
    from .log_fixtures import pack, incarnation

    old = [(raw, w.canonical(meta)) for meta, raw in reader[0]]
    listings = describe(old)[0]
    eligible = [row[0] for row in listings]
    leaves = [
        ([alg, digest], kind, body)
        for raw, _ in old
        for (alg, digest, kind), body in index(raw)[1].items()
    ]

    def trial(want, *, marks=(), missing=(), excluded=(), allowed=(1,), decision=8):
        current = []
        for number, role in enumerate((3, 12)):
            items = [
                x for i, x in enumerate(leaves)
                if i not in missing and x[1] == role
            ]
            current.append(pack("acme", incarnation(2, 77 + number), items))
        _, live, observations = describe(current)
        erased = [[refs[i], n] for i, n in marks]
        sources = [live, [v for v, _ in erased], observations, [], GEAR, []]
        slot = [address for i, address in enumerate(eligible) if i not in excluded]
        return 396, [
            b"acme", decision, ids[0], [ids[i] for i in allowed],
            slot, listings, erased, sources,
        ], want

    yield trial(2)
    yield trial(0, allowed=(2,))
    yield trial(1, allowed=(1, 0))
    yield trial(0, allowed=())
    for i in (0, 1, 5, 6):
        yield trial(0, missing=(i,))
        yield trial(0, excluded=(i,))
    for i in (0, 1):
        for stamp in (7, 8, 9, 2**63 - 4, 2**63 - 3):
            yield trial(3 if 8 < stamp < 2**63 - 3 else 0,
                        marks=[(i, stamp)], missing=(i,))
        yield trial(0, marks=[(i, 9)])
        yield trial(0, marks=[(i, 9), (i, 10)], missing=(i,))
        yield trial(0, marks=[(i, 9)], missing=(i,), excluded=(i,))
        yield trial(0, marks=[(i, 9)], missing=(0, 1))
        yield trial(1, marks=[(i, 9)], missing=(i,), allowed=(0,))
    for first in (7, 8, 9):
        for second in (7, 8, 9):
            yield trial(
                3 if min(first, second) > 8 else 0, missing=(0, 1),
                marks=[(0, first), (1, second)],
            )
    # A missing map cannot compensate for a null pointer or a mismatch
    # in the argv, toolchain, sandbox or fixtures.
    for i in (5, 6, 7, 8, 9, 10):
        yield trial(0, marks=[(0, 9)], missing=(0,), allowed=(i,))
    yield trial(2, marks=[(2, 9)], missing=(2,), allowed=(2, 1))
    yield trial(3, marks=[(2, 9)], missing=(2,), allowed=(2,))


def signed(base, runner, verifier):
    """Use one new settlement and identical inputs across all policy choices."""
    from .log_fixtures import named, pack, incarnation
    from .log_bytes import index

    cfg, snap, _, action, _, _, observe, codec, gear, _ = base[1]
    wire, vk, prior, [old], epoch, now = action
    repo, tag, body = w.canonical(wire)
    _, origin, status, rid, target, _ = body
    _, entries = index(old)
    s = w.canonical(entries[(*body[0], 8)])[0]
    _, _, lease, _ = w.canonical(s)
    payload = w.canonical(w.canonical(entries[(*rid, 9)])[0])
    reader, refs, ids, rows = inputs()
    receipt = encode(swap(payload, 13, ids[0]))
    vote = [receipt, runner.sign("receipt", receipt)]
    settlement = encode([1, origin, lease, [0, vote]])
    result = [settlement, runner.sign("settlement", settlement)]
    verifier.verify("settlement", settlement, runner.kid, result[1])
    verifier.verify("receipt", receipt, runner.kid, vote[1])
    uses = [r[1][5] for r in verifier.observed[-2:]]
    receipt_id = named("receipt", receipt)
    settlement_id = named("settlement", settlement)
    extra = [(receipt_id, 9, encode(vote)), (settlement_id, 8, encode(result))]
    extra += [
        ([a, d], k, bs) for (a, d, k), bs in entries.items() if k not in (8, 9, 12)
    ]
    raw, meta = pack(repo, incarnation(1, 431), extra)
    entry = encode(
        [repo, tag, [settlement_id, origin, status, receipt_id, target, [meta]]]
    )
    at = [*prior, *reader[0]]
    active = [*at, [encode(meta), raw]]
    samples = [*observe, *reader[2], *witnesses(raw)]
    for domain, bs in (("receipt", receipt), ("settlement", settlement)):
        samples.append(observation(1, f"wvn-{domain}-v1\0".encode() + bs))
    for pick, removed, answer in (
        ([0], [], [True, True]),
        ([1], [], [True, True]),
        ([2], [], [True, False]),
        ([2, 1], [], [True, True]),
        ([1], refs[1:2], [True, False]),
        ([1], refs[:1], [False, False]),
        ([6, 7, 8, 9], [], [True, False]),
    ):
        policy = swap(cfg, 3, [ids[k] for k in pick])
        proof = [entry, vk, at, [raw], epoch, now]
        yield (
            242,
            [
                policy,
                snap,
                encode(rows[0]),
                proof,
                active,
                removed,
                samples,
                codec,
                gear,
                uses,
            ],
            answer,
        )
