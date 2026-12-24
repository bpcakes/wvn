"""Replay permanent PS-CORE-04 allocations and presented token identities.

Only canonical claims are immutable. Repeated presentation need not use the
same signature. This selector reads full journal slots after authentication.
Scope-filtered stubs and undisclosed token issuance cannot prove uniqueness.
"""

from copy import deepcopy

from . import core_vectors as v, core_wire as w
from .history_fold import pools
from .log_bytes import physical
from .wire import encode, require


def grants(rows):
    for claims, _ in rows:
        yield [2, w.canonical(claims)[1], claims]


def births(n, entry):
    _, tag, b = entry
    if tag == 0:
        for i, j in [(0, 2), (4, 5), (7, 8)]:
            yield [0, b[i].encode()]
            yield [1, b[j]]
    if 2 <= tag <= 6:
        payload = w.canonical(b[0][0])[-1][1]
        if tag == 5:
            payload = payload[1]
        if tag != 4:
            yield [0, payload[0].encode()]
        if tag in (5, 6):
            yield [1, payload[1]]
        if tag in (3, 4):
            pair = payload[3 if tag == 3 else 1]
            if pair is not None:
                yield [1, pair[0]]
    for m in pools(entry):
        physical(m)
        yield [5, m[0][-33:-7].encode()]
    if tag == 17:
        yield [4, b[0].encode(), n]
    if tag in (12, 17):
        for _, (how, proof), _ in [b[0]] if tag == 12 else [a[1] for a in b[1][5]]:
            if how == 1:
                yield from grants(proof[0])
    if tag == 18 and b[0] == 0:
        yield [3, b[1][0][2].encode()]
    if tag == 21 and b[7] is not None:
        yield from grants(b[7][0])
    if tag in (10, 11, 15, 16, 17, 19) or (tag == 18 and b[0] == 0):
        how, proof = (b[1] if tag in (18, 19) else b)[-1]
        if how == 1:
            yield from grants(proof[0])


def project(frames):
    """Return all identity occurrences in journal order, or reject."""
    by_label = {}
    rows = []
    for n, slots in enumerate(frames):
        for e in slots:
            for row in births(n, e):
                k = encode(row[:2])
                if k in by_label and (len(row) == 2 or by_label[k] != row[2]):
                    return None
                by_label[k] = row[-1]
                rows.append(row)
    return rows


def sample(frames, valid):
    expect = project(frames)
    require((expect is not None) == valid, "identity history verdict")
    return 318, [[[encode(e) for e in group] for group in frames]], expect


def signed(fixture, name):
    frames = [w.canonical(raw)[3] for raw in fixture.frames]
    for cut in range(1, len(frames) + 1):
        yield sample(frames[:cut], True)
    all_rows = project(frames)
    if name == "published":
        require(
            {a[0] for a in all_rows} == {0, 1, 3, 4, 5}, "entity/key/release/group/pack"
        )
        for group in frames:
            for e in group:
                if any(True for _ in births(0, e)):
                    yield sample([*frames, [e]], False)
    if name == "delegated":
        grants = [a for a in all_rows if a[0] == 2]
        require(
            len(grants) == 6 and grants[:2] * 3 == grants,
            "repeated approvals and grant",
        )
        # Downstream structural probes leave the signature domain. Each
        # changes only one claims field, preserving the visible token ID.
        for depth in (0, 1):
            for i, func in [
                (5, lambda x: x + "2"),
                (9, lambda x: x + "2"),
                (11, lambda x: x + 1),
                (13, lambda x: x - 1),
            ]:
                edited = deepcopy(frames)
                grant = edited[8][0][2][-1][1][0][depth]
                body = w.canonical(grant[0])
                body[i] = func(body[i])
                grant[0] = encode(body)
                yield sample(edited, False)


def synthetic():
    # Opaque signatures. These only test identity extraction and conflicts.
    yield sample([], True)
    base = list(v.entries())
    require({e[1] for e in base} == set(range(22)), "identity selector coverage")
    by_tag = {}
    for source in base:
        e = deepcopy(source)
        t, b = e[1:]
        if t == 0:
            for i in [2, 5, 8]:
                b[i] = [1, bytes([i]) * 32]
        for m in pools(e):
            m[0] = f"packs/r/trees/{m[2][1].hex()}-{v.UID}.wtpack"
        if t == 20:
            b[-1] = [v.command(t, ["r", *b[:-1]])]
        by_tag.setdefault(t, e)
        yield sample([[e]], True)
        claims = list(births(0, e))
        duplicate_ok = all(row[0] == 2 for row in claims)
        yield sample([[e], [e]], duplicate_ok)
        yield sample([[e, e]], duplicate_ok or t == 17)
    caller = by_tag[21][2][-1]
    for t in (10, 11, 15, 16, 17, 18, 19):
        e = deepcopy(by_tag[t])
        tail = e[2][1] if t in (18, 19) else e[2]
        tail[-1] = [1, caller]
        yield sample([[e]], True)
    different = deepcopy(by_tag[14])
    m = different[2][5][0]
    m[2] = [1, b"x" * 32]
    m[0] = f"packs/r/trees/{m[2][1].hex()}-{v.UID}.wtpack"
    yield sample([[by_tag[10]], [different]], False)
    # Different label classes can encode the same text. Entity names are
    # shared by all enrollment kinds. Key names persist after revocation.
    agent = [None, 3, [v.command(3, ["r", 2, "root", None])]]
    yield sample([[by_tag[2], agent]], False)
    yield sample([[agent]], True)
    yield sample([[by_tag[17]], [by_tag[18]]], True)
    revoke_key = [None, 8, [v.command(8, [[0, v.D], "retire old key"])]]
    for n in (3, 4, 5, 6):
        for j in (3, 4, 5, 6):
            yield sample([[by_tag[n]], [revoke_key], [by_tag[j]]], False)
            yield sample([[by_tag[n], by_tag[j]]], False)
