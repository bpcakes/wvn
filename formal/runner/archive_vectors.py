"""Historical role membership at a particular slot and current physical lookup.

Phase A compares exact directory contents before retirement. The cold
reader in phase B gets the directory, original slot keys and the surviving
Packs only. The compact reference is verified against the signed log.
"""

from copy import deepcopy

from . import core_wire as w
from .content_fixtures import observation, preimage, witnesses
from .log_fixtures import digest, incarnation, pack
from .wire import encode, require

REPO = "acme"


def describe(physical, codec=None):
    from .log_bytes import index

    listings, sources, samples = [], [], {}
    for raw, meta in physical:
        sources.append([encode(meta), raw])
        for a, x, y in witnesses(raw):
            samples[a, x] = [a, x, y]
        rows = []
        for (alg, mid, k), body in index(raw, codec=codec)[1].items():
            msg = preimage(k, body)
            samples[alg, msg] = observation(alg, msg)
            require(samples[alg, msg][-1] == mid, "archive preimage")
            rows.append([[alg, mid], k])
        listings.append([meta[0].encode(), meta[3], sorted(rows)])
    return listings, sources, list(samples.values())


def online(physical):
    listings, sources, samples = physical

    def answer(valid, view=listings, ps=sources, h=samples):
        return 291, [REPO.encode(), ps, h, [], view], valid

    yield answer(True)
    for i, (_, _, entries) in enumerate(listings):
        view = deepcopy(listings)
        view[i][0] += b"_unknown"
        yield answer(False, view)
        view = deepcopy(listings)
        view[i][2].pop()
        yield answer(False, view)
        view = deepcopy(listings)
        view[i][2][0][1] = entries[0][1] % 16 + 1
        yield answer(False, view)
        damaged = deepcopy(sources)
        damaged[i][1] = damaged[i][1][:-1]
        yield answer(False, ps=damaged)
        if len(entries) > 1:
            view = deepcopy(listings)
            view[i][2].reverse()
            yield answer(False, view)
    yield answer(False, [*listings, listings[0]])
    yield answer(False, h=samples[:-1])


def sequence(initial, middle, final, target):
    start = initial[0]
    fresh = middle[0]
    end = final[0]

    def image(want, states, before=None):
        return (
            293,
            [REPO.encode(), [start, []] if before is None else before, states],
            want,
        )

    yield image(True, [])
    yield image(True, [[fresh, [target]], [end, [target]]])
    yield image(True, [[end, [target]]])
    yield image(False, [[fresh, [target]], [end, []]])
    yield image(False, [[start, [target]]])
    yield image(False, [[fresh, []]])
    yield image(False, [[fresh, [target]], [start, [target]]])
    yield image(False, [[fresh, [target]], [[], [target]]])
    yield image(False, [[fresh, [target, [1, b"q" * 32]]]])
    yield image(False, [], [start, [target]])
    yield image(False, [[end[:-1], [target]]])
    yield image(False, [[end + [end[0]], [target]]])


def queries(initial, final, target, original, sibling):
    archive = initial[0]
    live, ps, samples = final
    require(
        target not in [key for _, _, members in live for key, _ in members],
        "erased ID in projection",
    )

    def read(want, role, prior=(), own=(original,), ds=(target,), all_rows=archive):
        return (
            292,
            [
                REPO.encode(),
                all_rows,
                list(prior),
                list(own),
                ps,
                list(ds),
                samples,
                [],
                role,
            ],
            want,
        )

    old = {k: v for k, _, v in archive}[original]
    for d, kind in old:
        expected = [1] if d == target else [0, len(b"retained")]
        yield read(expected, [d, kind])
        yield read(expected, [d, kind], prior=[original], own=[])
        yield read(None, [d, kind], own=[])
        yield read(None, [d, kind], own=[sibling])
        yield read(None, [d, kind], own=[live[0][0]])
        yield read(None, [d, kind], all_rows=live)
        yield read(None, [d, 4 if kind == 3 else 3])
        if d == target:
            yield read(None, [d, kind], ds=[])
        else:
            yield read(None, [d, kind], ds=[d, target])
    yield read(None, [target, 3], all_rows=archive + [archive[0]])
    for foreign, wrong in ((b"/acme/", b"/payroll/"), (b".wdpack", b".wtpack")):
        view = deepcopy(archive)
        other = original.replace(foreign, wrong)
        view[0][0] = other
        # Both selectors are wrong in the same way. The directory
        # parser must still reject the key for this Repository.
        yield read(None, [target, 3], all_rows=view, own=[other])
    wrong = deepcopy(archive)
    wrong[0][2].reverse()
    yield read(None, [target, 3], all_rows=wrong)


def cases(fixture):
    for alg in (1, 2, 3):

        def item(raw, k=3):
            return digest(preimage(k, raw), alg), k, raw

        def emit(epoch, n, *entries):
            return pack(REPO, incarnation(epoch, n), entries, alg=alg)

        retained = item(b"retained")
        erased = item(b"discarded bytes")
        sibling = item(b"in another slot")
        structural = item(encode([1, False, False, []]), 1)
        old = emit(1, 10, erased, retained)
        other = emit(1, 11, sibling)
        tree = emit(1, 12, structural)
        first = describe([old, other, tree])
        second = describe([emit(1, 13, retained), other, tree])
        last = describe([emit(2, 1, sibling, retained), emit(2, 2, structural)])
        for point in (first, second, last):
            yield from online(point)
        yield from sequence(first, second, last, erased[0])
        yield from queries(
            first, last, erased[0], old[1][0].encode(), other[1][0].encode()
        )
        # Preserve digest and bytes but drop the original kind.
        wrong = describe([emit(2, 3, sibling, item(b"retained", 4)), tree])
        yield 293, [REPO.encode(), [first[0], []], [[wrong[0], [erased[0]]]]], False
        yield (
            293,
            [
                REPO.encode(),
                [first[0], []],
                [[last[0][:-1], [erased[0], structural[0]]]],
            ],
            False,
        )
        # A digest can have multiple legitimate DataPack roles, on distinct Packs.
        two = describe([emit(1, 2, retained), emit(1, 3, item(b"retained", 4))])
        yield 293, [REPO.encode(), [two[0], []], [[[], [retained[0]]]]], True

    yield from at_redaction(fixture)
    yield from at_redaction(fixture.extensions["erasure"])
    yield from at_redaction(fixture.extensions["consolidated"])


def recover(meta, ref, raw, listing):
    """Cold recovery gets the original metadata and no retired payload."""
    sample = observation(meta[5], preimage(16, raw))
    require(sample[-1] == ref[-1][1], "kind 16 binding")

    def case(want=False, m=meta, r=ref, bs=raw, rows=listing, obs=None):
        return (
            336,
            [
                REPO.encode(),
                encode(m),
                encode(r),
                bs,
                rows,
                [sample] if obs is None else obs,
            ],
            want,
        )

    yield case(True)
    yield case(obs=[])
    yield case(bs=raw[1:])
    yield case(bs=raw + bytes(1))
    yield case(rows=[*listing[:2], listing[2][1:]])
    for i in [0, 1, 3, 4, 5, 6, 7, 8, 9]:
        m = deepcopy(meta)
        if i < 2:
            m[i] += "x"
        elif i == 3:
            m[3][1] = bytes(32)
        else:
            m[i] += 1
        yield case(m=m)
    for i in range(5):
        row = deepcopy(ref)
        if i < 2:
            row[i] += "x"
        elif i == 4:
            row[4][1] = bytes(32)
        else:
            row[i] += 1
        yield case(r=row)
    # Recompute the claimed digest for a bad fanout. Byte binding and
    # layout validation must both hold independently.
    for i in (0, 1023, len(raw) - 1):
        changed = raw[:i] + bytes([raw[i] ^ 255]) + raw[i + 1 :]
        cert = observation(meta[5], preimage(16, changed))
        wid = [cert[0], cert[2]]
        yield case(
            m=[*meta[:3], wid, *meta[4:]],
            r=[*ref[:4], wid],
            bs=changed,
            rows=[listing[0], wid, listing[2]],
            obs=[cert],
        )


def at_redaction(fixture):
    """Check original directory, sequence of images and terminal reader independently."""
    from .log_bytes import index

    objects = {
        m[0]: (p, m)
        for m, p in zip(fixture.catalog, fixture.packs, strict=True)
        if m[1] == REPO
    }
    history = []
    commands = []
    for frame in fixture.frames:
        for repo, tag, fields in w.canonical(frame)[3]:
            if repo != REPO or tag not in (20, 21):
                continue
            if tag == 20:
                deleted, added, retired = fields[:3]
            else:
                deleted = []
                added, retired = fields[4:6]
            history.append((deleted, added, retired))
            commands.append(
                [encode([repo, tag, fields]), describe(objects[m[0]] for m in added)[0]]
            )

    new_keys = {m[0] for _, added, _ in history for m in added}
    current = {key: value for key, value in objects.items() if key not in new_keys}
    original, _, _ = describe(current.values())
    erased = []
    images = []
    signed = []
    for deleted, added, retired in history:
        codecs = []
        retired_packs = [current[row[1]] for row in retired]
        listings, ps, obs = describe(retired_packs, codecs)
        require(
            [x[:2] for x in listings] == [[v[1].encode(), v[4]] for v in retired],
            "authenticated retirement directory",
        )
        args = [REPO.encode(), ps, obs, codecs]
        yield 300, [*args, encode(retired)], True
        for k in range(7):
            wrong = deepcopy(retired)
            first = wrong[0]
            if k < 4:
                first[k] = ["payroll", "other", 3 - first[2], 2][k]
            elif k == 4:
                first[4] = [1, bytes(32)]
            elif k == 5:
                first[4] = [2, bytes(48)]
            else:
                first[4] = []
            yield 300, [*args, encode(wrong)], False
        if len(retired) > 1:
            yield 300, [*args, encode(retired[:-1])], False
            yield 300, [*args, encode(retired[::-1])], False
        for row, listing in zip(retired, listings, strict=True):
            address = row[1]
            raw, m = current.pop(address)
            yield from recover(m, row, raw[m[-2] : -64], listing)
            sizes = {(a, d, k): len(p) for (a, d, k), p in index(raw)[1].items()}
            signed.append((listing, sizes))
        for m in added:
            require(m[0] not in current, "fresh replacement")
            current[m[0]] = objects[m[0]]
        erased = erased + deleted
        calls = []
        live, ps, obs = describe(current.values(), calls)
        images.append([live, erased])
        yield 291, [REPO.encode(), ps, obs, calls, live], True
        # The oracle derives the next image from the actual signed log fields.
        # Compare ordered directories and the exact erasure prefix at every cut.
        prefix = commands[: len(images)]
        seen = [ls for ls, _ in signed]

        def cut(ok, xs=prefix, start=original, end=images[-1], removed=seen):
            return 315, [REPO.encode(), [start, []], xs, end, removed], ok

        yield cut(True)
        yield cut(False, prefix[:-1])
        yield cut(False, removed=seen[:-1])
        yield cut(False, start=original[:-1])
        yield cut(False, end=[live[:-1], erased])
        yield cut(False, xs=[*prefix, prefix[-1]])
        yield cut(False, start=[*original, *prefix[-1][1]])
        yield cut(False, xs=[*prefix[:-1], [prefix[-1][0], []]])
        if len(prefix) > 1:
            yield cut(False, prefix[::-1])

    yield 293, [REPO.encode(), [original, []], images], True
    if len(history) > 1:
        yield 293, [REPO.encode(), [original, []], [*images, [original, erased]]], False

    # Only signed historical directories, tombstone IDs and surviving Packs
    # are available now. No historical payload appears in the observation
    # table. Verify all recorded rows, including each occurrence of a member.
    archived = [ls for ls, _ in signed]
    active_keys = {k for k, _, _ in live}
    for (key, _, rs), sizes in signed:
        require(key not in active_keys, "retired key retained")
        for d, k in rs:
            result = [1] if d in erased else [0, sizes[(*d, k)]]
            yield (
                292,
                [REPO.encode(), archived, [], [key], ps, erased, obs, calls, [d, k]],
                result,
            )
        # The final physical directory cannot justify a historical origin.
        yield 292, [REPO.encode(), live, [], [key], ps, erased, obs, calls, rs[0]], None
        yield (
            292,
            [REPO.encode(), archived, [], [], ps, erased, obs, calls, rs[-1]],
            None,
        )
    for (address, _, _), _ in signed:
        for (a, d, _), body in index(objects[address.decode()][0])[1].items():
            if [a, d] in erased:
                require(
                    all(body not in p for _, p in ps)
                    and all(body not in m for _, m, _ in obs),
                    "retired payload handed to the cold reader",
                )
    require(
        all(
            [a, d] not in erased
            for raw, _ in current.values()
            for a, d, _ in index(raw)[1]
        ),
        "erased data is still physically present",
    )


def large_index(tool, temp):
    """The fourth generator example is a standalone command, not a fourth extension of the log."""
    from .log_fixtures import FixtureKey, directory
    from .log_bytes import index, retired_directory

    repo = "payroll"
    members = [
        (digest(s), 3, s) for s in (f"file_{i:05d}\n".encode() for i in range(7000))
    ]
    synthetic = b"API_KEY=secret_7001\n"
    target = digest(synthetic)
    before, meta = pack(repo, incarnation(2, 15), [*members, (target, 3, synthetic)])
    after, clean = pack(repo, incarnation(2, 16), members)
    wid, kind, raw = directory(meta, before)
    retired, wit = pack(repo, incarnation(2, 17), [(wid, kind, raw)])
    ref = [repo, meta[0], meta[4], meta[5], wid]
    rows = retired_directory(meta, ref, raw)
    require(
        index(before)[0] == meta[2:]
        and index(after)[0] == clean[2:]
        and set(index(after)[1]) == set(rows) - {(*target, 3)}
        and index(retired)[1][(*wid, 16)] == raw
        and len(rows) == 7001,
        "large retirement",
    )
    data = [[target], [clean, wit], [ref], 0]
    cmd = [1, 2, "usr_alice", "idem_big_red", 12050, 20000, [20, [repo, *data]]]
    root = FixtureKey(tool, temp, 2, "alice_root")
    vote = root.signed("op-sign", cmd)
    entry = [repo, 20, [*data, [vote]]]
    require(
        len(raw) > 262144 and len(vote[0]) < 2048 and w.entry(entry), "large command"
    )
    yield 204, [encode(entry)], 20

    # The binary directory survives in a different Pack from the replacement bytes.
    def listing_for(entries):
        labels = [[[a, d], k] for a, d, k in entries]
        parts = [labels[i : i + 4096] for i in range(0, len(labels), 4096)]
        return [meta[0].encode(), wid, [1, parts]]

    listing = listing_for(rows)
    sample = observation(meta[5], preimage(16, raw))
    args = [repo.encode(), encode(meta), encode(ref), raw, listing, [sample]]
    yield 336, args, True
    for indices in ((6,), (7,), (8,), (9,), (6, 8), (6, 9)):
        wrong = list(meta)
        for position in indices:
            wrong[position] += 1
        yield 336, [args[0], encode(wrong), *args[2:]], False
    yield 336, [*args[:4], listing_for(rows[1:]), [sample]], False
    yield 336, [*args[:3], raw[:-1], *args[4:]], False
    yield 336, [*args[:2], encode([repo, clean[0], *ref[2:]]), *args[3:]], False
    yield 336, [*args[:1], encode(clean), *args[2:]], False
    yield 336, [*args[:5], []], False
