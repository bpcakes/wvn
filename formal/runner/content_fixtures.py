"""Pack lookup fixtures for the single-log catalog and typed role checks.

The reader is evaluated in Lean. Primitive observations use full preimages.
The codec consumes one actual frame under a caller-supplied output bound.
"""

import struct

from . import core_wire as w
from .fastcdc_vectors import GEAR, VALUES
from .log_fixtures import ULID, digest, pack, xof
from .wire import encode, require


def observation(alg, msg):
    return [alg, msg, digest(msg, alg)[1]]


def envelope(repo, suffix, target, kind, size, mode, payload):
    """Make one-entry compressed fixtures without reusing the Pack reader."""
    alg, member = target
    data = bytes([1, mode, kind]) + payload
    offset = len(data)
    data += struct.pack("<256I", *(int(i >= member[0]) for i in range(256)))
    data += member + struct.pack("<QIIB", 0, offset, size, kind)
    checksum = xof(data)
    n = len(data) - offset
    data += struct.pack(
        "<8s4BIQQ32s", b"WVNPACK1", 2, 1, alg, 0, 1, offset, n, checksum
    )
    key = f"packs/{repo}/data/{checksum.hex()}-{ULID}{suffix}.wdpack"
    return data, [
        key,
        repo,
        [1, checksum],
        digest(preimage(16, data[offset:-64]), alg),
        2,
        alg,
        len(data),
        1,
        offset,
        n,
    ]


def witnesses(raw):
    alg = raw[-54]
    off = struct.unpack_from("<Q", raw, len(raw) - 48)[0]
    return [observation(1, raw[:-64]), observation(alg, preimage(16, raw[off:-64]))]


def query(repo, sources, observations, codec, key, kind, size):
    packs = [[encode(m), p] for p, m in sources]
    hashes = [obs for p, _ in sources for obs in witnesses(p)] + observations
    return [235, [repo.encode(), packs, hashes, codec, key, kind], size]


def preimage(k, payload):
    label = {
        1: "tree",
        2: "chunk-manifest",
        6: "rev",
        7: "intent",
        8: "settlement",
        9: "receipt",
        10: "scope",
        11: "check-spec",
        12: "env-fp",
        13: "policy",
        14: "scope-page",
        15: "fc-page",
        16: "widx",
    }.get(k)
    if k in (8, 9):
        payload = w.canonical(payload)[0]
    return (f"wvn-{label}-v1\0".encode() + payload) if label else payload


def published(fixture):
    from .log_bytes import index

    for raw, m in zip(fixture.packs, fixture.catalog, strict=True):
        calls = []
        info, members = index(raw, codec=calls)
        require(m[2:] == info, "unique fixture Pack location")
        for (alg, mid, k), payload in members.items():
            observations = [observation(alg, preimage(k, payload))]
            require(observations[-1][-1] == mid, "fixture member binding")
            observations.extend(
                observation(alg, c[0]) for c in calls if c[0] is not None
            )
            args = (m[1], [(raw, m)], observations, calls, [alg, mid], k, len(payload))
            yield query(*args)
            if k in (10, 11, 12, 13, 14, 15, 16):
                yield query(*args[:2], [], *args[3:-1], None)


def compression(payload, raw_dict=None):
    import zstandard as zstd

    dictionary = (
        None
        if raw_dict is None
        else zstd.ZstdCompressionDict(raw_dict, dict_type=zstd.DICT_TYPE_RAWCONTENT)
    )
    encoded = zstd.ZstdCompressor(
        level=3, dict_data=dictionary, write_content_size=True
    ).compress(payload)
    decoder = zstd.ZstdDecompressor(dict_data=dictionary)
    require(
        decoder.decompress(
            encoded, max_output_size=len(payload), allow_extra_data=False
        )
        == payload,
        "reference decode",
    )
    params = zstd.get_frame_parameters(encoded)
    require(
        params.content_size == len(payload) and params.window_size <= 8388608,
        "codec profile",
    )
    return [raw_dict, encoded, len(payload), len(encoded), payload]


def zipped():
    # 1, 2 and 4-byte Frame_Content_Size, with the two-byte bias.
    for alg, n in enumerate((88, 256, 65792), 1):
        data = b"p" * n
        call = compression(data)
        require(call[1][4] >> 6 == alg - 1, "explicit content size width")
        target = digest(data, alg)
        raw, m = envelope("probe", "AA", target, 3, n, 1, call[1])
        obs = observation(alg, data)

        def case(
            value=None,
            *,
            repo="probe",
            blocks=None,
            target=target,
            role=3,
            rows=None,
            calls=None,
        ):
            return query(
                repo,
                [(raw, m)] if blocks is None else blocks,
                [obs] if rows is None else rows,
                [call] if calls is None else calls,
                target,
                role,
                value,
            )

        yield case(n)
        yield case(repo="other")
        yield case(role=4)
        yield case(target=digest(data, 1 + alg % 3))
        yield case(rows=[])
        yield case(calls=[])
        if alg != 1:
            continue
        bad = [*call[:-1], b"z" * n]
        yield case(calls=[bad, call])
        yield case(calls=[bad])
        yield case(calls=[[*call[:3], len(call[1]) - 1, data]])
        yield case(calls=[[*call[:-1], data[:-1]]])
        yield case(calls=[[None, call[1], n + 1, len(call[1]), data]])
        for i, v in enumerate(
            (
                m[0][:-1] + "x",
                "other",
                [1, bytes(32)],
                [1, bytes(32)],
                1,
                2,
                len(raw) + 1,
                2,
                m[8] + 1,
                m[9] + 1,
            )
        ):
            yield case(blocks=[(raw, [*m[:i], v, *m[i + 1 :]])])
        yield case(blocks=[(raw[:3] + bytes([raw[3] ^ 1]) + raw[4:], m)])
        yield case(blocks=[(raw[:-1] + bytes([raw[-1] ^ 1]), m)])
        for k, size, flags, body in (
            (3, n + 1, 1, call[1]),
            (3, n, 7, call[1]),
            (5, n, 1, call[1]),
            (3, n, 1, call[1] + call[1]),
        ):
            altered = envelope("probe", "AB", target, k, size, flags, body)
            yield case(
                blocks=[altered], calls=[[None, body, n, len(call[1]), data]], role=k
            )


def dictionary_cases():
    dictionary = xof(b"public raw-content dictionary", 2048)
    data = dictionary[500:1500] + b"abc" * 18
    call = compression(data, dictionary)
    require(len(call[1]) + 64 < len(data), "fixture must depend on its dictionary")
    for alg in (1, 2, 3):
        target = digest(data, alg)
        did = digest(dictionary, alg)
        ref = envelope("probe", "AA", target, 3, len(data), 3, did[1] + call[1])
        raw = pack("probe", "AB", [(did, 5, dictionary)], alg=alg)
        other = pack("probe", "AC", [(did, 3, dictionary)], alg=alg)
        foreign = pack("other", "AD", [(did, 5, dictionary)], alg=alg)
        obs = [observation(alg, data), observation(alg, dictionary)]
        yield query("probe", [ref, raw], obs, [call], target, 3, len(data))
        for sources in ([ref, raw], [raw, ref], [ref], [ref, other], [ref, foreign]):
            _, args, _ = query("probe", sources, obs, [call], target, 3, None)
            yield [
                281,
                [*args[:4], target, target, len(data), GEAR],
                len(data) if raw in sources else None,
            ]
        for dependencies in ([], [other], [foreign]):
            yield query("probe", [ref, *dependencies], obs, [call], target, 3, None)
        for observations, calls in (
            (obs[:1], [call]),
            (obs, [[None, *call[1:]]]),
            (obs, [[dictionary[1:], *call[1:]]]),
        ):
            yield query("probe", [ref, raw], observations, calls, target, 3, None)
        yield query("probe", [raw], obs, [], did, 5, len(dictionary))
        yield query("probe", [raw], obs, [], did, 3, None)


def assembled_cases():
    gear = GEAR
    # Force the same rolling cut as the public vector using only its final
    # 64 pre-boundary bytes. The earlier repeated bytes compress well.
    sample = b"".join(
        xof(b"wvn-cdc-vec-8-" + i.to_bytes(4, "little"), 1024) for i in range(300)
    )
    left = b"\0" * (294263 - 64) + sample[294263 - 64 : 294263]
    right = b"\1" * 5737
    chunks = [left, right]
    data = b"".join(chunks)
    state = length = 0
    cuts = []
    for b in data:
        state = (2 * state + VALUES[b]) & ((1 << 64) - 1)
        length += 1
        if length >= 262144 and not state & 0x003FD90F03530000:
            cuts.append(length)
            length = state = 0
    require([*cuts, length] == list(map(len, chunks)), "fixture cut")
    keys = [digest(x) for x in chunks]
    blob = digest(data)
    descriptor = encode(
        [
            1,
            blob,
            len(data),
            [[key, len(x)] for key, x in zip(keys, chunks, strict=True)],
        ]
    )
    message = b"wvn-chunk-manifest-v1\0" + descriptor
    rep = digest(message)
    root = pack("probe", "MA", [(rep, 2, descriptor)])
    calls = [compression(x) for x in chunks]
    members = [
        envelope("probe", suffix, key, 4, call[2], 1, call[1])
        for suffix, key, call in zip(("MB", "MC"), keys, calls, strict=True)
    ]
    samples = [observation(1, x) for x in [data, message, *chunks]]

    def case(sources, rows, calls, expected):
        _, args, _ = query("probe", sources, rows, calls, rep, 2, None)
        return [236, [*args[:4], blob, rep, len(data), gear], expected]

    for op, args, want in (
        case([root, *members], samples, calls, len(data)),
        case([root, *members[:1]], samples[1:], calls[:1], None),
        case([root, *members], samples[1:], calls, None),
    ):
        yield [op, args, want]
        yield [281, args, want]


def complete_packs(fixture, controls):
    """Run the full physical inventory test in addition to key lookups."""
    from .log_bytes import index
    from .log_fixtures import incarnation

    by_repo = {}
    for raw, meta in zip(fixture.packs, fixture.catalog, strict=True):
        by_repo.setdefault(meta[1], []).append((raw, meta))

    def case(repo, packs, obs, want=True, calls=None):
        inputs = query(repo, packs, obs, calls or [], None, 0, None)[1][:4]
        return [262, inputs, want]

    for repo, packs in sorted(by_repo.items()):
        calls = []
        members = {
            preimage(k, raw): alg
            for p, _ in packs
            for (alg, _, k), raw in index(p, codec=calls)[1].items()
        }
        obs = [observation(alg, msg) for msg, alg in members.items()]
        yield case(repo, packs, obs, calls=calls)
        yield case(repo, packs[::-1], obs, calls=calls)
        if controls:
            yield case(repo, packs + packs[:1], obs, False, calls)
            if calls:
                yield case(repo, packs, obs, False)
            # Kind 16 reuses the exact index preimage of a former pack.
            # Remove every copy of each required observation.
            op, args, _ = case(repo, packs, obs, calls=calls)
            for i, sample in enumerate(args[2]):
                if sample not in args[2][:i]:
                    yield (
                        op,
                        [*args[:2], [s for s in args[2] if s != sample], args[3]],
                        False,
                    )
    if not controls:
        return
    for series in (zipped, dictionary_cases):
        for op, args, want in series():
            if op != 235:
                continue
            r, packs, obs, calls, _, _ = args
            if want is not None:
                yield [262, [r, packs, obs, calls], True]
                if calls:
                    yield [262, [r, packs, obs, []], False]
    for alg in (1, 2, 3):
        data = b"shared representation"
        other = b"another value"
        d = digest(data, alg)
        obs = [observation(alg, raw) for raw in (data, other)]

        def single(seq, role, value):
            return pack("probe", incarnation(1, seq), [(d, role, value)], alg=alg)

        copies = [single(k, k, data) for k in (3, 4, 5)]
        yield case("probe", copies, obs)
        # Individually authentic catalogs still need to agree on the
        # Repository's digest algorithm for a single physical file read.
        extra = alg % 3 + 1
        mix = pack(
            "probe", incarnation(1, 81), [(digest(data, extra), 3, data)], alg=extra
        )
        _, args, _ = query(
            "probe", [copies[0], mix], [*obs, observation(extra, data)], [], d, 3, None
        )
        yield [262, args[:4], True]
        yield [281, [*args[:4], d, d, len(data), GEAR], None]
        yield case(
            "probe", [copies[0], single(4, 4, data), single(4, 5, data)], obs, False
        )
        # Ordinary first-match lookup succeeds even if the second copy
        # has an invalid member binding inside an authentic footer.
        bad = [copies[0], single(6, 3, other)]
        yield query("probe", bad, obs, [], d, 3, len(data))
        yield case("probe", bad, obs, False)
        for packs, want in (
            (copies, len(data)),
            (copies[::-1], len(data)),
            (copies[1:], None),
            ([*copies, single(8, 3, data)], len(data)),
            (bad, None),
            (bad[::-1], None),
        ):
            _, args, _ = query("probe", packs, obs, [], d, 3, want)
            yield [281, [*args[:4], d, d, len(data), GEAR], want]
        merged = pack("probe", incarnation(1, 7), [(d, 3, data), (d, 5, data)], alg=alg)
        yield case("probe", [merged], obs, False)


def attachments():
    """Physical closure of single-Digest log, trace and environment links."""
    from .log_fixtures import incarnation

    def sources(alg, items, *, extra=(), erased=()):
        """Distinct Packs let the same identifier occur under different roles."""
        data = []
        facts = {}
        for i, (k, raw) in enumerate(items):
            msg = preimage(k, raw)
            mid = digest(msg, alg)
            packed, meta = pack(
                "probe", incarnation(1, 1500 + i), [(mid, k, raw)], alg=alg
            )
            data.append([encode(meta), packed])
            for obs in [observation(alg, msg), *witnesses(packed)]:
                facts[obs[0], obs[1]] = obs
        for raw in extra:
            facts[alg, raw] = observation(alg, raw)
        return [data, list(erased), list(facts.values()), [], GEAR, []]

    def case(want, mode, d, items, **kw):
        return 368, [mode, b"probe", d, sources(d[0], items, **kw)], want

    salt = b"s" * 32

    def salted(size):
        b = encode([1, salt, b"\x00" * (size - 41)])
        require(
            len(b) == size and w.salted_bytes(w.canonical(b)), "SaltedBytesBlob size"
        )
        return b

    def intent(d, items, want, **kw):
        prose = encode([1, salt, "test", [], [], []])
        record = encode([1, digest(prose), [], d])
        return case(
            want,
            3,
            digest(preimage(7, record)),
            [(3, prose), (7, record), *items],
            **kw,
        )

    for size in (262144, 262145):
        raw = salted(size)
        key = digest(raw)
        rows = [(3, raw)]
        yield case(1 if size == 262144 else None, 0, key, rows)
        # Oversized kind 3 fails during Pack admission (null), before
        # any payload can be interpreted as a trace (Boolean result).
        yield case(True if size == 262144 else None, 1, key, rows)
        yield intent(key, rows, True if size == 262144 else None)
        cm = encode([1, key, size, [[key, size]]])
        cid = digest(preimage(2, cm))
        pages = [(2, cm), (4, raw)]
        yield case(2 if size > 262144 else None, 0, cid, pages)
        yield case(size > 262144, 1, cid, pages)
        yield intent(cid, pages, size > 262144)
        yield case(None, 0, key, pages)
        yield intent(key, pages, False)
    yield intent(None, [], True)
    for malformed in ([1, b"x" * 31, b""], [1, salt, "text"], [2, salt, b""]):
        raw = encode(malformed)
        key = digest(raw)
        yield case(1, 0, key, [(3, raw)])
        yield case(False, 1, key, [(3, raw)])

    # The tail makes the exact two-piece cut from PS-WIRE-VEC-01 without
    # disturbing the leading canonical SaltedBytesBlob envelope.
    sample = b"".join(
        xof(b"wvn-cdc-vec-8-" + i.to_bytes(4, "little"), 1024) for i in range(300)
    )
    left = salted(300000)[: 294263 - 64] + sample[294263 - 64 : 294263]
    right = b"\1" * 5737
    raw = left + right
    require(w.salted_bytes(w.canonical(raw)), "joined trace")
    whole, a, b = map(digest, (raw, left, right))
    cm = encode([1, whole, len(raw), [[a, len(left)], [b, len(right)]]])
    cid = digest(preimage(2, cm))
    rows = [(2, cm), (4, left), (4, right)]
    opts = {"extra": [raw]}
    yield case(3, 0, cid, rows, **opts)
    yield intent(cid, rows, True, **opts)
    yield case(None, 0, whole, rows, **opts)
    for tomb in (cid, whole, a, b):
        yield case(None, 0, cid, rows, erased=[tomb], **opts)
        yield intent(cid, rows, False, erased=[tomb], **opts)
    for miss in range(3):
        yield case(None, 0, cid, rows[:miss] + rows[miss + 1 :], **opts)
    yield case(None, 0, cid, rows)  # missing whole-file observation
    # A legitimate WholeBlob can contain the exact manifest preimage.
    # An untagged pointer must never silently select either role.
    both = [*rows, (3, preimage(2, cm))]
    yield case(None, 0, cid, both, **opts)
    yield intent(cid, both, False, **opts)

    def env(alg, want, values=None, *, salt=salt, erased=False, missing=False):
        items = []
        extra = {}
        ref = None
        if values is not None:
            payload = encode([1, salt, values])
            ref = digest(payload, alg)
            if not missing:
                items.append((3, payload))
            if erased:
                extra["erased"] = [ref]
        tool = digest(b"tool", alg)
        record = encode([1, ["check"], ref, tool, tool, []])
        return case(
            want, 2, digest(preimage(12, record), alg), [(12, record), *items], **extra
        )

    for alg in (1, 2, 3):
        yield env(alg, True)
        yield env(alg, True, {"USER_SETTING": ""})
        yield env(alg, False, {})
        yield env(alg, False, {"X": "v"}, salt=salt[1:])
        yield env(alg, False, {"X": "v"}, erased=True)
        yield env(alg, False, {"X": "v"}, missing=True)
    for name in (
        "WVN_CANDIDATE_DIR",
        "WVN_BASE_DIR",
        "WVN_DRIVER_DIR",
        "GIT_DIR",
        "GIT_WORK_TREE",
        "TMPDIR",
        "SCCACHE_BASEDIRS",
        "WVN_BUILDCACHE_URL",
    ):
        yield env(1, True, {name: "$WVN_RUN_DIR/work"})
        yield env(1, False, {name: "staging/work"})
    for values in (
        {"": "v"},
        {"n" * 257: "v"},
        {"X": "v" * 4097},
    ):
        yield env(1, False, values)
    yield env(1, None, {str(i): "v" * 4096 for i in range(64)})


def cases():
    yield from zipped()
    yield from dictionary_cases()
    yield from assembled_cases()
    yield from attachments()
