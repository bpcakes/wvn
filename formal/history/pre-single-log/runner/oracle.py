"""Independent framed CBOR fixtures for the seven executable Lean kernels."""

from copy import deepcopy
from functools import cache
import itertools
import struct
import subprocess

from . import (
    backup_vectors,
    catalog_vectors,
    chunk_vectors,
    core_vectors,
    decision_vectors,
    deploy_vectors,
    fastcdc_vectors,
    git_vectors,
    history_vectors,
    interop,
    lock_vectors,
    pack_vectors,
    policy_vectors,
    projection_vectors,
    promotion_vectors,
    protocol_vectors,
    release_vectors,
    scope_vectors,
    trace_vectors,
    tree_vectors,
    wave3_vectors,
    zstd_vectors,
)
from .wire import lead


def encode(value):
    if value is None:
        return b"\xf6"
    if type(value) is bool:
        return b"\xf5" if value else b"\xf4"
    if type(value) is int:
        return lead(0, value) if value >= 0 else lead(1, -1 - value)
    if type(value) is bytes:
        return lead(2, len(value)) + value
    if isinstance(value, (tuple, list)):
        return lead(4, len(value)) + b"".join(map(encode, value))
    raise TypeError(value)


def frame(raw):
    return struct.pack(">I", len(raw)) + raw


def changed(items, i, replacement):
    copy = deepcopy(items)
    copy[i] = replacement
    return copy


def pack_cases():
    digest = bytes(range(32))

    def tail(count, payload, kind=2):
        return struct.pack(
            "<8sB3sIQQ32s",
            b"WVNPACK1",
            kind,
            b"\x01\0\0",
            count,
            payload,
            1024 + 49 * count,
            digest,
        )

    def metadata(offset, compressed, plain, kind):
        return struct.pack("<QIIB", offset, compressed, plain, kind)

    payload_cap = 2**27
    n = 262144
    total = payload_cap + 49 * n + 1088
    footer = tail(n, payload_cap)
    yield 10, [total, footer], [2, n, payload_cap, 12846080, digest]
    for i, bad in [(0, 0), (8, 0), (9, 0), (10, 1), (11, 1), (12, 1), (16, 1), (24, 1)]:
        yield 10, [total, footer[:i] + bytes([bad]) + footer[i + 1 :]], None
    yield 10, [total + 49, tail(n + 1, payload_cap)], None
    yield 10, [total + 1, tail(n, payload_cap + 1)], None
    yield 10, [total, footer + b"\0"], None
    for i in range(64):
        yield 10, [total, footer[:i]], None
    yield 10, [1088, tail(0, 0)], None
    caps = (0, 52428800, 1048576, 262144, 4194304, 65536, 52428800)
    for kind in range(7):
        for pack_kind in (1, 2):
            for plain in (0, 1, caps[kind], caps[kind] + 1, 4194304, 4194305, 52428800, 52428801):
                row = [payload_cap - 3, 3, plain, kind]
                ok = kind in ((1, 2, 6) if pack_kind == 1 else (3, 4, 5))
                ok &= plain <= caps[kind]
                yield (
                    11,
                    [total, tail(n, payload_cap, pack_kind), metadata(*row)],
                    row if ok else None,
                )
    for offset, compressed in [
        (0, 0),
        (payload_cap, 1),
        (payload_cap - 1, 2),
        (2**64 - 1, 2),
        (0, 2**32 - 1),
    ]:
        yield 11, [total, footer, metadata(offset, compressed, 1, 3)], None
    for i in range(17):
        yield 11, [total, footer, metadata(0, 1, 1, 3)[:i]], None
    ids = [bytes(32), b"\xff" * 32]
    words = struct.pack("<256I", *([1] * 255 + [2]))
    yield 12, [ids, words], True
    yield 12, [ids[::-1], words], False
    yield 12, [[ids[0], ids[0]], struct.pack("<256I", *([2] * 256))], False
    for i in (0, 1, 127, 254, 255):
        yield 12, [ids, words[: i * 4] + bytes(4) + words[(i + 1) * 4 :]], False
    raw = (
        b"\x01\x00\x04a\x01\x00\x03b"
        + words
        + b"".join(ids)
        + metadata(4, 4, 1, 3)
        + metadata(0, 4, 1, 4)
        + tail(2, 8)
    )
    yield 13, [digest, raw], True
    yield 13, [digest[::-1], raw], False
    for i in (8, 1032, 1096, len(raw) - 64, len(raw) - 54, len(raw) - 1):
        yield 13, [digest, raw[:i] + bytes([raw[i] ^ 3]) + raw[i + 1 :]], False
    for size in (0, 1, 2**24, 2**24 + 1, payload_cap, payload_cap + 1):
        for slot in range(9):
            start = slot * 2**24
            yield (
                14,
                [size, slot],
                ([start, min(size - start, 2**24)] if start < size <= payload_cap else None),
            )


def path_cases():
    for all_paths, hit, deny in itertools.product((False, True), repeat=3):
        yield (
            20,
            [[all_paths, [7] if hit else [], [7] if deny else []], 7],
            (all_paths or hit) and not deny,
        )
    read = [True, [], [9]]
    write = [False, [1, 2, 3], []]
    s = [
        read,
        write,
        [8, 10],
        [[8, 2]],
        [[8, 2, 71], [8, 9, 77]],
        [70],
        [[3, 70], [4, 71], [5, 77]],
        [],
        True,
    ]
    file = [0, 70, False, 7, [8, 2], 71]
    old = [0, 77, True, 6, None, None]
    for change, result in [
        (file, [[0, 70, False, 7]]),
        ([4], []),
        ([1, b"../x", None], [[1, b"../x"]]),
        ([2, 33], [[2, 33]]),
        ([3, 3, [4]], [[3, 3, [4]]]),
        ([3, 5, [3, 4]], None),
        (changed(file, 1, 77), None),
        (changed(file, 5, 77), None),
        (changed(file, 4, [8, 9]), None),
        (changed(file, 4, [7, 2]), None),
    ]:
        yield 21, [s, 8, [[1, change]], 1, None], result
    changes = [[1, file], [3, [4]]]
    yield 21, [s, 8, changes, 9, old], [[0, 77, True, 6]]
    yield 21, [s, 8, changes, 8, None], []
    for bad in (changes[::-1], changes[:1] * 2, [[9, [4]]], [[4, file]]):
        yield 21, [s, 8, bad, 1, old], None
    for index, value in [
        (0, [True, [], [2]]),
        (1, [True, [], [2]]),
        (2, [10]),
        (3, []),
        (4, []),
        (5, []),
        (7, [[1, 9]]),
    ]:
        yield 21, [changed(s, index, value), 8, changes, 1, old], None
    yield 21, [changed(s, 8, False), 8, [[1, [2, 33]]], 1, None], None


def check_cases():
    key = [1, 2, 3, 4, True]
    rule = [key, True, True, True, 10, 50, [5], [6]]
    a = [20, 19, 100, 31, 30, 7, [8], [], [key]]
    b = changed(a, 0, 21)
    r = [key, True, 0, True, True, 10, 8, 5, True, 31, 30, 7, 6, 50, 20]
    # Exercise every simple equality, freshness limit and membership test
    # independently, including failure only at the second endpoint.
    for op in (30, 31, 32):
        args = [rule, b] if op != 32 else [rule, a, b]
        yield op, [*args, [r]], True
        yield op, [*args, []], False
        for i, value in enumerate([8, 9, 4, 5, False]):
            yield op, [*args, [changed(r, 0, changed(key, i, value))]], False
        for i, value in enumerate([False, 1, False, False, 9, 9, 6, False, 32, None, 6, 7, 49], 1):
            yield op, [*args, [changed(r, i, value)]], False
        for i, value in [
            (2, 49),
            (3, 32),
            (4, 31),
            (5, 8),
            (6, []),
            (7, [8]),
            (8, []),
            (8, [changed(key, 0, 2)]),
        ]:
            yield op, [*args[:-1], changed(b, i, value), [r]], False
        yield op, [changed(rule, 5, None), *args[1:], [changed(r, 13, 101)]], False
        yield op, [changed(rule, 3, False), *args[1:], [changed(r, 10, None)]], True
        yield op, [changed(rule, 3, False), *args[1:], [r]], False
        yield op, [*args, [changed(r, 13, 101), r]], True
    # Same root needs no parity for §6.3, elision always needs live parity.
    yield 30, [rule, changed(a, 8, []), [r]], True
    yield 32, [rule, changed(a, 8, []), a, [r]], False
    yield 32, [rule, a, changed(b, 4, 40), [r, changed(r, 10, 40)]], False
    yield 32, [changed(rule, 2, False), a, b, [r]], False
    yield 32, [changed(rule, 1, False), a, a, [changed(r, 8, False)]], False

    # Each bit breaks exactly one of the eleven conditions. The candidate
    # differs from the Receipt root, so qualification controls the last bit.
    faults = [
        (1, False),
        (6, 9),
        (0, changed(key, 1, 3)),
        (7, 6),
        (8, False),
        (9, 32),
        (10, None),
        (11, 6),
        (12, 7),
        (13, 49),
    ]
    for mask in range(1 << 11):
        row = list(r)
        for i, (field, invalid) in enumerate(faults):
            if mask & (1 << i):
                row[field] = invalid
        right = b if not (mask & 1024) else changed(b, 8, [])
        for op, contexts in ((30, [right]), (31, [right]), (32, [a, right])):
            yield op, [rule, *contexts, [row]], mask == 0

    # No union of complementary rows may stand in for one valid Receipt.
    for op, contexts in ((30, [b]), (31, [b]), (32, [a, b])):
        split = [changed(r, field, invalid) for field, invalid in faults]
        yield op, [rule, *contexts, split], False
        yield op, [rule, *contexts, [*split, r]], True
        yield op, [rule, *contexts[:-1], changed(b, 4, 0), [changed(r, 10, 0)]], op != 32
        yield op, [rule, *contexts[:-1], changed(b, 4, 0), [changed(r, 10, None)]], False
        same_base = changed(b, 1, b[0])
        yield op, [rule, *contexts[:-1], same_base, [changed(r, 10, b[3])]], op != 32
        yield op, [rule, *contexts[:-1], same_base, [r]], False


def approval_cases():
    graph = [[1], [1], [1], [1], [2], [2], [3], [4], [2, 4], [2, 3], [2, 5], [], [2, 3, 4]]
    yield 40, [graph], True
    for i, bad in [
        (0, [1, 2]),
        (1, []),
        (2, []),
        (3, []),
        (5, []),
        (6, []),
        (7, []),
        (8, [2]),
        (12, [2, 4]),
        (12, [2, 3, 4, 6]),
    ]:
        yield 40, [changed(graph, i, bad)], False
    restored = changed(changed(changed(graph, 6, [3, 5]), 8, [2, 4, 5]), 12, [2, 3, 4, 5])
    yield 40, [restored], False
    yield 40, [changed(restored, 11, [5])], True
    identity = [1, 2, 3, 4, 5]
    delta = [0, True, False, False, True, True, True, True, True, True, True, graph]
    q = [identity, identity, True, True, 6, 7, 8, 9, True, True, True, [delta]]
    yield 41, [q], True
    for i in range(5):
        yield 41, [changed(q, 0, changed(identity, i, 100))], False
    for i, value in [(2, False), (3, False), (7, None), (8, False), (9, False), (10, False)]:
        yield 41, [changed(q, i, value)], False
    yield 41, [changed(changed(q, 7, None), 6, 7)], True
    # Reusing the approved Revision requires its actual base to be the target.
    same = changed(changed(q, 7, None), 4, 3)
    yield 41, [same], False
    yield 41, [changed(same, 7, 9)], False
    yield 41, [changed(same, 6, 7)], True
    for region in range(13):
        yield 41, [changed(q, 11, [changed(delta, 0, region)])], region in (0, 9, 10)
    for i in range(1, 5):
        yield 41, [changed(q, 11, [changed(delta, i, not delta[i])])], False
    for i in range(5, 11):
        yield 41, [changed(q, 11, [changed(changed(delta, 0, 9), i, False)])], False
    wrong = changed(changed(delta, 0, 10), 11, changed(graph, 7, []))
    yield 41, [changed(q, 11, [delta, wrong])], False


def policy_cases():
    x, y = [1, 10, 5], [2, 20, None]
    cfg = [[1, 2], 8, 9, 7, [x, y], [x], [x], []]
    yield 50, [cfg, cfg], True
    for i in range(4):
        yield 50, [cfg, changed(cfg, i, [] if i == 0 else 0)], False
    for i in (5, 6, 7):
        yield 50, [cfg, changed(cfg, i, [y, *cfg[i]])], True
        yield 50, [cfg, changed(cfg, i, [*cfg[i], y])], True
    yield 50, [cfg, changed(cfg, 6, [])], False
    yield 50, [cfg, changed(changed(cfg, 6, [x, y]), 7, [y])], False
    for body, age in [(10, 0), (10, 4), (10, 6), (11, 4), (10, None)]:
        d = [1, body, age]
        newer = cfg[:4] + [[d, y], [d], [d], []]
        yield 50, [cfg, newer], body == 10 and age in (0, 4)
    yield 50, [cfg, changed(cfg, 4, [x, [2, 20, 1]])], False


def journal_cases():
    maximum = 2**63 - 1
    reserve = 65536
    cap = maximum - 2 - reserve
    for x, delta in itertools.product(
        (-(2**63), -1, 0, 1, maximum - 2, maximum - 1, maximum, 2**64 - 1),
        (0, 1, 2, maximum - 1, maximum, 2**64 - 1),
    ):
        yield 60, [x, delta], x + delta if 0 <= x <= x + delta < maximum else None
    h = [2, 3, 9, 10, [2], 3, 9, 10, False, 0]
    entry = [0, 2, 3, True, [5], [7]]
    for n in (0, 1, 32, 33):
        yield 61, [h, [changed(entry, 5, [20 + i]) for i in range(n)]], 1 <= n <= 32
    for i, value in [(0, None), (1, 4), (2, 8), (3, 11), (4, []), (5, 2), (6, 8), (7, maximum)]:
        yield 61, [changed(h, i, value), [entry]], False
    for i, value in [(0, 1), (1, 1), (2, 1), (3, False)]:
        yield 61, [h, [changed(entry, i, value)]], False
    for reads, writes in [([5], [6]), ([7], [6]), ([5], [5]), ([6], [7])]:
        yield 61, [h, [entry, entry[:4] + [reads, writes]]], (reads, writes) == ([5], [6])
    for n in [cap - 1, cap, cap + 1, maximum - 2, maximum - 1]:
        for recovery, tag in [(False, 1), (True, 4), (True, 5), (True, 1)]:
            for k in (0, reserve - 1, reserve):
                header = [None, n, 9, 10, [], n, 9, 10, recovery, k]
                ok = (
                    n < cap and k <= 4096
                    if not recovery
                    else (
                        n + 2 + k < maximum if tag == 4 else tag == 5 and n < maximum - 1 and k == 0
                    )
                )
                yield 61, [header, [[tag, None, n, True, [], []]]], ok
    for recovery, kinds in [(False, [1, 2]), (True, [3, 5]), (True, [3, 4]), (False, [3, 1])]:
        header = [None, 1, 9, 10, [], 1, 9, 10, recovery, 1]
        yield 61, [header, [[k, None, 1, True, [], []] for k in kinds]], kinds == [3, 1]
    # Membership of a finalization requires the exact operation, subject
    # kind, subject ID, begin ordinal and an in-prefix later ordinal.
    first = [1, False, 7, 0, 3, 1]
    second = [1, False, 8, 2, 4, 1]
    closed = [2, True, 7, 0, 3, 1]
    third = [3, False, 9, 1, 5, 3]
    for cursor, expected in ((0, 0), (1, 0), (2, 2), (3, 1), (4, 2)):
        yield 62, [cursor, [first, second, closed, third]], [expected, True]
    for i, bad in ((0, 0), (0, 1), (0, 3), (2, 8), (3, 2), (4, 4), (5, 0)):
        yield 62, [3, [first, changed(closed, i, bad)]], [1, True]
    for n in (maximum - 5, maximum - 4, maximum - 3, maximum - 2, maximum - 1, maximum, 2**64 - 1):
        for log, k in (([], 0), ([first], 1), ([first, second], 2), ([first, second, closed], 1)):
            yield 62, [n, log], [k, n + 2 + k < maximum]
    # The same subject variants drive frame admission, open-set matching
    # and recovery. Identical numbers in different variants never match.
    for begin_kind, end_kind in itertools.product(range(5), repeat=2):
        begin = changed(first, 3, begin_kind)
        end = changed(closed, 3, end_kind)
        same = begin_kind == end_kind
        yield 62, [3, [begin, end]], [int(not same), True]
        yield 63, [2, [begin], [end]], 0 if same else None
        started = [7, begin_kind, 3, 1]
        projected = [7, end_kind, 3, 1]
        yield 66, [5, [started], [projected], []], [[], True] if same else [[7], False]
    # Exercise arithmetic separately. Mixed begins and finishes cannot
    # share the open-set write key in an actual control frame.
    for n in (0, cap - 1, cap, cap + 1):
        for k in (0, 1, 4095, 4096, 4097):
            for begins, finals in ((1, 0), (0, 1), (2, 0), (16, 16), (32, 0), (32, 1)):
                hdr = [None, n, 9, 10, [], n, 9, 10, False, k]
                es = [
                    [tag, None, n, True, [], [i]]
                    for i, tag in enumerate([6] * begins + [3] * finals)
                ]
                ok = (
                    n < cap
                    and k <= 4096
                    and finals <= k
                    and k + begins - finals <= 4096
                    and len(es) <= 32
                    and n + 3 + k + begins - finals + 4096 < maximum
                )
                yield 61, [hdr, es], ok
    repo_max = maximum - 2 - 4096 - 4096
    for n in (repo_max - 1, repo_max, repo_max + 4096, maximum - 2, maximum - 1, maximum):
        for recovery, tag in ((False, 0), (True, 0), (True, 7), (True, 8)):
            for left in (0, 1, 4096, 8192, 8193, 2**64 - 1):
                hdr = [2, n, 1, 10, [2], n, 1, 10, recovery, left]
                ok = (
                    n < repo_max
                    if not recovery
                    else n + left + 1 < maximum
                    and ((tag == 7 and left > 0) or (tag == 8 and left == 0))
                )
                yield 61, [hdr, [[tag, 2, n, True, [], []]]], ok
    past = [first, second]
    fresh = [2, False, 10, 0, 4, 2]
    for batch, wanted in (
        ([closed], 1),
        ([fresh, closed], 2),
        ([closed, fresh], 2),
        ([closed, closed], None),
        ([fresh, fresh], None),
        ([changed(fresh, 2, 7)], None),
        ([third], None),
        ([changed(closed, 5, 2)], None),
        ([changed(closed, 3, 2)], None),
        ([changed(closed, 4, 999)], None),
    ):
        yield 63, [2, past, batch], wanted
    yield 63, [3, past + [closed], [changed(third, 2, 7)]], None
    yield 63, [3, past + [closed], [changed(closed, 0, 3)]], None
    yield 63, [cap - 1, past, []], 2
    yield 63, [cap, past, []], None
    yield 63, [2, past, [changed(fresh, 2, 10 + i) for i in range(32)]], 34
    yield 63, [2, past, [changed(fresh, 2, 10 + i) for i in range(33)]], None
    for v in (
        0,
        99,
        maximum - 60001,
        maximum - 60000,
        maximum - 2,
        maximum - 1,
        maximum,
        2**64 - 1,
    ):
        for base, fs in ((v, []), (1, [[v, None], [8, 3]]), (2, [[1, v], [4, None]])):
            peak = max([base] + [x for f in fs for x in f if x is not None])
            yield 64, [base, fs], peak + 1 if peak + 1 < maximum else None
        for now, base, times, ceilings in (
            (v, 3, [], []),
            (1, v, [3], []),
            (0, 4, [9, v], [7, 11]),
            (0, 4, [9], [7, v]),
        ):
            peak = max(now, base, *times, *ceilings)
            yield (
                65,
                [now, base, times, ceilings],
                [peak, peak + 60000] if peak + 60000 < maximum else None,
            )


def search_cases():
    for length in range(8):
        for xs in itertools.product((False, True), repeat=length):
            if not xs or not xs[0] or xs[-1]:
                result = None
            else:
                lo, hi = 0, length - 1
                while hi > lo + 1:
                    mid = (lo + hi) // 2
                    if xs[mid]:
                        lo = mid
                    else:
                        hi = mid
                result = lo
            yield 70, [xs], result
    for fresh, actual, remaining in itertools.product(range(5), range(5), (0, 1)):
        current = [4, 5 if remaining == 0 else 2, 0, 0, 3][actual]
        yield 71, [False, 0, fresh, actual, remaining], None
        yield 71, [True, 0, fresh, actual, remaining], ([current, 1, 0, 0, 0][fresh])
        yield 71, [True, 1, fresh, actual, remaining], current
    for enabled in (False, True):
        for mid in (False, True, None):
            yield (
                72,
                [[True, mid, False], [0, 2], 2, enabled],
                [
                    2 if mid else 1,
                    1 if mid is False else 2,
                    (2 if mid else 1) if enabled and mid is not None else None,
                ],
            )
        yield (
            72,
            [[True, False, True, True, False], [0, 2, 4], 2, enabled],
            [4, 4, 4 if enabled else None],
        )
        yield 72, [[True, False, None, True, False], [0, 2, 4], 2, enabled], [1, 4, None]
    for tips in ([1, 2], [0, 3], [0, 2, 1], [0, 1, 1, 2], [0], []):
        yield 72, [[True, True, False], tips, 2, True], None
    yield 72, [[True, None, False], [0, 2], 1, True], None


def wire_cases():
    # The outer transport uses only bytes, arrays, integers, bool and null.
    # These inner values exercise the separate wire subset, including maps.
    for value in (0, 23, 24, 255, 256, 65535, 65536, 2**32 - 1, 2**32, 2**64 - 1):
        for x in (value, -value - 1):
            yield 15, [encode(x)], True
    for raw in (
        b"\xf4",
        b"\xf5",
        b"\xf6",
        b"\x60",
        b"\x62\xc3\xa9",
        b"\x61\x00",
        b"\xa0",
        b"\xa2\x61b\x00\x62aa\xf6",
        b"\xa2\x18\x18\xf4\x20\xf5",
        b"\x82\x00\xa1\x61k\x82\x18\xff\x40",
        b"\xa1\x41\xff\xa0",
    ):
        yield 15, [raw], True
    for raw in (
        b"\x18\x01",
        b"\x19\x00\xff",
        b"\x58\x00",
        b"\x78\x00",
        b"\xb8\x00",
        b"\xff",
        b"\xa2\x62aa\x01\x61b\x02",
        b"\xa2\x20\xf5\x18\x18\xf4",
        b"\xa2\x61a\x01\x61a\x02",
        b"\xbf\x61a\x01\xff",
        b"\x9f\xff",
        b"\x81",
        b"\x62\xc0\xaf",
        b"\x63\xed\xa0\x80",
        b"\x64\xf4\x90\x80\x80",
        b"\x61\xff",
        b"\xa1\x00",
        b"\xa0\x00",
        b"\xc0\x00",
        b"\xf7",
        b"",
    ):
        yield 15, [raw], False
    for tag, domain in enumerate(
        (b"wvn-tree-v1", b"wvn-chunk-manifest-v1", b"wvn-ext-op-v1", b"wvn-blob-read-v1")
    ):
        for raw in (b"", b"\x80", b"\xa1\x61x\x01"):
            yield 16, [tag, raw], domain + b"\0" + raw
    # Authenticated selected representations. Multiple references to
    # the same chunk are legal, and all referenced Packs must be pinned.
    manifest = [1, 7, 11, 2, 128, False, True, [2, 3, 2], None]
    chunk = [2, 7, 12, 4, 4194304, False, True, [], 4]
    tail = [3, 7, 12, 4, 99, False, True, [], None]
    dictionary = [4, 7, 13, 5, 65536, True, True, [], None]
    whole = [5, 7, 14, 3, 262144, False, True, [], 4]
    rows = [manifest, chunk, tail, dictionary, whole]
    pins = [11, 12, 13, 14]
    for root, required in ((1, {11, 12, 13}), (5, {13, 14})):
        for mask in range(16):
            selected = [k for i, k in enumerate(pins) if mask & (1 << i)]
            yield 17, [7, root, rows, selected], required.issubset(selected)
    for root in (2, 3, 4, 6):
        yield 17, [7, root, rows, pins], False
    for i, j, v in (
        (0, 3, 1),
        (0, 3, 3),
        (0, 7, []),
        (0, 7, [1]),
        (0, 7, [5]),
        (1, 4, 4194305),
        (1, 7, [2]),
        (1, 8, 3),
        (1, 3, 2),
        (2, 6, False),
        (3, 8, 4),
        (3, 5, False),
        (3, 1, 8),
        (3, 4, 65537),
        (3, 7, [2]),
    ):
        yield 17, [7, 1, changed(rows, i, changed(rows[i], j, v)), pins], False
    for dict_id, accepted in ((4, True), (2, False), (1, False), (88, False)):
        with_dict = changed(manifest, 8, dict_id)
        yield 17, [7, 1, changed(rows, 0, with_dict), pins], accepted
        yield 17, [7, 1, changed(rows, 0, changed(with_dict, 5, True)), pins], False
    yield 17, [7, 1, changed(rows, 3, changed(dictionary, 4, 65535)), pins], True
    for kind in (1, 6):
        yield 17, [7, 5, changed(rows, 4, changed(whole, 3, kind)), pins], True
    yield 17, [7, 5, changed(rows, 4, changed(whole, 4, 262145)), pins], False
    for i in range(4):
        yield 17, [7, 1, rows[:i] + rows[i + 1 :], pins], False
    for raw in (
        b"file",
        b"a/b",
        b"a/.../b",
        b"space here",
        b".config",
        "ž/a".encode(),
        "📦".encode(),
        "é".encode(),
        b"x" * 255,
    ):
        yield 22, [[raw]], True
    for raw in (
        "e\u0301".encode(),
        b"x" * 256,
        b"",
        b"/",
        b"/a",
        b"a/",
        b".",
        b"..",
        b"a/../b",
        b"a/./b",
        b"a//b",
        b"\0",
        b"x/\x00",
        b"a\x00b",
        b"\xff",
        b"\xc0\xaf",
        b"\xed\xa0\x80",
        b"\xe2\x82",
    ):
        yield 22, [[raw]], False
    for paths, expect in (
        ([], True),
        ([b"a", b"ab"], True),
        ([b"a", b"a/b"], False),
        ([b"a", b"a-", b"a/b"], False),
        ([b"a/b", b"a/c"], True),
        ([b"a", b"a"], False),
        ([b"x", b"a"], False),
    ):
        yield 22, [paths], expect
    # Unicode 17 NFC, Hangul composition, canonical mark ordering and
    # per-directory simple folds (including the difference from full folding).
    for texts, ok in [
        (["src/A/x", "src/a/y"], False),
        (["a/A", "b/a"], True),
        (["SS", "ß"], True),
        (["ß", "ẞ"], False),
        (["Σ/", "ς"], False),
        (["Σ", "ς"], False),
        (["K", "K"], False),
        (["İ", "i"], True),
        (["ﬅ", "ﬆ"], False),
        (["à\u0315"], True),
        (["a\u0315\u0300"], False),
        (["ḋ\u0323"], False),
        (["ḍ\u0307"], True),
        (["한"], True),
        (["한"], False),
        (["각"], False),
        (["中\u0301"], True),
    ]:
        yield 22, [sorted(s.encode() for s in texts)], ok
    # At the cardinality limit, a late duplicate or a non-adjacent
    # ancestor still rejects the entire value.
    paths = [f"index/{i:05d}/leaf.txt".encode() for i in range(4096)]
    for keys, expect in ((paths, True), (paths[:-1] + [paths[-2]], False)):
        wire = lead(5, len(keys)) + b"".join(lead(3, len(p)) + p + b"\xf6" for p in keys)
        yield 15, [wire], expect
    yield 22, [paths], True
    yield 22, [paths[:-3] + [b"z", b"z-b", b"z/b"]], False
    use = [1, 2, 3, 4, 5, 6, 8, True, True, True, 5, [False, [4], []]]
    grant = [1, 2, 3, 4, 5, 7]
    yield 23, [use, grant, True], True
    yield 23, [use, grant, False], False
    for i in range(5):
        yield 23, [use, changed(grant, i, 77), True], False
    for i, v in (
        (5, 7),
        (6, 6),
        (7, False),
        (8, False),
        (9, False),
        (10, None),
        (10, 4),
        (11, [True, [], [4]]),
        (11, [False, [3], []]),
    ):
        yield 23, [changed(use, i, v), grant, True], False


def effect_cases():
    entry = [1, 2, 3, 7, 4]
    yield 73, [entry, entry, [entry, entry]], True
    yield 73, [None, entry, [entry]], False
    yield 73, [entry, entry, []], False
    for i in range(len(entry)):
        other = changed(entry, i, 8)
        yield 73, [other, entry, [entry]], False
        yield 73, [entry, other, [entry]], False
        yield 73, [other, other, [other, entry]], False
    max_id = changed(entry, 3, 2**63 - 1)
    yield 73, [max_id, max_id, [max_id]], False
    absent = [3, False, None, [None, True], False, None, [7], []]
    unknown = changed(absent, 3, [None, False])
    denied = [1, True, True]
    for state, local in itertools.product(range(4), range(6)):
        evidence = changed(absent, 0, local)
        yes = state == 0 and local >= 3
        yield 80, [state, evidence, denied], [2] if yes else None
        yield (
            80,
            [state, changed(unknown, 0, local), [3]],
            [1] if state in (0, 2) and local >= 3 else None,
        )
    for now, late in itertools.product([False, True], repeat=2):
        yield 80, [0, absent, [1, now, late]], [2] if now and late else None
    yield 80, [0, unknown, denied], None
    yield 80, [0, unknown, [2]], None
    yield 80, [0, changed(unknown, 4, True), [2]], [2]
    yield 80, [0, changed(unknown, 2, 19), [0, 19]], [3, 19]
    yield 80, [0, changed(unknown, 3, [19, False]), [0, 19]], [3, 19]
    yield 80, [0, changed(unknown, 3, [19, False]), [0, 20]], None
    for stopped, signed in itertools.product((3, 4, 5), (True, False)):
        yield (
            80,
            [0, [stopped, signed, None, None, False, None, [], []], denied],
            ([2] if stopped == 4 and signed else None),
        )
    for approvers, reason, revoked in itertools.product(
        ([], [7], [8], [7, 8]), [False, True], ([], [7])
    ):
        proof = changed(changed(absent, 5, [approvers, reason]), 7, revoked)
        yield 80, [1, proof, denied], [2] if approvers == [7] and reason and not revoked else None
    for terminal, tag in itertools.product((True, False), (0, 1, 2, 3, 255, 256)):
        yield 81, [terminal, tag], tag if tag <= 2 else None


def recovery_cases():
    maximum = 2**63 - 1
    a, b = [1, 0, 3, 5], [2, 1, 4, 6]
    for recorded in ([], [a], [b], [a, b], [a, a], [[1, 0, 3, 4]], [[1, 2, 3, 5]], [[1, 0, 4, 5]]):
        missing = [x for x in (a, b) if x not in recorded]
        for batch in ([], [a], [b], [a, b], [b, a], [b, b], [[1, 2, 3, 5]]):
            valid = (
                bool(batch) == bool(missing)
                and all(x in missing for x in batch)
                and len({x[0] for x in batch}) == len(batch)
            )
            for room in range(5):
                result = [[x[0] for x in missing], valid] if room > len(missing) + 1 else None
                yield 66, [maximum - room, [a, b], recorded, batch], result
    for size in (0, 1, 31, 32, 33, 4096):
        active = [[i, i % 3, i, i + 1] for i in range(size)]
        result = [list(range(size)), size <= 32]
        yield 66, [maximum - size - 2, active, [], active[:33]], result
    yield 66, [1, [a, a], [a], []], None
    yield 66, [1, [a, [1, 0, 3, 8]], [], [a]], None
    # The complete offer pairs each semantic operation with its
    # JournalFrame item. A stale count cannot override the verified set.
    for cursor in (4, maximum - 4, maximum - 3, maximum - 2):
        for recorded in ([], [a], [b], [a, b]):
            due = [op for op in (a, b) if op not in recorded]
            for pending in range(4):
                header = [9, cursor, 5, 6, [9], cursor, 5, 6, True, pending]
                for batch in ([], [a], [b], [a, b], [a, a], [[1, 0, 3, 4]]):
                    rows = [[[7, 9, cursor, True, [], [i]], op] for i, op in enumerate(batch)]
                    rows = rows or [[[8, 9, cursor, True, [], []], None]]
                    yes = (
                        pending == len(due)
                        and cursor + pending + 1 < maximum
                        and bool(due) == bool(batch)
                        and all(x in due for x in batch)
                        and len(set(tuple(x) for x in batch)) == len(batch)
                    )
                    yield 67, [9, header, [a, b], recorded, rows], yes
    header = [9, 3, 2, 1, [9], 3, 2, 1, True, 2]
    sync = [7, 9, 3, True, [1], [2]]
    for i, new in ((0, 8), (1, 8), (2, 2), (3, False)):
        yield 67, [9, header, [a, b], [], [[changed(sync, i, new), a]]], False
    for other in ([7, 9, 3, True, [2], [3]], [7, 9, 3, True, [], [1]], sync):
        yield 67, [9, header, [a, b], [], [[sync, a], [other, b]]], False
    yield 67, [9, header, [a, b], [], [[sync, None], [sync, b]]], False
    yield 67, [9, header, [a, b], [], []], False
    yield 67, [9, header, [a, b], [], [[sync, a]]], True
    yield 67, [9, changed(header, 8, False), [a, b], [], [[sync, a]]], False
    yield 67, [7, header, [a, b], [], [[sync, a]]], False


def pass_lifetime_cases():
    # Compare the permanent-veto control with LiveAttempt. The left
    # decision always uses the complete historical queue_attempt_ledger.
    key = [1, 4, 3, 7, 30]
    definition = [1, 11, 17, 10, True]
    rule = [definition, True, True, True, 1, 5, [1], [6]]
    receipt = [definition, True, 0, True, True, 1, 8, 1, True, 12, 13, 1, 6, 99, 31]

    def attempt(number, passed=False, check=11):
        return [key, 80, check, 17, number, passed]

    def cases():
        one, two = attempt(1), attempt(2)
        past, other = attempt(7, True), attempt(8, True, 12)
        for xs in (
            [],
            [one],
            [two, one],
            [past, one],
            [one, past],
            [two, past, one],
            [two, past, other, one],
            [two, other, one],
        ):
            for x in (attempt(1), attempt(7), attempt(3), attempt(3, True)):
                yield xs, x

    for (xs, x), retries, healthy, tip, now in itertools.product(
        cases(), range(3), (False, True), (79, 80), (104, 105)
    ):
        target = [key, 80, 11, 17, 81, 31, retries]
        snap = [31, 81, now, 12, 13, 1, [8], [], [definition]]
        eligible = now <= 104
        current = [r for r in xs if r[2] == 11]
        recent = list(itertools.takewhile(lambda r: not r[5], current))
        dup = any((r[2], r[4]) == (x[2], x[4]) for r in xs)

        def outcome(bucket):
            veto = eligible or any(r[5] for r in bucket)
            allow = not dup and tip == 80 and (x[5] or (healthy and not veto))
            rows = ([x] if allow else []) + xs
            return [[r[4] for r in rows], allow and not x[5] and len(bucket) >= retries]

        yield (
            134,
            [key, target, tip, healthy, rule, snap, [receipt], xs, x],
            [eligible, len(recent), outcome(current), outcome(recent)],
        )
    yield 134, [key, target, tip, True, rule, snap, [], [x, x], x], None
    yield 134, [key, target, tip, True, rule, changed(snap, 1, 79), [], [], x], None


def landing_cases():
    maximum = 2**63 - 1
    positions = [0, 1, 2, 31, 32, maximum - 3, maximum - 2, maximum - 1, maximum, 2**64 - 1]
    for head in positions:
        for index in positions:
            answer = index == head if index <= head < maximum and index < maximum - 1 else None
            yield 68, [index, head], answer
    maximum = 2**63 - 1
    for value in (
        0,
        1,
        9,
        10,
        11,
        99,
        100,
        999,
        1000,
        2**31,
        2**53 + 1,
        maximum - 1,
        maximum,
        2**64 - 1,
    ):
        printed = b"qadm_" + str(value).encode("ascii")
        valid = 1 <= value < maximum
        key = [1, 2, 3, value, 4]
        yield 73, [key, key, [key]], valid
        yield 74, [value], printed if valid else None
        yield 74, [printed], value if valid else None
    for bad in (
        b"",
        b"qadm_",
        b"qadm_01",
        b"qadm_-1",
        b"qadm_+1",
        b"qadm_ 1",
        b"QADM_1",
        b"qadm_1\0",
        b"qadm_1\n",
        b"qadm_\xff",
        b"qadm_1.0",
        b"qadm_" + b"9" * 20,
    ):
        yield 74, [bad], None
    assigned = [[1, 90, 1], [1, 60, 2], [1, 80, 3]]
    for size in (0, 1, 2, 3):
        lookup = {k: v for _, k, v in assigned[:size]}
        keys = [90, 60, 80, 10, 90]
        yield 77, [1, assigned[:size], keys], [size, [lookup.get(k) for k in keys]]
    for invalid in ([2, 70, 4], [1, 90, 4], [1, 70, 3], [1, 70, 5], [1, 70, 0], [1, 70, maximum]):
        yield 77, [1, assigned + [invalid], [70]], None
    hold = [1, 7, 3, 8, 10]
    for boot, now in itertools.product((False, True), (9, 10, 11)):
        for observed, result in (
            (None, [1]),
            ([5], [2, 3]),
            ([1, 7], [3]),
            ([2, 7], [4]),
            ([1, 8], [5]),
            ([2, 8], [5]),
            ([0], [5]),
            ([3], [6]),
            ([4], [6]),
        ):
            yield 78, [hold, boot, now, observed], result if boot or now >= 10 else [0]
    recheck = [11, 2, True]
    projected = [1, 3, [[[0], [1, 8]], [[0]], [[0]]]]
    for live in (None, changed(hold, 0, 2), changed(hold, 1, 8), changed(hold, 2, 4)):
        yield 75, [hold, live, projected, recheck], [0]
    yield 75, [hold, hold, projected, recheck], [6, [1, 7, 6, 11, 13]]
    yield 75, [hold, hold, projected, None], [1]
    for retry in ([11, 2, False], [7, 2, True], [maximum - 2, 2, True]):
        yield 75, [hold, hold, projected, retry], [5]
    for bad in (changed(projected, 0, 2), changed(projected, 1, 4)):
        yield 75, [hold, hold, bad, recheck], [2]
    for rows, result in (
        ([], 1),
        ([[]], 2),
        ([[[0]] * 33], 2),
        ([[[1, 7], [2, 7]]], 2),
        ([[[0]], [[1, 7]]], 2),
        ([[[1, 7]], [[3]]], 2),
        ([[[4]]], 2),
        ([[[0], [1, 7]]], 3),
        ([[[0], [2, 7]]], 4),
    ):
        yield 75, [hold, hold, [1, 3, rows], recheck], [result]
    for remaining in (8193, 8194, 8195):
        h = changed(hold, 2, maximum - remaining - 1)
        expected = [6, [1, 7, maximum - remaining, 11, 13]] if remaining > 8194 else [5]
        yield 75, [h, h, [1, h[2], [[[0]]]], recheck], expected

    entry = [1, 4, 3, 7, 30]
    target = [entry, 80, 11, 17, 81, 31, 1]
    first = [[entry, 80, 11, 17, 1], 1, 11, 81, 31, True]
    other = [[entry, 80, 11, 17, 2], 2, 11, 81, 31, True]
    rows = [first, other]
    logs = [[2, 20, True], [3, 30, False], [3, 31, False], [4, 40, False]]
    queue = [[3, 20, None], [4, 31, 3], [6, 20, None], [5, 40, 4], [7, 30, 3]]
    yield 79, [entry, target, rows, logs, queue], [[3, True], [4, False], [5, False], [7, False]]
    yield 79, [entry, target, rows, logs, queue[:1]], [[3, True]]
    yield 79, [None, target, rows, logs, queue], []
    yield 79, [entry, target, [], [], []], []
    yield 79, [entry, target, rows[:1], logs, queue], []
    yield 79, [changed(entry, 3, 8), target, rows, logs, queue], []
    for invalid in (
        [],
        queue[::-1],
        queue[1:],
        queue + queue[:1],
        [[3, 31, 3]],
        changed(queue, 1, [4, 31, None]),
        changed(queue, 2, [6, 20, 2]),
        changed(queue, 0, [3, 40, 4]),
    ):
        yield 79, [entry, target, rows, logs, invalid], None
    yield 79, [entry, target, rows, logs + [[8, 31, False]], queue], None
    yield 79, [entry, target, rows, logs[0:1], queue], None
    yield 76, [entry, target, rows], True
    yield 76, [entry, target, rows[::-1]], True
    yield 76, [entry, changed(target, 6, 0), [first]], True
    for reports in ([], [first], [other, other], rows + [other]):
        yield 76, [entry, target, reports], False
    for new in (None, changed(entry, 3, 8), changed(entry, 4, 31)):
        yield 76, [new, target, rows], False
    for index in range(len(entry)):
        stale = changed(entry, index, 99)
        yield 76, [entry, target, [first, changed(other, 0, changed(other[0], 0, stale))]], False
    for index in range(1, len(other[0])):
        yield 76, [entry, target, [first, changed(other, 0, changed(other[0], index, 99))]], False
    for index in range(1, len(other)):
        yield (
            76,
            [entry, target, [first, changed(other, index, False if index == 5 else 99)]],
            False,
        )


def refresh_cases():
    lifetime = 1_800_000
    max_sql = (1 << 63) - 1
    for created in (0, 100, max_sql - lifetime - 1, max_sql - lifetime):
        old = created + 900
        for now, delta, rows, fence in itertools.product(
            (created, old - 1, old),
            (899, 900, lifetime, lifetime + 1),
            ([], [old], [old, old], [old, old - 1]),
            (False, True),
        ):
            next_ = created + delta
            ok = (
                not fence
                and created <= now < old <= next_ <= created + lifetime < max_sql
                and all(t == old for t in rows)
            )
            yield 158, [created, now, old, next_, rows, fence], ok


def lease_cases():
    """Half-open lease intervals at the batch cut, including exact equality."""
    m = (1 << 63) - 1
    row = [3, 5, 7, 11, 13]
    tokens = (row[:3], [4, 5, 7], [3, 6, 7], [3, 5, 8])
    for gen, now, grant, lock, other, high, later in itertools.product(
        (2, 3, 4),
        (10, 11, 12, 13),
        (False, True),
        (False, True),
        tokens,
        (4, 5, m - 2, m - 1),
        (12, 13, 14, m - 1, m),
    ):
        same = gen == 3
        live = same and 11 <= now < 13
        open_ = grant and not lock
        beat = live and open_ and other == row[:3] and 13 <= later < m
        new = (
            open_
            and (gen > 3 or (same and now >= 13 and high >= 5))
            and now < later < m
            and high + 1 < m
        )
        yield (
            166,
            [[gen, now, grant, lock], row, other, high, later],
            [
                live,
                [*row[:4], later] if beat else None,
                [gen, high + 1, other[2], now, later] if new else None,
            ],
        )


SINGLE_LOG = range(203, 296)


def check_operations(covered):
    """Only requests expecting a typed result count, including null decisions."""
    active = {op for op in covered if op >= SINGLE_LOG.start}
    missing = set(SINGLE_LOG) - active
    extra = active - set(SINGLE_LOG)
    if missing or extra:
        raise RuntimeError(
            f"Oracle single-log operations differ. Missing {sorted(missing)}, unexpected {sorted(extra)}"
        )


def vectors(covered=None):
    groups = (
        pack_cases,
        path_cases,
        check_cases,
        approval_cases,
        policy_cases,
        journal_cases,
        search_cases,
        wire_cases,
        effect_cases,
        recovery_cases,
        landing_cases,
        pass_lifetime_cases,
        protocol_vectors.cases,
        pack_vectors.cases,
        projection_vectors.cases,
        wave3_vectors.cases,
        zstd_vectors.cases,
        fastcdc_vectors.cases,
        refresh_cases,
        lease_cases,
        backup_vectors.cases,
        trace_vectors.cases,
        tree_vectors.cases,
        lock_vectors.cases,
        scope_vectors.cases,
        history_vectors.cases,
        promotion_vectors.cases,
        catalog_vectors.cases,
        chunk_vectors.cases,
        deploy_vectors.cases,
        git_vectors.cases,
        release_vectors.cases,
        policy_vectors.cases,
        core_vectors.cases,
        decision_vectors.cases,
    )
    for group in groups:
        source = group.__module__.rsplit(".", 1)[-1]
        for i, (op, args, expected) in enumerate(group()):
            if covered is not None:
                covered.add(op)
            yield (
                f"{source}.{group.__name__}[{i}] op={op}",
                encode([1, op, *args]),
                encode([1, 0, expected]),
            )
    for raw in (
        b"",
        b"\x18\x01",
        b"\x9f\xff",
        b"\x00\x00",
        b"\x82\x01",
        b"\x81" * 16 + b"\x00",
        b"\x99\x10\x01",
        b"\x5b" + b"\xff" * 8,
        b"\x61x",
        b"\x81\x18\x00",
        b"\xfa\0\0\0\0",
        b"\x9a\xff\xff\xff\xff",
        b"\xf7",
    ):
        yield "invalid CBOR", raw, encode([1, 1])
    # No selector takes zero arguments. Include unassigned numbers between
    # domains, the first number above the current table and the u64 bound.
    for op in (*range(SINGLE_LOG.stop + 1), (1 << 64) - 1):
        yield f"missing arguments or unassigned op={op}", encode([1, op]), encode([1, 2])
    for key in (
        [33, 1],
        [34, 0],
        [34, 0, False],
        [35],
        [35, None],
        [36, b""],
        [37, False, 1, 2],
        [37, None, 1],
        [38, 2, None],
        [39],
    ):
        yield "invalid footprint op=90", encode([1, 90, [[[key], []]]]), encode([1, 2])
    for bad in (
        [1, 137, 22, b""],
        [1, 139, b"", 0, True],
        [1, 140, b"", b""],
        [1, 142, True],
        [1, 143, 1, b"", False],
        [1, 144, b"", b"", b"", 0],
        [1, 145, b"ds", [], [], [[b"", b""]]],
        [1, 146, b""],
        [1, 148, True],
        [1, 149, 1],
        [1, 150, 7, 0, b""],
        [1, 152, 256],
        [1, 153, True],
        [1, 154, 4, 0],
        [1, 156, True],
        [1, 157, 8],
        [1, 158, 0, 0, 1, 1, [], 0],
        [1, 131, 0, [], 0, []],
        [1, 131, 99, [], 0, []],
        [1, 132, 0, [], 0, []],
        [1, 132, 0, [], True, [1]],
        [1, 133, 0, [True]],
        [1, 133, 99, []],
        [1, 68, 0, False],
        [1, 68, -1, 2],
        [1, 67, 2, [], [], [], []],
        [1, 66, 2, [[1, 5, 7, 0]], [], []],
        [1, 77, 1, [[1, 2]], []],
        [1, 74, []],
        [1, 75, [], [], [], []],
        [1, 76, [], [], []],
        [1, 79, None, [], [], [], []],
        [1, 78, [], False, 2, None],
        [1, 80, 4, [], []],
        [1, 17, 7, 1, [[1]], []],
        [1, 16, 19, b""],
        [1, 82, []],
        [1, 83, 1],
        [1, 84, b"", b"", 0],
        [1, 85, 1],
        [1, 86, None],
        [1, 87, False],
        [1, 88, b"", 0, True, False, 3, True, True],
        [1, 89, 15],
        [1, 90, [[[[]], []]]],
        [1, 90, [[[], []]] * 33],
        [1, 91, [], 0, [], [1]],
        [1, 92, [[1]], 1, 1, 1],
        [1, 93, True, [False, True, 9, 20], [], None, [], 1, []],
        [1, 94, [True, True, 0, 20], [1, 5, 0, 99, 100], 100],
        [1, 95, False],
        [1, 96, False, True, 1],
        [1, 97, 18, []],
        [1, 98, [], [], 1, False, False, [], [], [], []],
        [1, 22, [1]],
        [1, 23, [], [], False],
        [1, 73, [], [], []],
        [2, 60, 2, 0],
        [1, 70, [1, True]],
        [1, 100, b"", None],
        [1, 102, False],
        [1, 104, 7],
        [1, 105, None, 2],
        [1, 107, 0, 0],
        [1, 108, None],
        [1, 60, 0, -1],
        [1, 71, True, 2, 0, 6, 0],
        [1, 13, bytes(31), b""],
        [1, 72, [None], [], 1, 1],
        [1, 62, 1, [[0, False, 8, 1, 7, 1]]],
        [1, 62, 1, [[0, False, 8, 5, 7, 0]]],
    ):
        yield f"invalid schema op={bad[1]}", encode(bad), encode([1, 2])


@cache
def summary():
    count = sum(1 for _ in vectors()) + interop.ORACLE_CASES
    return (f"PASS oracle  {count} CBOR decisions and rejections, 3 stream errors, "
            f"7 kernels with {interop.ORACLE_CASES} single-log interop cases, "
            f"{len(SINGLE_LOG)} single-log operations exercised")


def compare(command, directory, env, fixtures):
    requests = b"".join(frame(raw) for _, raw, _ in fixtures)
    proc = subprocess.run(
        command, cwd=directory, env=env, input=requests, capture_output=True, timeout=180
    )
    if proc.returncode:
        raise RuntimeError(
            f"Oracle exited {proc.returncode} after {len(proc.stdout)} bytes\n"
            f"{proc.stderr.decode(errors='replace')}"
        )
    pos = 0
    for label, raw, expected in fixtures:
        want = frame(expected)
        actual = proc.stdout[pos : pos + len(want)]
        if actual != want:
            raise RuntimeError(
                f"Oracle mismatch {label} input {raw[:100].hex()} "
                f"expected {want[:100].hex()} ({len(want)} bytes) "
                f"received {actual[:100].hex()} ({len(actual)} bytes)"
            )
        pos += len(want)
    if len(proc.stdout) != pos:
        raise RuntimeError("Unexpected trailing oracle output")


def verify(command, directory, env, extra=()):
    _, history, dynamic = interop.prepared()
    covered = set(dynamic)
    fixtures = [*vectors(covered), *history, *extra]
    check_operations(covered)
    compare(command, directory, env, fixtures)
    for invalid in (b"\x00", frame(b"\xf6")[:-1], struct.pack(">I", 1048577)):
        bad = subprocess.run(
            command, cwd=directory, env=env, input=invalid, capture_output=True, timeout=30
        )
        if bad.returncode == 0 or bad.stdout:
            raise RuntimeError("Oracle accepted a partial or oversized frame")
    print(summary(), flush=True)
