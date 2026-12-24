"""Independent, bounded single-log decisions, including malformed wire cases.

Structural examples use opaque bytes. log_interop separately supplies authentic
samples from the five signed histories. Never conflate the two.
"""

import itertools
from . import core_wire as w
from .fastcdc_vectors import GEAR, VALUES
from .wire import encode, require

D = [1, b"d" * 32]
VK = [1, b"k" * 2592]
SIG = [1, b"s" * 4627]
UID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
META = ["key", "r", D, D, 1, 1, 1200, 1, 63, 1073]
DIRECT = [0, [D, SIG]]
ARGS = ["root", "root", "idem", D, DIRECT]
REFERENCE = ["r", "old", 2, 1, D]
ORIGIN = ["r", 0, "q:test", 1, "runner", D, D, 1]
CLAIMS = [
    1,
    b"0" * 16,
    [],
    D,
    None,
    "actor",
    0,
    "root",
    None,
    "thread",
    [D],
    1,
    1,
    1000,
]
APPROVAL = [
    encode([1, "r", "c", "main", D, D, None, "a", "root", 0, "thread", 2]),
    [0, D],
    SIG,
]
TARGET = ["r", "main", "c", 1, D, D, "q:test", D, D, None, 1]


def command(tag, items):
    return [encode([1, 1, "root", "idem", 1, 1000, [tag, items]]), D, SIG]


def issue(repo="r", name="release", v=1, actor="a", idem="key", digest=D):
    return [repo, 19, [0, [name, v, actor, actor, idem, digest, DIRECT]]]


def effect(repo="r", idem="effect"):
    return [
        repo,
        19,
        [1, [[repo, None, 2, "ddl/table"], D, UID, None, "a", "a", idem, D, DIRECT]],
    ]


def entries():
    yield [None, 0, ["root", 0, D, VK, "issuer", D, VK, "node", D, VK]]
    yield [None, 1, [2, "new", "upgrade"]]
    for i, body in enumerate(
        (
            ["r", 1, bytes(32)],
            ["a", 0, "a", [D, VK]],
            [[0, "a"], [D, VK], D],
            [0, ["issuer", D, VK]],
            ["runner", D, VK, "linux", 1],
            [0, [True, "r", "a", 2]],
            [[3, b"0" * 16], "reason"],
        ),
        2,
    ):
        yield ["r" if i in (2, 7) else None, i, [command(i, body)]]
    for subject in range(1, 4):
        yield [None, 4, [command(4, [[subject, "owner"], [D, VK], None])]]
    yield [None, 5, [command(5, [1, ["node", D, VK]])]]
    yield [None, 7, [command(7, [0, [False, None, "a", 0]])]]
    yield ["r", 7, [command(7, [1, [True, "r", "runner"]])]]
    yield ["r", 7, [command(7, [2, ["r", "next"]])]]
    for target in [[0, D], [1, "p"], [2, ["runner", True]], [4, "iss"], [5, "node"]]:
        yield [None, 8, [command(8, [target, "reason"])]]
    yield [None, 9, [1, D, D, D, 99, []]]
    yield [None, 9, [1, D, D, D, 99, [command(9, [1, "downtime"])]]]
    yield ["r", 10, ["c", D, D, D, [], [D], 1, [META], *ARGS]]
    yield ["r", 11, ["c", 0, *ARGS]]
    yield ["r", 12, [APPROVAL, "idem", D]]
    yield ["r", 13, [ORIGIN, [D, D, D, D, D, True, 0, TARGET, None, None]]]
    yield ["r", 14, [D, ORIGIN, 1, None, TARGET, [META]]]
    yield [
        "r",
        15,
        ["q:test", D, "linux", 1, D, D, D, D, D, D, "diagnostic", [META], *ARGS],
    ]
    for action in (
        [0, [1, "main", "c", D, None, None]],
        [0, [2, "side", "child", D, "c", [UID, bytes(32), 16, D]]],
        [1, ["main", "c"]],
        [2, ["main", "c", 1, [0, [D]]]],
        [2, ["main", "c", 1, [1, ["q:test", D, D, None, [D]]]]],
    ):
        yield ["r", 16, [action, *ARGS]]
    item = ["c", APPROVAL, D, None, D, None, D, 5, True]
    yield [
        "r",
        17,
        [
            UID,
            ["r", "main", None, None, D, [item], [], [], [], [META], None, None],
            *ARGS,
        ],
    ]
    release = [
        1,
        "r",
        UID,
        "ios",
        D,
        D,
        D,
        D,
        D,
        {},
        ["a", 0, "a", None, None, "thread", None, None],
        {},
        [],
    ]
    yield ["r", 18, [0, [release, [META], *ARGS]]]
    yield ["r", 18, [1, [UID, 1, [D]]]]
    yield ["r", 18, [1, [UID, 1, []]]]
    yield ["r", 18, [1, [UID, 2, [D]]]]
    yield issue()
    yield effect()
    body = [[D], [META], [REFERENCE], 0]
    yield ["r", 20, [*body, [command(20, ["r", *body])]]]
    yield [
        "r",
        21,
        [
            "sys.task",
            1,
            "task",
            encode([]),
            [META],
            [],
            "idem",
            [[[encode(CLAIMS), SIG]], [[[None], []]], SIG],
        ],
    ]
    yield [None, 21, ["sys.packs", 1, "event/a", b"", [], [], "idem", None]]


def header(n):
    return [1, 1, D, 1, "node", 1000, n, D]


def frame(entries, count=None):
    return [encode(header(len(entries) if count is None else count)), D, SIG, entries]


def type_changes(x):
    """Replace one scalar anywhere in the record. Keep the enclosing CBOR
    valid. In particular False and zero have distinct wire types.
    """
    if type(x) is bool:
        yield int(x)
    elif type(x) is int:
        yield bool(x)
        yield (1 << 64) - 1
    elif isinstance(x, list):
        for i, value in enumerate(x):
            for other in type_changes(value):
                yield [*x[:i], other, *x[i+1:]]


def strict_fields():
    def compare(item, expected):
        raw = encode(item)
        require(w.entry(w.canonical(raw)) == (expected is not None), "strict entry field")
        return 204, [raw], expected

    tags = set()
    for entry in entries():
        scope, tag, body = entry
        tags.add(tag)
        for changed in type_changes(entry):
            yield compare(changed, None)
        if 2 <= tag <= 8:
            msg, key, signature = body[0]
            for change in type_changes(w.canonical(msg)):
                yield compare([scope, tag, [[encode(change), key, signature]]], None)
    require(tags == set(range(22)), "all entry families")
    for unit in ("x", "é", "界", "🌐"):
        for limit in (512, 1024):
            for n in (0, 1, limit - 1, limit, limit + 1):
                whole, spare = divmod(n, len(unit.encode()))
                text = unit * whole + "a" * spare
                if limit == 512:
                    value = [None, 1, [1, "node", text]]
                else:
                    value = [None, 8, [command(8, [[1, "root"], text])]]
                yield compare(value, value[1] if 1 <= n <= limit else None)
    for size, count in itertools.product((0, 31, 32, 33), (1, 2, 16, 17)):
        binding = [UID, bytes(size), count, D]
        item = ["r", 16, [[0, [1, "main", "c", D, None, binding]], *ARGS]]
        yield compare(item, 16 if size == 32 and 2 <= count <= 16 else None)
    for n in (0, 1, w.M - 1, w.M, w.M + 1):
        action = [2, ["main", "c", n, [0, [D]]]]
        yield compare(["r", 16, [action, *ARGS]], 16 if 1 <= n < w.M else None)


def schema_cases():
    yield from strict_fields()
    for x in (
        0,
        1,
        23,
        24,
        65535,
        w.M - 1,
        w.M,
        (1 << 64) - 1,
        None,
        False,
        True,
        "ä",
        b"",
        [],
        {},
    ):
        yield 203, [0, encode(x)], True
    for raw in (
        encode(-1),
        encode("a\u0308"),
        b"\x18\x01",
        b"\xa2\x00\x01\x00\x01",
        b"\xff",
        b"\x81" * 32 + b"\x01",
        encode(1) + encode(2),
    ):
        yield 203, [0, raw], False
    yield 203, [0, b"\x81" * 31 + b"\x01"], True
    for tag, sizes in enumerate((w.DIGEST_SIZES, w.PUBLIC_SIZES, w.SIGNATURE_SIZES), 1):
        for alg, size in sizes.items():
            for n in (size - 1, size, size + 1):
                yield 203, [tag, encode([alg, bytes(n)])], n == size
        yield 203, [tag, encode([0, bytes(32)])], False
    for a, b in itertools.product((1, 2), repeat=2):
        yield (
            215,
            [
                encode([a, bytes(w.PUBLIC_SIZES[a])]),
                encode([b, bytes(w.SIGNATURE_SIZES[b])]),
            ],
            a == b,
        )
    yield 203, [4, encode(CLAIMS)], True
    yield 203, [5, encode([encode(CLAIMS), SIG])], True
    yield 203, [12, encode(TARGET)], True
    for i in range(len(TARGET)):
        yield 203, [12, encode(TARGET[:i] + TARGET[i + 1 :])], False
    for i, field in (
        (0, 2),
        (1, bytes(48)),
        (2, bytes(14)),
        (6, 2),
        (10, []),
        (10, ["r"]),
        (10, [D, D]),
        (4, D),
        (11, 2048),
        (12, [None, "a"]),
        (13, w.M),
    ):
        x = CLAIMS.copy()
        x[i] = field
        yield 203, [4, encode(x)], False
    for n in (0, 1, 8, 9):
        x = CLAIMS.copy()
        x[2] = [bytes([k]) * 16 for k in range(n)]
        yield 203, [4, encode(x)], n <= 8
    for item in entries():
        scope, tag, body = item
        require(w.entry(w.canonical(encode(item))), f"wire fixture tag {tag}")
        yield 204, [encode(item)], tag
        for bad in (
            [scope, tag, body + [None]],
            [scope, tag, body[:-1]],
            [scope, tag + 22, body],
            [scope, tag, body, None],
        ):
            yield 204, [encode(bad)], None
    # A pending dispatch can be the last entry in a filtered journal.
    # Its optional QueueTarget is already subject to disclosure checks.
    for owner in (None, "r", "other"):
        q = None if owner is None else [owner, *TARGET[1:]]
        for tag in [13, 14]:
            b = (
                [ORIGIN, [D, D, D, D, D, True, 0, q, None, None]]
                if tag == 13
                else [D, ORIGIN, 1, None, q, []]
            )
            e = ["r", tag, b]
            ok = owner != "other"
            require(w.entry(e) == ok, "QueueTarget owner")
            yield 204, [encode(e)], tag if ok else None
    for n in (0, 1, 2, 63, 64, 65):
        payload = [issue()] * n
        yield 205, [encode(frame(payload))], [19] * n if 1 <= n <= 64 else None
        yield 205, [encode(frame(payload, n + 1))], None
    for n in [0, 1, w.M - 3, w.M - 2, w.M - 1]:
        for c in [0, w.M - 100000001, w.M - 100000000, w.M - 60001]:
            h = [1, n, None if n == 0 else D, 1, "node", c, 1, D]
            f = [encode(h), D, SIG, [issue()]]
            yield 205, [encode(f)], [19] if w.shape(f) else None
    for item in entries():
        if item[1] in (0, 1, 20):
            yield 205, [encode(frame([item, issue()]))], None


def log_cases():
    for ord_, prev, ep, start, now, tags, claim in (
        (0, None, 1, 0, 0, [0], None),
        (1, None, 1, 0, 0, [0], None),
        (1, b"x", 1, 0, 0, [0], None),
        (1, b"x", 1, 0, 0, [11, 20], None),
        (1, b"x", 1, 0, 0, [21] * 64, None),
        (1, b"x", 1, 0, 0, [21] * 65, None),
        (1, b"x", 1, 0, 0, [22], None),
        (1, b"x", 1, 0, 0, [], None),
        (1, b"x", 1, 0, 0, [19], None),
        (1, b"x", 2, 0, 10000, [1], 2),
        (1, b"x", 2, 0, 3600000, [1], 2),
        (1, b"x", 2, 0, 3600001, [1], 2),
        (1, b"x", 1, 0, 86400001, [9], None),
        (1, b"x", 2, 0, 10000, [1], 1),
        (1, b"x", 2, 0, 9999, [1], 2),
        (1, b"x", 2, 0, 10000, [19], 2),
        (1, b"x", 1, 1, 0, [19], None),
        (1, b"x", 1, 0, 86400000, [19], None),
        (1, b"x", 1, 0, 86400001, [19], None),
        (1, b"x", 1, w.M - 100010001, w.M - 100000001, [19], None),
        (1, b"x", 1, w.M - 100010000, w.M - 100000001, [19], None),
        (1, b"x", 1, 0, w.M - 100000000, [19], None),
        (1, b"x", 1, 0, w.M - 100000001, [19], None),
    ):
        before = [0, 0, start, None] if ord_ == 0 else [1, 1, start, b"x"]
        ok = (
            prev == before[-1]
            and 1 <= len(tags) <= 64
            and all(t < 22 and (t not in (0, 1, 20) or len(tags) == 1) for t in tags)
            and start <= now < w.M - 100000000
            and (
                ord_ == 0
                or (now - start <= 86400000 or tags == [9])
                and start < w.M - 100010000
            )
        )
        if ord_ == 0:
            ok &= tags == [0] and ep == 1 and claim is None
        elif tags == [1]:
            ok &= ep == claim == 2 and 10000 <= now - start <= 3600000
        else:
            ok &= ep == 1 and claim is None and 0 not in tags and 1 not in tags
        yield 206, [before, [ord_, prev, ep, now, tags, claim, b"y"]], ok
    for stamp, now, halt, tip, ep, floor in itertools.product(
        (1, 2),
        (0, 1, 2, 3, 10001, 10002, 10003),
        (False, True),
        (1, 3),
        (1, 2),
        (0, 1, 3),
    ):
        fresh = not halt and stamp <= now < stamp + 10000 and floor <= 1
        yield (
            207,
            [stamp, 1, 1, halt, now, floor, tip, ep],
            [fresh, fresh and tip == 1 and ep == 1],
        )
    for x, y, now in itertools.product(
        (0, 1, w.M - 2, w.M - 1, w.M),
        (0, 1, w.M - 1, w.M),
        (
            9999,
            10000,
            3600000,
            3600001,
            86400000,
            86400001,
            w.M - 100000001,
            w.M - 100000000,
        ),
    ):
        yield (
            208,
            [x, y, 1, 0, 2, now],
            [
                x + y if x + y < w.M else None,
                x + 1 if x + 1 < w.M else None,
                now < w.M - 100000000,
                10000 <= now <= 3600000,
            ],
        )
    for frames, result in (
        ([], [0, 0, []]),
        ([[issue(), effect()]], [1, 1, [1]]),
        ([[issue()], [effect(), issue(v=2, idem="second")]], [2, 1, [1, 2]]),
        ([[issue()], [issue()]], None),
        ([[issue(), effect(idem="key")]], None),
        ([[issue(), issue("s", idem="second")]], [1, 0, [1]]),
        ([[issue(), issue("s")]], [1, 0, [1]]),
        ([[issue(), issue(name="q")]], None),
        ([[issue()], [effect(repo="s", idem="key")]], [1, 1, [1]]),
        ([[issue(v=0)]], None),
        ([[issue(v=2)]], None),
        ([[issue(v=w.M)]], None),
        ([[issue(name="../bad//name")]], None),
        ([[issue(digest=[1, b""])]], None),
        ([[issue(digest=[2, bytes(48)])]], [1, 0, [1]]),
        ([[issue(digest=[3, bytes(64)])]], [1, 0, [1]]),
    ):
        yield 209, [b"r", b"release", [[encode(x) for x in f] for f in frames]], result
    for t, b, x in itertools.product(
        (0, 1799999, 1800000, 86400000, 86400001, w.M), (67108863, 67108864), (99, 100)
    ):
        yield (
            214,
            [0, 1800000, 0, t, x, b],
            [t < 1800000, 86400000 < t < w.M, x >= 100 and b >= 67108864],
        )


def pack_cases():
    for kind, flag in itertools.product(range(18), (0, 1, 2, 3, 4)):
        cat = 2 if kind in (3, 4, 5) else 1
        raw = bytes((1, flag, kind)) + bytes(4)
        yield (
            211,
            [cat, 1, kind, 4, raw],
            [0, 0, 4] if 1 <= kind <= 16 and flag == 0 else None,
        )
    for alg, width in w.DIGEST_SIZES.items():
        for flag, fcs, n in (
            (0, b"\x58", 88),
            (1, b"\0\0", 256),
            (2, b"\0\x01\x01\0", 65792),
            (3, b"\x58" + bytes(7), 88),
        ):
            zstd = (
                bytes.fromhex("28b52ffd") + bytes([32 + flag * 64]) + fcs + b"\x01\0\0"
            )
            for mode in (1, 3):
                size = width if mode == 3 else 0
                raw = bytes([1, mode, 1]) + bytes(size) + zstd
                yield (
                    211,
                    [1, alg, 1, n, raw],
                    [mode, size, len(zstd)] if flag < 3 else None,
                )
                yield 211, [1, alg, 1, n + 1, raw], None
    for size in (262144, 262145, 4194304):
        manifest = encode([1, D, size, [[D, size]]])
        yield 213, [manifest], size > 262144
    for now in (262142, 262143, 1048574, 1048575, 4194302, 4194303):
        for desired in (0, 1 << 16, 1 << 51, 1 << 50, 1 << 53):
            fp = ((desired + (VALUES[0] & 1) - VALUES[0]) & ((1 << 64) - 1)) // 2
            value = (2 * fp + VALUES[0]) & ((1 << 64) - 1)
            n = now + 1
            cut = (
                n == 4194304
                or n >= 262144
                and value & (0x003FD90F03530000 if n < 1048576 else 0x0007D90F03530000)
                == 0
            )
            yield (
                212,
                [GEAR, now, fp, b"\x00"],
                [0, 0, [n], [n]] if cut else [n, value, [], [n]],
            )


def epoch_cases():
    # Project structural examples only. Keep the singleton boundary and
    # distinguish a physical activation from pinning an existing Pack.
    for e in entries():
        changed = e[1] in (10, 14, 20) or (e[1] == 21 and e[0] is not None)
        raw = encode(frame([e]))
        yield 285, [6, [raw], [6]], [6 + int(changed), [changed], not changed]
        yield 285, [w.M - 1, [raw], []], None if changed else [w.M - 1, [False], True]
    reg = ["r", 14, [D, ORIGIN, 1, None, TARGET, []]]
    module = ["r", 21, ["sys.packs", 1, "catalog", b"", [], [REFERENCE], "idem", None]]
    a = encode(frame([reg]))
    b = encode(frame([module, reg]))
    mixed = encode(frame([module, ["r", 14, [D, ORIGIN, 1, None, TARGET, [META]]]]))
    yield 285, [2, [a, b, mixed], [4]], [4, [False, True, True], True]
    yield 285, [2, [a, b, mixed], [4, 2]], [4, [False, True, True], False]
    yield 285, [2, [a, b, mixed], [5]], None
    yield 285, [w.M - 2, [b, mixed], []], None
    yield 285, [w.M, [], []], None
    yield 285, [1, [a[:-1]], []], None
    yield 285, [0, [], []], [0, [], True]


def cases():
    yield from epoch_cases()
    yield from schema_cases()
    yield from log_cases()
    yield from pack_cases()
