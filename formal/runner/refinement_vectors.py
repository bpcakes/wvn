"""Independent executable checks that join multiple Ring 0 clauses."""

import hashlib

from .wire import encode


def tree_census():
    # Build child-before-parent Trees. The independent census uses Python
    # integers to count occurrences. Supplying real hashes lets Lean check
    # the exact preimages without a library dependency on either side.
    nodes, hashes = [], []
    weights, last = {}, []

    def node(entries, flags=(False, False), alg=2):
        raw = encode([1, *flags, entries])
        msg = b"wvn-tree-v1\0" + raw
        digest = (hashlib.sha384 if alg == 2 else hashlib.sha512)(msg).digest()
        count, mass = 1, 32
        for label, (kind, value) in entries:
            w = len(label.encode())
            if kind == 2:
                children, total = weights[value[0][1]]
                mass += total + children * (w + 1) + w - 1
                count += children
            else:
                inline = {
                    0: 80,
                    1: 32 + len(value[0]) if kind == 1 else 0,
                    3: 64,
                    4: len(encode(value)),
                }[kind]
                mass += 2 * w + inline
                count += 1
        weights[digest] = (count, mass)
        last.append(mass)
        nodes.append([alg, raw])
        hashes.append([alg, msg, digest])
        return [alg, digest]

    def case(want=None):
        if want is not None:
            want = [*want, last[-1]] if last[-1] <= 268435456 else None
        return 252, [nodes[:], hashes[:]], want

    def reset():
        nodes.clear()
        hashes.clear()

    def directory(ref, flags=(False, False)):
        return [2, [ref, *flags]]

    def link(name):
        return [name, [1, [b"target"]]]

    yield case()
    child = node([link("f")])
    yield case([1, 1, 1])
    for level in range(1, 21):
        child = node(
            [[name, directory(child)] for name in ("a", "b")], alg=2 + level % 2
        )
        yield case(
            [2**level, 2 ** (level + 1) - 1, level * 2 + 1] if level < 20 else None
        )
    # Three leaves on each path exceed the file limit before the directory one.
    reset()
    child = node([link(n) for n in "abc"])
    for level in range(1, 20):
        child = node([[name, directory(child)] for name in ("a", "b")])
        if level >= 18:
            yield case(
                [3 * 2**level, 2 ** (level + 1) - 1, level * 2 + 1]
                if level == 18
                else None
            )
    # One physical subtree expands to 65,793 charged directories.
    for width in (145, 146, 147, 148):
        reset()
        child = node([[f"i{i:02}", [1, [b"x" * 48]]] for i in range(16)])
        inner = node(
            [[f"{i:02x}" + "s" * (width - 2), directory(child)] for i in range(256)]
        )
        node([[f"{i:02x}", directory(inner)] for i in range(256)])
        if last[-1] != 1024 + 65536 * (18 * width + 1443) + 32 * 65793:
            raise RuntimeError("Directory charge boundary changed")
        yield case([1048576, 65793, width + 7])
    reset()
    node([link("ss"), link("ß")])
    yield case([2, 1, 2])
    reset()
    node([link("ß"), link("ẞ")])
    yield case()
    reset()
    # 2^20 exact leaves using only five Tree records.
    for width in (15, 16, 17):
        reset()
        child = node([link(f"x{i:02}") for i in range(width)])
        for _ in range(4):
            child = node([[f"dir{i:02}", directory(child)] for i in range(16)])
        yield case(
            [width * 65536, sum(16**i for i in range(5)), 27] if width <= 16 else None
        )
    for end in (254, 255, 256):
        reset()
        child = node([link("z" * end)])
        for _ in range(15):
            child = node([["a" * 255, directory(child)]])
        yield case([1, 16, 15 * 256 + end] if end < 256 else None)
    # Equal-sized names in bytes and codepoints can differ. The length
    # of each ancestor separator is included in the resolved total.
    for end in (254, 255):
        reset()
        child = node([link("x" * end)])
        for _ in range(15):
            child = node([["a" * 255, directory(child)]])
        node([["é", directory(child)]])
        yield case()
    for end in (252, 253, 254):
        reset()
        child = node([link("a" * end)])
        for _ in range(15):
            child = node([["a" * 255, directory(child)]])
        node([["é", directory(child)]])
        yield case([1, 17, 3843 + end] if end <= 253 else None)
    for names in (
        ["x", "X"],
        ["A", "a"],
        ["a", "a"],
        ["b", "a"],
        ["."],
        [".."],
        ["a/b"],
        ["e\u0301"],
        ["\0"],
    ):
        reset()
        node([link(n) for n in names])
        yield case()
    for flags in ((False, False), (True, False), (False, True), (True, True)):
        reset()
        child = node([["s", [3, [[0, b"x" * 20]]]]], (False, True))
        node([["a", directory(child, flags)]], flags)
        yield case([1, 2, 3] if flags == (False, True) else None)
    yield 252, [nodes[::-1], hashes], None
    reset()
    child = node([])
    yield case([0, 1, 0])
    node([["é", directory(child)]])
    yield case()
    yield 252, [nodes[::-1], hashes], None
    yield 252, [nodes + nodes, hashes], None
    yield 252, [nodes, hashes[1:]], None
    yield 252, [nodes, hashes + [[*hashes[0][:2], b"!" * 48]]], None


def bonsai():
    from .core_vectors import D, META, UID, CLAIMS, SIG
    from . import core_wire as w

    def case(base, edits, final, yes=True, allow=(None,), deny=()):
        return 253, [encode([list(allow), list(deny), base, edits, final])], yes

    link = [1, [b"target"]]
    symlink = [1, [b"target", None]]
    delete = [4, []]
    add = [0, [D, D, False, False, 8]]
    git = [[0, b"g" * 20]]
    sides = [
        [link, ["c", D, 1, "call"]],
        [link, ["c", D, 1, "call"]],
        [link, ["d", D, 2, "call"]],
    ]
    conflict = [None, sides]
    for kind, body, shape in (
        (0, [*add[1], None, D], add),
        (1, symlink[1], link),
        (2, git, [3, git]),
        (3, conflict, [4, conflict]),
    ):
        for path in ("a/b", "aa", "δ/é", "x"):
            edits = {path: [kind, body]}
            yield case({}, edits, {path: shape})
            yield case({}, edits, {path: shape}, False, deny=[path.split("/")[0]])
            yield case({}, edits, {path: shape}, False, allow=[])
            yield case({}, edits, {}, False)
            yield case({path: shape}, {path: delete}, {})
            yield case({path: shape}, {path: delete}, {path: shape}, False)
    yield case({}, {"r": [3, conflict]}, {"r": [4, [None, sides[1:]]]}, False)
    for t in (None, D):
        edit = [0, [*add[1], [D, "src/a"], t]]
        yield case({}, {"dst": edit}, {"dst": add}, True, allow=["dst", "src"])
        yield case({}, {"dst": edit}, {"dst": add}, False, allow=["dst"])
        yield case({}, {"dst": edit}, {"dst": add}, False, deny=["src"])
    tree = {"src/f": add, "src/z/u": link, "x": add}
    yield case(tree, {"src": delete}, {"x": add})
    yield case(tree, {"src": symlink}, {"x": add, "src": link})
    yield case(tree, {"src": symlink}, {"x": add, "src": link}, False, deny=["src/z"])
    yield case(tree, {"src": delete}, {"x": add}, False, deny=["src/f"])
    yield case(tree, {"src/z/u": symlink}, {"src/z/u": link}, False)
    yield case(
        tree, {"src/f": delete}, {"src/z/u": link, "x": add}, True, allow=["src/f"]
    )
    yield case({"x": add}, {"x": delete, "x/y": symlink}, {"x/y": link}, False)
    yield case(
        {}, {"src/A": symlink, "Src/k": symlink}, {"src/A": link, "Src/k": link}, False
    )
    yield case({}, {"a/b": symlink, "aa": symlink}, {"aa": link, "a/b": link})
    # A single frame cannot establish whether a child is empty.
    # The catalog census checks that cross-frame condition.
    blank = [1, False, False, []]
    empty = [1, False, False, [["a", [2, [D, False, False]]]]]
    for alternative in (blank, empty):
        assert w.tree(alternative)
    yield case({"a/f": link}, {"a/f": delete}, {})

    observations = []

    def record(domain, value, alg=2):
        payload = b"wvn-" + domain + b"-v1\0" + encode(value)
        ident = (hashlib.sha384 if alg == 2 else hashlib.sha512)(payload).digest()
        observations.append([alg, payload, ident])
        return [alg, ident]

    intent = [1, D, [], None]
    edits = [0, {"a/f": delete}]
    user = ["user", 0, "root", None, None, "thread", None, None]
    auth = [1, [[[encode(CLAIMS), SIG]], [[[None], []]], SIG]]
    tree_id = record(b"tree", blank)
    intent_id = record(b"intent", intent)
    rev = [1, "r", "c", D, [D], edits, tree_id, intent_id, False, 1, D, user, 10]
    rid = record(b"rev", rev)
    payload = [1, "r", "c", rid, tree_id, intent_id, [D], [rid], 1, "idem"]
    req = [1, UID, payload, auth]
    request_id = record(b"req", payload)
    slot = [
        "r",
        10,
        [
            "c",
            rid,
            tree_id,
            intent_id,
            [D],
            [rid],
            1,
            [META],
            "user",
            "root",
            "idem",
            request_id,
            auth,
        ],
    ]

    def bind(
        ok=False,
        request=req,
        entry=slot,
        rev_bytes=rev,
        raw_tree=blank,
        reason=intent,
        known=observations,
    ):
        return (
            254,
            [
                *(encode(x) for x in [request, entry, rev_bytes, raw_tree, reason]),
                known[:],
            ],
            ok,
        )

    yield bind(True)
    # Another valid upload envelope leaves the logged request intact.
    yield bind(True, request=[1, "0" * 26, payload, auth])
    yield bind(request=[1, "4" * 26, payload, auth])
    yield bind(request=[1, UID, payload, [0, [D, SIG]]])
    yield bind(raw_tree=empty)
    yield bind(reason=[1, D, [], D])
    for i in range(4):
        yield bind(known=observations[:i] + observations[i + 1 :])
    for i, bad in enumerate([2, "s", "e", D, D, D, [], [D], 2, "different"]):
        yield bind(request=[1, UID, [*payload[:i], bad, *payload[i + 1 :]], auth])
    from copy import deepcopy

    for i, bad in (
        (0, "s"),
        (1, D),
        (2, D),
        (3, None),
        (4, []),
        (8, "x"),
        (9, "a"),
        (10, "id2"),
        (11, D),
        (11, [2, bytes(48)]),
    ):
        other = deepcopy(slot)
        other[2][i] = bad
        yield bind(entry=other)
    # Re-identifying the header alone cannot change the approved request.
    for i, bad in (
        (1, "s"),
        (2, "g"),
        (3, None),
        (4, []),
        (5, [0, {}]),
        (6, D),
        (7, D),
        (9, 2),
        (10, "z"),
        (11, ["someone", *user[1:]]),
        (11, [*user[:2], "owner", *user[3:]]),
    ):
        changed = [*rev[:i], bad, *rev[i + 1 :]]
        changed_id = record(b"rev", changed)
        other = deepcopy(slot)
        other[2][1] = changed_id
        other[2][5] = [changed_id]
        yield bind(entry=other, rev_bytes=changed)
        observations.pop()


def rotations():
    def key(i):
        return [1, i.to_bytes(32, "big")]

    alice = [0, b"alice"]
    bob = [0, b"bob"]
    issuers = [1, b"issuer"]
    runner = [2, b"runner"]
    writer = [3, b"writer"]
    parties = [alice, bob, issuers, runner, writer]
    active = [[p, [key(i)], False, i < 2] for i, p in enumerate(parties)]
    assigned = [key(n) for n in range(5)]
    registry = [active, assigned]

    def case(edits, ok, admins=parties[:2], revoked=(), reg=registry):
        return 255, [reg, edits, admins, list(revoked)], ok

    for i, owner in enumerate(parties):
        init = key(i)
        new = [owner, key(10), None]
        retire = [owner, None, init]
        swap = [owner, key(10), init]
        for j in range(5):
            yield case([[owner, key(j), init]], False)
        yield case([swap], True)
        yield case([new, retire], True)
        yield case([retire, new], False)
        yield case([new, new], False)
        yield case([swap, retire], False)
        yield case([swap, [owner, init, key(10)]], False)
        yield case([swap, [parties[(i + 1) % 5], init, None]], False)
        for count in range(1, 9):
            additions = [[owner, key(10 + n), None] for n in range(count)]
            yield case(additions, count < 8)
        inactive = [[*x[:2], j == i, x[3]] for j, x in enumerate(active)]
        yield case([new], False, reg=[inactive, assigned])
    for seats in range(4):
        for removed in range(4):
            keep = [p for j, p in enumerate(parties[:2]) if seats & (1 << j)]
            gone = [p for j, p in enumerate(parties[:2]) if removed & (1 << j)]
            yield case([], bool(seats & ~removed), keep, gone)
    for ineligible in parties[2:]:
        yield case([], False, [ineligible])
    yield case([], False, reg=[active, assigned[:-1]])
    yield case([], False, reg=[active, assigned + [key(4)]])
    yield case(
        [],
        False,
        reg=[active + [[[0, b"issuer"], [key(5)], False, False]], assigned + [key(5)]],
    )


def derived_records():
    from .core_vectors import D

    for lo, hi in ((0, 0), (1, 2), (22, 100), (2**63 - 2, 2**63 - 2)):
        for parents in ([], [0], [lo], [lo + 1], [max(0, lo - 1)], list(range(65))):
            want = len(parents) <= 64 and all(p < lo for p in parents)
            yield 227, [8, encode([1, 1, lo, hi, parents, D])], want
    for lead in range(256):
        gram = bytes([lead, 0, 255])
        for bucket in (lead, (lead + 1) % 256, 256):
            yield (
                227,
                [11, encode([1, D, bucket, 0, ["f"], [[gram, [0]]]])],
                lead == bucket,
            )


def redactions():
    limit = (1 << 63) - 1

    def trial(
        active,
        targets,
        retired,
        replacements,
        expected,
        *,
        epoch=1,
        voters=(1,),
        admins=(1,),
        tomb=(),
        archive=True,
    ):
        # Even complete retirement supplies a TreePack for the retained index.
        if archive and not replacements:
            replacements = [[600, [5000, 16], []]]
        return (
            258,
            [
                list(admins),
                list(voters),
                epoch,
                active,
                list(tomb),
                targets,
                retired,
                replacements,
            ],
            expected,
        )

    for kind in range(1, 17):
        for other in (0, 1, 3, 5, 9, 10, 14):
            rows = [[2, [44, kind], []]]
            retired = [2]
            if other:
                rows.append([3, [44, other], []])
                retired.append(3)
            yield trial(
                rows, [44], retired, [], kind in {3, 4, 5} and other in {0, 3, 5}
            )
    simple = [[1, [27, 3], []]]
    for admins in ([], [1], [1, 1], [1, 2], [1, 2, 3]):
        for voters in (
            [],
            [1],
            [1, 1],
            [2, 1],
            [1, 3],
            [1, 2, 2],
            [1, 1, 2],
            [2, 4],
            [1] * 64,
            [1] * 65,
        ):
            distinct = len(set(admins)) == len(admins) and set(voters) <= set(admins)
            enough = len(set(voters)) >= max(1, min(2, len(admins)))
            for ep in (0, limit - 2, limit - 1):
                yield trial(
                    simple,
                    [27],
                    [1],
                    [],
                    distinct and enough and len(voters) <= 64 and ep + 1 < limit,
                    epoch=ep,
                    admins=admins,
                    voters=voters,
                )
    yield trial(simple, [], [1], [], False)
    yield trial(simple, [27], [], [], False)
    yield trial(simple, [27], [1, 100], [], False)
    yield trial(simple, [99], [1], [], False)
    yield trial(simple, [27], [1], [[1, [28, 3], []]], False)
    yield trial(simple, [27], [1], [], False, archive=False)
    for count in (63, 64, 65):
        yield trial(
            simple,
            [27],
            [1],
            [[i + 2, [i + 28, 3], []] for i in range(count)],
            count <= 64,
        )
    for count in (255, 256, 257):
        rows = [[1, [i, 3], []] for i in range(count)]
        yield trial(rows, list(range(count)), [1], [], count <= 256)
    for count in (255, 256, 257):
        rows = [[i, [27, 3], []] for i in range(count)]
        yield trial(rows, [27], list(range(count)), [], count <= 256)
    # A surviving manifest references a chunk previously compressed
    # using the erased dictionary. Recompress or keep the erasure open.
    rows = [[1, [7, 5], []], [2, [8, 4], [[7, 5]]], [3, [9, 2], [[8, 4]]]]
    yield trial(rows, [7], [1], [], False)
    yield trial(rows, [7], [1, 2], [[4, [8, 4], []]], True)
    yield trial(rows, [7], [1, 2], [[4, [8, 3], []]], False)
    yield trial(rows, [7], [1, 2], [[4, [8, 4], [[7, 5]]]], False)
    yield trial(rows, [7], [1, 2], [[4, [8, 4], []], [5, [7, 5], []]], False)
    yield trial(
        rows, [7], [1, 2], [[4, [8, 4], []], [5, [10, 5], []]], False, tomb=[10]
    )


def custody():
    from itertools import product

    limit = (1 << 63) - 1
    for stamp in (0, 1, limit - 86400002):
        for age in (86400000, 86400001, 86400002):
            now = stamp + age
            for wait in (599999, 600000):
                for pending, puts, offers, active in product(range(2), repeat=4):
                    yield (
                        259,
                        [
                            stamp,
                            now - wait,
                            now,
                            1,
                            1,
                            2,
                            2,
                            bool(pending),
                            puts,
                            offers,
                            bool(active),
                        ],
                        (
                            now < limit
                            and age > 86400000
                            and wait >= 600000
                            and not (pending or puts or offers or active)
                        ),
                    )
    for owner, epoch, n, tip in product((1, 2), repeat=4):
        yield (
            259,
            [0, 100, 90000000, owner, epoch, n, tip, False, 0, 0, False],
            owner == epoch and n == tip,
        )

    def name(e, seq):
        code = (e << 64) + seq
        table = b"0123456789ABCDEFGHJKMNPQRSTVWXYZ"
        return bytes(table[code >> (i * 5) & 31] for i in reversed(range(26)))

    for n in range(1, 10):
        for outcome in ([1], [2]):
            attempts = [[0, name(1, j)] for j in range(1, n + 1)] + [outcome]
            for epoch, seq in ((1, n), (1, n + 1), (2, 1)):
                start = [0, name(epoch, seq)]
                yield 260, [[*attempts, start]], (epoch, seq) == (1, n + 1)
                yield 260, [[*attempts, [3], start]], False
                yield 260, [[*attempts, [3], [4, 2], start]], (epoch, seq) == (2, 1)
                yield 260, [[*attempts, [3], [4, 1], start]], False
    chain = [[4, 2], [0, name(2, 1)], [2], [4, 3], [0, name(3, 1)], [1]]
    yield 260, [chain], True
    yield 260, [[*chain, [0, name(3, 1)]]], False

    directory = [
        [1, [1, 3], []],
        [1, [2, 3], []],
        [4, [3, 6], []],
        [6, [1, 3], []],
        [8, [1, 3], []],
    ]
    surviving = directory[2:3] + directory[-1:]
    for prior, own in product(([], [1], [4], [6], [8]), repeat=2):
        for member in ([1, 3], [1, 4], [2, 3], [3, 6], [4, 6]):
            keys = set(prior + own)
            for originals in (directory, surviving):
                eligible = any(k in keys and ref == member for k, ref, _ in originals)
                found = any(ref == member for _, ref, _ in surviving)
                answer = None
                if eligible and (member[0] == 2 or found):
                    answer = int(member[0] == 2)
                yield 261, [prior, own, member, originals, surviving, [2]], answer


def large_records():
    # The compact request constructs the large payload inside Lean.
    # Python independently computes the full encoded lengths.
    for alg, width in ((1, 32), (2, 48), (3, 64)):
        for count in (0, 1, 16383, 16384, 16385):
            expected = None
            if 1 <= count <= 16384:
                d = [alg, bytes(width)]
                expected = len(encode([1, d, count * 4194304, [[d, 4194304]] * count]))
            yield 263, [alg, count], expected
    for n in (0, 1048577, 16777217, 52428800, 134217729):
        expected = (
            None if n > 134217728 else len(encode([1, [[[1, bytes(32)], 1, bytes(n)]]]))
        )
        yield 263, [0, n], expected


def fixed_width():
    from .core_vectors import D
    from . import core_wire as w

    for c in "0123456789ABCDEFGHJKMNPQRSTVWXYZILOUabcdefghijklmnopqrstuvwxyz~":
        key = c + "0" * 25
        want = c in "0123"
        if w.ulid(key) != want:
            raise ValueError("FixedUlid top positions")
        yield 227, [17, encode([1, key, None, 0, 1, D, 0, 0, 0, [D]])], want
    for c in range(32, 127):
        key = "0" * 25 + chr(c)
        want = chr(c) in "0123456789ABCDEFGHJKMNPQRSTVWXYZ"
        yield 227, [17, encode([1, key, None, 0, 1, D, 0, 0, 0, [D]])], want


def splice_dag():
    from .core_vectors import D

    for alg in (2, 3):
        sources, points = {}, {}

        def node(*entries, conflict=False, sub=False):
            raw = encode([1, conflict, sub, list(entries)])
            message = b"wvn-tree-v1\0" + raw
            mid = (hashlib.sha384 if alg == 2 else hashlib.sha512)(message).digest()
            sources[mid] = [alg, raw]
            points[mid] = [alg, message, mid]
            return [alg, mid]

        def directory(d, c=False, s=False):
            return [2, [d, c, s]]

        def case(
            before,
            after,
            change,
            ok=True,
            *,
            prune=True,
            allow=(None,),
            deny=(),
            omit=None,
            skip=False,
        ):
            data = encode([before, after, list(allow), list(deny), change])
            nodes = [v for k, v in sources.items() if k != omit]
            obs = list(points.values())
            return 264, [prune, data, nodes, obs[1:] if skip else obs], ok

        old = [1, [b"value"]]
        new = [1, [b"changed"]]
        link = node(["x", old])
        next_link = node(["x", new])
        left = ["a", directory(link)]
        right = ["b", directory(link)]
        first = node(left, right)
        edited = node(["a", directory(next_link)], right)
        bad = node(["a", directory(next_link)], ["b", directory(next_link)])
        edit = {"a/x": [1, [b"changed", None]]}
        copy = {"a/x": [1, [b"changed", [D, "b/x"]]]}
        for change in (edit, copy):
            for cut in (None, "a", "a/x", "b", "b/x", "other"):
                for deny in ([], ["a/x"], ["b"], ["b/x"]):
                    allowed = cut in (None, "a", "a/x") and "a/x" not in deny
                    if change == copy:
                        allowed = allowed and cut is None and not deny
                    yield case(first, edited, change, allowed, allow=[cut], deny=deny)
            yield case(first, edited, change, False, omit=link[1])
            yield case(first, edited, change, False, skip=True)
            yield case(first, bad, change, False)
            yield case(first, first, change, False)
        for tag, oid in ((0, b"a" * 20), (1, b"b" * 32)):
            term = [2, [[tag, oid]]]
            child = node(["x", [3, [[tag, oid]]]], sub=True)
            new_root = node(["a", directory(child, False, True)], right, sub=True)
            yield case(first, new_root, {"a/x": term})
            sides = [[term, ["change", D, 1, "line"]]] * 2
            conflicted = node(["x", [4, [None, sides]]], conflict=True, sub=True)
            root = node(
                ["a", directory(conflicted, True, True)], right, conflict=True, sub=True
            )
            yield case(first, root, {"a/x": [3, [None, sides]]})
            yield case(first, root, {"a/x": [3, [None, sides + sides[:1]]]}, False)
        # Reject the empty child before splicing, including on the negative-control path.
        drop = {"a/x": [4, []]}
        empty = node()
        pruned = node(right)
        kept = node(["a", directory(empty)], right)
        if pruned == kept:
            raise ValueError("directory identity")
        keep_id = kept[1]
        yield case(first, kept, drop, False, prune=False)
        yield case(first, kept, drop, False)
        yield case(first, pruned, drop, prune=False, omit=keep_id)
        yield case(first, pruned, drop, omit=keep_id)
        yield case(first, pruned, drop, False, omit=keep_id, deny=["a"])


def head_trace():
    # Keep the caller's initially observed parents across a CAS refresh.
    # This is an explicit choice tested outside the pinned SubmitReq.
    states = [([], [])]
    for n in range(1, 18):
        keys = list(reversed(range(1, n)))
        old = states[-1][0]
        base = [*old, [keys, [], n, False]]
        current = [n, *keys]
        yield 265, [base], [current, current] if n <= 16 else None
        if n > 16:
            continue
        states.append((base, current))
        for parents in (current, current[::-1], current[:1], [], [0], [n, n]):
            for reconcile in (False, True):
                rev = 20 + n
                edited = [rev] + [p for p in current if p not in parents]
                expected = None
                known = set(parents) <= set(current) and len(parents) <= 64
                if reconcile:
                    valid = n > 1 and set(current) <= set(parents)
                else:
                    valid = len(edited) <= 16 and len(set(parents) & set(current)) <= 1
                if known and valid:
                    expected = [edited, [rev, *current]]
                yield 265, [[*base, [current, parents, rev, reconcile]]], expected
        yield 265, [[*base, [keys, [], n + 1, False]]], None
        yield 265, [[*base, [current, [n], n, False]]], None
    prefix = [[[], [], 2, False], [[2], [2], 7, False]]
    yield 265, [[*prefix, [[7], [7], 8, False]]], [[8], [8, 7, 2]]
    yield 265, [[*prefix, [[7], [2], 8, False]]], [[8, 7], [8, 7, 2]]
    yield (
        265,
        [[*prefix, [[7], [2], 8, False], [[8, 7], [8, 7], 9, True]]],
        [[9], [9, 8, 7, 2]],
    )

    # Reach 65 known Revisions without retaining more than two heads.
    history = [[[], [], 0, False]]
    for i in range(1, 65):
        history.append([[i - 1], [i - 1], i, False])
    fork = [[64], [], 65, False]
    for count in (17, 63, 64, 65):
        parents = list(range(66 - count, 66))
        for reconcile in (True, False):
            last = [[65, 64], parents, 66, reconcile]
            want = (
                [[66], list(range(66, -1, -1))] if count <= 64 and reconcile else None
            )
            yield 265, [[*history, fork, last]], want


def policy_edits():
    # Entire PolicyConfigs rather than a flag standing for "other edits".
    from copy import deepcopy
    from itertools import combinations

    d = [1, bytes(32)]
    check = [d, "linux", 1, ["main"], [d], 30, 1]
    branch = [False, False, 4, 2, 1, [2], True, True, ["a"], ["b"], ["regen"]]
    config = [
        1,
        [1],
        2,
        [],
        [],
        {"a": check, "b": check, "c": check},
        {"regen": [2, "a", ["Cargo.lock"], 0]},
        {"main": branch},
        {"prod": [["main"], "b", ["c"], 0]},
        [],
        [],
    ]

    def trial(other, expected, src=config, linked=True):
        return 268, [encode(src), encode(other)], [True, linked, expected]

    yield trial(config, True)
    for i, change in (
        (1, [0]),
        (2, 1),
        (3, ["cache"]),
        (4, ["local"]),
        (6, {}),
        (7, {}),
        (8, {}),
        (9, [["other", "main", ["x"], 0]]),
        (10, [["*", 1]]),
    ):
        c = deepcopy(config)
        c[i] = change
        yield trial(c, False)
    for k in ("a", "b", "c"):
        for j, substitute in enumerate(
            ([2, bytes(48)], "mac", 0, ["other"], [[1, b"x" * 32]], 29, 2)
        ):
            c = deepcopy(config)
            c[5][k] = [*check[:j], substitute, *check[j + 1 :]]
            yield trial(c, j == 5)
        c = deepcopy(config)
        del c[5][k]
        yield trial(c, False, linked=False)
        yield 268, [encode(c), encode(config)], [False, True, False]
    for i, change in enumerate([False, True, 2, 3, 0, [1], False, False, [], [], []]):
        c = deepcopy(config)
        c[7]["main"][i] = change
        yield trial(c, i == 0)
    for a in (None, 1, 100, 2**63 - 2):
        for b in (None, 1, 100, 2**63 - 2):

            def variant(n):
                return [*check[:5], n, 1]

            src = deepcopy(config)
            src[5] = {k: variant(a) for k in src[5]}
            out = deepcopy(src)
            out[5]["a"] = variant(b)
            yield trial(out, a == b or (b is not None and (a is None or b < a)), src)
            for i, j in combinations(range(6), 2):
                out = deepcopy(src)
                for k in (i, j):
                    if k < 3:
                        out[5]["abc"[k]] = variant(b)
                    else:
                        out[5]["xyz"[k - 3]] = check
                added = int(i >= 3) + int(j >= 3)
                yield trial(out, (added == 0 and a == b), src)
    # Each candidate either preserves the policy or makes exactly
    # one change. A definition alone cannot require anyone to run it.
    from itertools import product

    for ready, landing, extra, other, age in product(
        ("", "c", "d", "e"),
        ("", "c", "d", "e"),
        ("", "d", "e", "de"),
        (False, True),
        (False, True),
    ):
        src = deepcopy(config)
        src[7]["hotfix"] = deepcopy(branch)
        out = deepcopy(src)
        for k in extra:
            out[5][k] = check
        if age:
            out[5]["a"] = [*check[:5], 29, check[6]]
        if ready:
            out[7]["main"][8].append(ready)
        if landing:
            out[7]["main"][9].append(landing)
        if other:
            out[7]["hotfix"][8].append("c")
        additions = {ready, landing} - {""}
        known = additions <= out[5].keys()
        if additions:
            ok = (
                known
                and len(additions) == 1
                and set(extra) <= additions
                and not (other or age)
            )
        else:
            ok = not extra and not (other and age)
        yield trial(out, ok, src, known)

    # Reordering one existing obligation with no added check is not
    # either tightening, nor is a simultaneous edit to an unrelated field.
    src = deepcopy(config)
    src[7]["main"][8].append("b")
    out = deepcopy(src)
    out[7]["main"][8].reverse()
    yield trial(out, False, src)
    for i in (0, 1, 2, 3, 4, 5, 6, 7, 10):
        out = deepcopy(config)
        b = out[7]["main"]
        b[9].append("c")
        b[i] = [not b[0], not b[1], 5, 3, 0, [1], False, False, [], [], []][i]
        yield trial(out, False)
    for bad in (
        [*config, 0],
        config[:9],
        [1, [], *config[2:]],
        [1, [0], 0, *config[3:]],
    ):
        yield 268, [encode(config), encode(bad)], None


def queue_history():
    from itertools import product
    from .wire import require

    for a, b in product(
        ["src/a.rs", "docs/a.md", "src/a.md", ".wvn/policy.cbor"],
        ["src/a.rs", "src/b.rs", "docs/b.md", "src/a.md", ".wvn/policy.cbor"],
    ):

        def path(s):
            return [n.encode() for n in s.split("/")]

        for strict, narrow, qualified in product([True, False], repeat=3):
            for cap in (1, 2, 16):
                rule = [strict, narrow, qualified, [b"**/*.rs", b"!docs/**"]]
                ok = (
                    cap >= 2
                    and strict
                    and narrow
                    and qualified
                    and a != b
                    and ".wvn/policy.cbor" not in (a, b)
                    and not (a.endswith(".rs") and b.endswith(".rs"))
                )
                yield 272, [cap, [rule], [path(a)], [path(b)]], ok
    for file in (
        "policy.toml",
        "policy.cbor",
        "policy.future",
        "policy",
        "policy-archive.cbor",
        "Policy.toml",
    ):
        for reverse, second in product((False, True), repeat=2):
            paths = [[[b".wvn", file.encode()]], [[b"docs", b"a.md"]]]
            if reverse:
                paths.reverse()
            checks = [[True, True, True, [b"src/**"]]] if second else []
            yield 272, [2, checks, *paths], not file.startswith("policy.")
    xs = [b"x", b"l.rs"]
    ys = [b"x", b"r.rs"]
    for cs in (
        [],
        [[True, True, True, [b"**/*.rs"]]],
        [[True, True, True, [b"x/l.rs"]], [True, True, True, [b"x/r.rs"]]],
    ):
        for cap in (0, 2, 16, 17):
            yield 272, [cap, cs, [xs], [ys]], 2 <= cap <= 16 and len(cs) != 1
    d = [1, bytes(32)]

    def enqueue(i, name, parent=None):
        return [0, [i, "main", name, d, parent, None]]

    def evict(name, n, obsolete=None):
        value = ["main", name, n, [0, [d]]]
        if obsolete is not None:
            value.append(obsolete)
        return [2, value]

    def withdraw(name):
        return [1, ["main", name]]

    def trial(ops, expected=None):
        from .core_vectors import DIRECT

        items = [
            encode(["acme", 16, [op, "user", "user", str(i), d, DIRECT]])
            for i, op in enumerate(ops)
        ]
        return 273, [b"acme", b"main", items], expected

    root = enqueue(1, "a")
    yield trial([], [0, [], [], []])
    yield trial([root, withdraw("a"), root])
    yield trial([root, withdraw("a"), enqueue(2, "a")], [2, [b"a"], [], []])
    yield trial([root, withdraw("a"), enqueue(2, "a"), evict("a", 1)])
    ceiling = (1 << 63) - 2
    yield trial([enqueue(ceiling, "a")])
    yield trial([root, enqueue(3, "gap")])
    yield trial([enqueue(ceiling, "a"), enqueue(ceiling + 1, "b")])
    yield trial([enqueue(2, "b", "a")])
    yield trial([root, enqueue(2, "a")])
    for shape in ("fanout", "chain", "binary"):
        stack = [root]
        ds = []
        for i in range(1, 66):
            k = f"k{i}"
            ancestor = (
                0 if shape == "fanout" else i // 2 if shape == "binary" else i - 1
            )
            stack.append(enqueue(i + 1, k, f"k{ancestor}" if ancestor else "a"))
            ds.append(k)
            if i > 64:
                # Fan-out is unbounded here. The limit covers the walk
                # from this new edge through the existing parent pointers.
                result = [i + 1, [b"a", *[n.encode() for n in ds]], [], []]
                yield trial(stack, None if shape == "chain" else result)
                continue
            if i in (1, 2, 7, 32, 63, 64):
                names = [n.encode() for n in ds]
                yield trial(stack, [i + 1, [b"a", *names], [], []])
                yield trial([*stack, withdraw("a")], [i + 1, names, [b"a"], []])
                yield trial(
                    [*stack, evict("a", 1)], [i + 1, names, [], [b"a"]]
                )
                yield trial([*stack, evict("a", 1, ds[1:])])
                yield trial([*stack, evict("a", 1, [*ds[:-1], "outsider"])])
                independent = enqueue(i + 2, "independent")
                yield trial(
                    [*stack, independent, evict("a", 1)],
                    [i + 2, [*names, b"independent"], [], [b"a"]],
                )
        require(len(stack) == 66, "parent-depth and fan-out boundaries")


def taint_history():
    from itertools import product

    target, other, rev = [[1, bytes([i]) * 32] for i in range(3)]

    def step(ids, bump=False, actual=None):
        return [encode([rev, [rev], ids, bump]), ids if actual is None else actual]

    global_event = step([], True, [other, target])
    events = [step([target]), step([other]), global_event, step([other, target])]
    M = 2**63 - 1
    for a, b in product([0, 5, M - 3, M - 1], repeat=2):
        for n in range(1, 4):
            for ops in product(range(len(events)), repeat=n):
                epoch = a + ops.count(2)
                level = b + ops.count(0) + ops.count(3)
                want = [epoch, level, epoch + level] if epoch + level < M else None
                yield 274, [target, a, b, [events[i] for i in ops]], want
    for event in [
        step([], False, [target]),
        step([target], False, []),
        step([other], False, [target]),
        step([target, target]),
        step([target], True),
    ]:
        yield 274, [target, 0, 0, [event]], None
    # Inclusive LandedRange, repeated scope across two tips is one revocation.
    yield (
        274,
        [target, 0, 0, [step([other, target], False, [target, other, target])]],
        [0, 1, 1],
    )


def lockfiles():
    from itertools import product
    from .core_wire import lock_graph
    from .wire import require

    def name(node):
        k, fields = node
        return (
            ("local:" if k == 0 else "ext:")
            + "".join(f"{len(f.encode('utf8'))}:{f}:" for f in fields[:-1])
            + fields[-1]
        )

    def key(node, valid=True):
        result = name(node).encode()
        return 331, [encode(node)], [result, len(result) <= 512] if valid else None

    def tests(fmt, width):
        oid = "f" * width
        repo = "git+https://example.invalid/path"
        pkg = [0, ["workspace", "2", "Cargo.toml" if fmt == 0 else "package.json"]]
        nodes = {
            "root": pkg,
            "a": [1, ["dependency", "1", "registry+repo", "checksum"]],
            "b": [1, ["dependency", "2", repo + "#" + oid, oid]],
            "c": [1, ["extra", "3", "sparse+repo", "checksum"]],
            "d": [1, ["alien", "4", "registry+repo", "x"]],
        }
        ids = {k: name(v) for k, v in nodes.items()}
        for n in nodes.values():
            yield key(n)

        def edge(u, v, k=0):
            return [ids[u], ids[v], k]

        def lock(keys, es=None, reachable=None, *, extra=None):
            return [
                1,
                fmt,
                [1, b"L" * 32],
                [pkg, *[nodes[k] for k in keys]],
                [edge("root", k) for k in (keys if es is None else es)] + (extra or []),
                sorted([
                    ids["root"],
                    *(ids[k] for k in (keys if reachable is None else reachable)),
                ]),
            ]

        original = lock("a")
        approved = lock("ab")
        base = lock("ac")
        good = lock("abc")

        def case(
            want,
            candidate=good,
            clean=None,
            parent=approved,
            current=base,
            old=original,
        ):
            return (
                277,
                [
                    [encode(n) for n in ([pkg] if clean is None else clean)],
                    [encode(x) for x in [old, parent, current, candidate]],
                ],
                want,
            )

        for ns in product([True, False], repeat=4):
            names = "".join(k for k, include in zip("abcd", ns, strict=True) if include)
            for es in product([True, False], repeat=3):
                edges = "".join(
                    k for k, include in zip("abc", es, strict=True) if include
                )
                # Only b is new in the approved graph. Prior a and the
                # base-only c may be absent from an otherwise closed graph.
                yield case("b" in names and names == edges, lock(names, edges))

        empty = [1, fmt, None, [], [], []]
        witness = lock("")
        # An unchanged manifest cannot introduce a brand-new local node.
        yield case(False, witness, parent=empty, current=empty, old=empty)
        yield case(True, witness, parent=empty, current=witness, old=empty)
        ordered = lock("a")
        for roots, result in ((ordered[-1], True), (ordered[-1][::-1], False)):
            yield case(result, [*ordered[:-1], roots], parent=empty, current=ordered, old=empty)
        require(lock_graph(good), "lock shape")
        yield case(True)
        for bad in [
            [*good[:2], *good[3:]],
            [*good[:2], None, *good[3:]],
            [*good[:5], good[5][::-1]],
            [*good[:5], []],
            lock("abc", reachable="bc"),
            lock("abc", reachable="acd"),
            lock("abcc"),
            lock("abc", es="abcc"),
            [1, 1 - fmt, *good[2:]],
            [
                *good[:4],
                [edge("root", "a"), edge("root", "b"), edge("root", "c", 1)],
                good[5],
            ],
            [*good[:4], good[4] + [["z", ids["b"], 1]], good[5]],
            [*good[:4], [["root", "a", 0], *good[4][1:]], good[5]],
            [*good[:5], [*good[5][:-1], "d"]],
            [*good[:5], [*good[5], ids["c"]]],
        ]:
            yield case(False, bad)
        yield case(False, clean=[])
        yield case(False, clean=[nodes["d"]])
        yield case(False, clean=[[0, ["workspace", "3", pkg[1][-1]]]])
        for pin in ["tag", oid[:-1], "x" * width, "1" * width]:
            v = [1, ["dependency", "2", repo + "#" + oid, pin]]
            data = lock("abc")
            data[3][2] = v
            yield case(False, data)
            yield key(v, False)
        # Removal may be reversed only for a dependency actually needed
        # by a workspace root of the current base.
        bare = lock("")
        orphan = lock("a", "", "")
        yield case(False, orphan, parent=bare, current=orphan)
        yield case(False, bare, parent=bare, current=orphan)
        yield case(True, original, parent=bare, current=original)
        cycle = [edge("b", "a", 2), edge("a", "b", 1)]
        for link in ("", "a"):
            for claimed in ("", "a", "b", "ab", "ba"):
                g = lock("ab", link, claimed, extra=cycle)
                yield case(
                    bool(link) and set(claimed) == set("ab"),
                    g,
                    parent=g,
                    current=g,
                    old=g,
                )
        # An approved edge was removed. Its endpoints still exist. The
        # edge itself must not reappear solely on that basis.
        connected = lock("ab")
        extra = lock("ab", extra=[edge("a", "b")])
        yield case(False, extra, parent=connected, current=connected, old=extra)
        yield case(True, extra, parent=connected, current=extra, old=extra)
        loose = lock("ab", "", "", extra=cycle)
        pair = lock("ab", "", "")
        yield case(False, loose, parent=pair, current=loose, old=loose)
        yield case(False, pair, parent=pair, current=loose, old=loose)

    for fmt, n in product((0, 1), (40, 64)):
        yield from tests(fmt, n)
    for n, v in (
        ("x:y", "z"),
        ("x", "y:z"),
        ("x", "y.z"),
        ("日本語", "č:1"),
        ("a" * 256, "b" * 256),
    ):
        yield key([0, [n, v, "dir/pkg"]])
        yield key([1, [n, v, "sparse+https://example.invalid:111/", "aa:bb"]])
    for width in (511, 512, 513, 2048):
        prefix = "registry+"
        sample = [1, ["n", "v", prefix, "p"]]
        sample[1][2] += "x" * (width - len(str(width)) + 1 - len(name(sample)))
        require(len(name(sample)) == width, "LockNodeId byte width")
        yield key(sample)
        # An unreferenced external node is absent from both edge and
        # root lists. Its own derived endpoint still has a byte bound.
        orphan = encode([1, 0, [1, bytes(32)], [sample], [], []])
        absent = encode([1, 0, None, [], [], []])
        yield 277, [[], [orphan, absent, absent, absent]], width <= 512
        yield 277, [[], [orphan] * 4], False
    yield key([0, ["a" * 257, "v", "path"]], False)
    yield key([1, ["a", "v", "registry+repo", ""]], False)
    yield key([1, ["a", "v", "http://example.invalid", "hash"]], False)


def page_admission():
    """Compare the exact encoded size with a first-fit walk over each column."""
    maximum = 24 * 1024 * 1024

    def width(n):
        return len(encode(n))

    def size(i, e, d):
        return 2 + width(i) + width(len(e)) + width(len(d)) + sum(e) + sum(d)

    def compact(c):
        return [True, len(c), c[0]] if len(c) > 4096 and len(set(c)) == 1 else c

    def test(rows, want=True, counts=None):
        n, m = counts or (sum(len(e) for e, _ in rows), sum(len(d) for _, d in rows))
        return 282, [n, m, [[compact(e), compact(d)] for e, d in rows]], want

    for n in (0, 1, 23, 24, 255, 256, 4095, 4096, 65535, 65536):
        es = [13] * n
        need = maximum - size(0, es, [0])
        yield test([[es, [need]]])
        yield test([[es, [need + 1]]], False)
        yield test([[es, [need - 1]]])
        yield test([[es, []], [[], [need + 1]]], need + 1 <= maximum - 5)
        yield test([[es, [need]]], False, (n + 1, 1))
        yield test([[es, [need]], [[], []]], False)
    yield test([], False)
    yield test([[[], []]], False)
    yield test([[[], [1]]], False, (0, 0))
    yield test([[[1] * 65537, [1]]], False)
    yield test([[[1] * 65536, [1]], [[1], []]])
    yield test([[[], [1] * 65536], [[], [1]]])
    yield test([[[1] * 65535, [1]], [[1], []]], False)
    yield test([[[], [1]]], False, (1048577, 1))
    # Every page has a single full-size listing, with a different
    # index header at page 24. A 65th page exceeds the page-count limit.
    for n in (23, 24, 25, 63, 64, 65):
        rows = [[[], [maximum - size(i, [], [0])]] for i in range(n)]
        yield test(rows, n <= 64)
        rows[n - 1] = [[], [rows[n - 1][1][0] + 1]]
        yield test(rows, False)
    entry = len(encode("l0000")) + len(encode([1, [b"a" * 4096]]))
    for n in (1, 6119, 6120, 6121, 8155, 8156, 8157, 8192):
        members = [f"l{i:04d}" for i in range(n)]
        listing = len(encode([None, members]))
        k = min(n, (maximum - 7) // entry)
        left, right = [entry] * k, [entry] * (n - k)
        first = [listing] if size(0, left, [listing]) <= maximum else []
        rows = [[left, first]]
        if right or not first:
            rows.append([right, [] if first else [listing]])
        yield test(rows)
        if len(rows) > 1:
            yield test([[[entry] * n, [listing]]], False)
            if right:
                yield test(
                    [[left[:-1], first], [right + [entry], [] if first else [listing]]],
                    False,
                )
    # A full D column does not excuse a non-maximal E prefix.
    yield test([[[1], [maximum - 6]], [[1], []]], False)
    yield test([[[maximum - 5], []], [[], [10]]])
    yield test([[[maximum - 4], []], [[], [10]]], False)


def event_headers():
    """Shape, clock and binding independent of a particular TLC witness."""
    from .rings import MACHINES

    for j, machine in enumerate(MACHINES):
        alg = 2 + j % 2
        fn = hashlib.sha384 if alg == 2 else hashlib.sha512
        upper = (1 << 63) - 4

        def example(
            *,
            flag=0,
            change=True,
            want=False,
            clock=upper,
            epoch=2,
            unknown=False,
            observe=True,
        ):
            before, after = {"length": j}, {"length": j + int(change)}
            obs = [[alg, encode(p), fn(encode(p)).digest()] for p in (before, after)]
            fields = {
                "args": [],
                "before": before,
                "after": after,
                "cfg_sha256": "a" * 64,
                "tla_sha256": "b" * 64,
            }
            raw = encode(
                [
                    1,
                    clock,
                    epoch,
                    machine if not unknown else "Unregistered",
                    [flag, "Step"],
                    [alg, obs[0][2]],
                    [alg, obs[1][2]],
                    fields,
                ]
            )
            return 216, [raw, obs if observe else obs[:1]], want

        yield example(want=True)
        yield example(flag=1, change=False, want=True)
        yield example(flag=1)
        yield example(change=False)
        yield example(clock=upper + 1)
        yield example(clock=0)
        yield example(clock=0, epoch=1, want=True)
        yield example(epoch=0)
        yield example(unknown=True)
        yield example(observe=False)


def cases():
    yield from event_headers()
    yield from tree_census()
    yield from bonsai()
    yield from rotations()
    yield from derived_records()
    yield from redactions()
    yield from custody()
    yield from large_records()
    yield from fixed_width()
    yield from splice_dag()
    yield from head_trace()
    yield from policy_edits()
    yield from queue_history()
    yield from taint_history()
    yield from lockfiles()
    yield from page_admission()
