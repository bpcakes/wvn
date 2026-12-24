"""Executable boundary cases that distinguish the wire and the transition.

The pinned input is fixed. Keep failures of an architectural claim visible
even when the codec, signatures and the observed mathematical result agree.
"""

from . import core_wire as w
from .content_fixtures import preimage, observation
from .log_bytes import index
from .wire import encode, require


def first_landings(fixture, authority):
    """Check policy at the earliest logged window under BootstrapPolicy."""
    entries = w.canonical(fixture.frames[8])[3]
    members = {
        (m[1], key): raw
        for p, m in zip(fixture.packs, fixture.catalog, strict=True)
        for key, raw in index(p)[1].items()
        if key[2] in (1, 3, 13)
    }
    base = members["payroll", (*entries[1][2][1][4], 13)]
    defaults = w.canonical(base)
    require(
        defaults[1:3] == [[0], 1]
        and not defaults[5].items
        and dict(defaults[7].items)["main"][8:10] == [[], []],
        "BootstrapPolicy",
    )
    require([e[0] for e in entries] == ["acme", "payroll"], "landing roster")
    for e in entries:
        repo, tag, body = e
        window = body[1]
        (item,) = window[5]
        approval = w.canonical(item[1][0])
        present = repo == "acme"
        require(
            tag == 17
            and window[2:4] == [None, None]
            and approval[8] == ("usr_alice" if present else "usr_bob"),
            "first approval",
        )
        root = members[repo, (*item[4], 1)]
        policy = members[repo, (*window[4], 13)]
        roles = sorted(
            [
                [who.encode(), role]
                for r, who, role in authority.roles
                if r in (None, repo)
            ]
        )
        nodes = dict(w.canonical(root)[3])
        points = [
            observation(item[4][0], preimage(1, root)),
            observation(window[4][0], preimage(13, policy)),
        ]
        child = None
        if present:
            mode, (tree, *_) = nodes[".wvn"]
            child = members[repo, (*tree, 1)]
            file, (blob, storage, chunked, executable, n) = dict(w.canonical(child)[3])[
                "policy.cbor"
            ]
            require(
                mode == 2
                and file == 0
                and blob == storage
                and not (chunked or executable)
                and len(policy) == n
                and members[repo, (*blob, 3)] == policy,
                "compiled policy bytes",
            )
            points.extend(
                [observation(tree[0], preimage(1, child)), observation(blob[0], policy)]
            )
            require(len(w.canonical(policy)[5].items) == 3, "populated policy")
        else:
            require(".wvn" not in nodes and policy == base, "absent source")
        args = [encode(e), root, child, base, policy, roles, points]
        yield 302, args, [present, True, not present, True]
        yield 302, [*args[:5], [], points], [present, True, not present, not present]
        for k in range(len(points)):
            yield 302, [*args[:-1], points[:k] + points[k + 1 :]], None
        if present:
            # Preserve the owner and quorum while changing fields that
            # earlier projections did not bind to the bootstrap bytes.
            table = dict(defaults[7].items)
            branch = table["main"]
            for i, field in (
                (0, True),
                (1, True),
                (2, 12),
                (3, 5),
                (4, 1),
                (6, True),
                (7, True),
                (10, ["regen"]),
            ):
                alt = [*branch[:i], field, *branch[i + 1 :]]
                other = encode([*defaults[:7], {"main": alt}, *defaults[8:]])
                yield 302, [*args[:3], other, *args[4:]], None
            yield 302, [*args[:2], None, *args[3:]], None
            yield 302, [*args[:4], base, roles, points], None


def copy_size():
    from .log_fixtures import digest, named

    # A previous root has one long-path file. Reuse its contents and
    # CopyInfo in seven folders sharing the same 60,000-entry child.
    path = "/".join(["p" * 255] * 16)
    d = digest(b"x")
    fields = [d, d, False, False, 1]
    branch = [0, fields]
    for _ in range(16):
        raw = encode([1, False, False, [["p" * 255, branch]]])
        require(w.tree(w.canonical(raw)), "legitimate prior leaf")
        source = named("tree", raw)
        branch = [2, [source, False, False]]
    require(w.path(path) and len(path) == 4095, "old path")
    prose = encode([1, bytes(32), "Retain provenance", [], [], []])
    intent = encode([1, digest(prose), [], None])
    require(w.intent(w.canonical(intent)), "prior IntentRecord")
    revision = [
        1,
        "acme",
        "chg_prior",
        None,
        [],
        [0, {path: [0, [*fields, None, None]]}],
        source,
        named("intent", intent),
        True,
        1,
        None,
        ["writer", 0, "writer", None, None, "thread", None, None],
        1,
    ]
    prior = encode(revision)
    require(w.revision(w.canonical(prior)), "prior RevisionHeader")
    change = [0, [*fields, [named("rev", prior), path], None]]
    require(w.file_change(change), "copy shape")
    child = encode([1, False, False, [[f"{i:05d}", [0, fields]] for i in range(60000)]])
    require(len(child) < 50 << 20 and w.tree(w.canonical(child)), "child Tree")
    root = [
        1,
        False,
        False,
        [[f"d{i}", [2, [named("tree", child), False, False]]] for i in range(7)],
    ]
    require(
        w.tree(root) and 7 * (4 + 60000 * (8 + 5 + 80)) <= 256 << 20,
        "bounded DAG",
    )
    row = len(encode("d0/00000")) + len(encode(change))
    require(row == 4223 and 420000 * row > 70 * (24 << 20), "copy coverage")
    return row


def byte_limits():
    from .log_fixtures import incarnation

    # Size actual valid CBOR fields. The lower bound omits command
    # overhead, target digests and everything except the two arrays.
    for n in (1, 4, 23, 24, 64, 96, 123, 128):
        r = "r" * n
        for alg, width in w.DIGEST_SIZES.items():

            def key(i, tree):
                name = "trees" if tree else "data"
                suffix = ".wtpack" if tree else ".wdpack"
                return f"packs/{r}/{name}/{i:064x}-{incarnation(1, i)}{suffix}"

            def ref(i):
                return [r, key(i, False), 2, alg, [alg, i.to_bytes(width, "big")]]

            def metadata(i):
                length = 1024 + width + 17
                return [
                    key(i, True),
                    r,
                    [1, i.to_bytes(32, "big")],
                    [alg, i.to_bytes(width, "big")],
                    1,
                    alg,
                    4352 + length + 64,
                    1,
                    4352,
                    length,
                ]

            a, b = len(encode(ref(1))), len(encode(metadata(2)))
            require(
                w.retired_ref(ref(1)) and w.pack(metadata(2)), "admitted scalar rows"
            )
            for retired, added in [(1, 1), (255, 63), (256, 1), (256, 64)]:
                for count in (1, 7001, 262144):
                    cost = retired * a + added * (b - 6)
                    yield (
                        303,
                        [n, width, retired, added, count],
                        [a, b, 1024 + count * (17 + width), cost, cost > 262144],
                    )
            if n == 128 and width == 64:
                from .core_vectors import command

                # A 256-member target list with a full-width Repository
                # identifier needs more than the prose estimate in TOK-02.
                # Shape vectors use distinct keys, with no storage I/O.
                refs = [ref(i) for i in range(1, 257)]
                adds = [metadata(i) for i in range(257, 321)]
                targets = [[alg, i.to_bytes(width, "big")] for i in range(513, 769)]
                body = [r, targets, adds, refs, 0]
                cmd = command(20, body)
                require(
                    a == 441
                    and b == 488
                    and a * 65536 == 28901376
                    and 138 * 1024 < len(cmd[0]) == 161695 <= 162992,
                    "bounded command with maximal lists",
                )
                yield 204, [encode([r, 20, [*body[1:], [cmd]]])], 20
                for position, change in (
                    (1, targets + [[alg, bytes(width)]]),
                    (2, adds + [metadata(321)]),
                    (2, []),
                    (3, refs + [ref(322)]),
                    (3, []),
                ):
                    altered = list(body)
                    altered[position] = change
                    vote = command(20, altered)
                    require(len(vote[0]) < 262144, "cardinality alone")
                    yield 204, [encode([r, 20, [*altered[1:], [vote]]])], None
    for args in (
        [0, 32, 1, 1, 1],
        [129, 32, 1, 1, 1],
        [4, 24, 1, 1, 1],
        [4, 32, 257, 64, 1],
        [4, 32, 256, 65, 1],
        [4, 32, 0, 1, 1],
        [4, 32, 1, 0, 1],
        [4, 32, 1, 1, 262145],
    ):
        yield 303, args, None

    # Every name has 16 components of 255 bytes. Deny sets are strictly
    # increasing along the chain. Count the common minimum only.
    names = ["/".join([f"{i:03d}" + "p" * 252] + ["p" * 255] * 15) for i in range(212)]
    require(w.openings([[[None], names[:n]] for n in range(208, 213)]), "opening size")
    for n in (208, 212):
        paths = encode(names[:n])
        for batch in (63, 64):
            size = 16 * batch * 5 * n * 4095
            yield 337, [16, batch, 5, paths], [size, size < 2**32]
    yield 337, [16, 64, 5, encode(names[:2][::-1])], None
    require(16 * 64 * 5 * 208 * 4095 > 2**32 - 1, "frame size")
    require(copy_size() * 420000 > 256 << 20, "copy set must be rejected")

    # Count and byte boundaries are distinct even for equal-length keys.
    def run(n, v):
        return [True, n, v]

    yield 282, [65537, 1, [[run(65536, 95), [4]], [[95], []]]], True
    yield 282, [65537, 1, [[run(65535, 95), [4]], [[95, 95], []]]], False
    yield 282, [65537, 1, [[run(65537, 95), [4]]]], False
    yield 282, [0, 65537, [[[], run(65536, 19)], [[], [19]]]], True
    yield 282, [0, 1, [[[], [25165819]]]], True
    yield 282, [0, 1, [[[], [25165820]]]], False
    yield 282, [1, 1, [[[25165819], []], [[], [16846861]]]], True
    yield 282, [1, 1, [[[44], []], [[], [47]]]], False


def symbol_slices():
    """Exercise exact coordinates and an out-of-range file without allocating it."""
    from blake3 import blake3
    from .log_fixtures import digest, xof

    gear = int.from_bytes(xof(b"wvn-fastcdc-gear-v1\0 ")[:8], "little")
    fp = 0
    for _ in range(64):
        fp = (fp * 2 + gear) % (1 << 64)
    require(
        gear == 0xB673259A53FE298F
        and (fp * 2 + gear) % (1 << 64) == fp
        and fp & 0x003FD90F03530000
        and fp & 0x0007D90F03530000,
        "4 MiB forced space cuts",
    )
    block, tail = b" " * (1 << 22), b"fn f() {}\n"
    blob = blake3()
    for _ in range(1024):
        blob.update(block)
    blob.update(tail)
    size = 1024 * len(block)
    descriptor = [
        1,
        [1, blob.digest()],
        size + len(tail),
        [[digest(block), len(block)]] * 1024 + [[digest(tail), len(tail)]],
    ]
    require(w.chunks(descriptor) and size == 1 << 32, "admitted chunk manifest")
    yield 213, [encode(descriptor)], True

    def symbol(i, name="f", path="src.rs", k=0):
        return [path, name, k, i, i + len(name.encode())]

    def sample(rows, start=0, prev=None, idx=None):
        value = [1, digest(b"revision"), start // 65536 if idx is None else idx, rows]
        structural = w.symbols(value)
        raw = encode(value)
        yield 227, [12, raw], structural
        keys = [
            (p, a, b, k, name) for p, name, k, a, b in ([prev] if prev else []) + rows
        ]
        ok = (
            structural
            and start == value[2] * 65536
            and (prev is None) == (start == 0)
            and (prev is None or w.symbols([1, value[1], 0, [prev]]))
            and keys == sorted(keys)
            and all(a <= b for _, a, b, _, _ in keys)
        )
        yield 304, [start, encode(prev), raw], ok

    yield from sample([symbol(size + 3)])
    yield from sample([symbol(size - 2)])
    yield from sample([symbol(size - 1)])
    yield from sample([symbol(3, "a" * 1025)])
    yield from sample([symbol(3, "a" * 1024)])
    yield from sample([["src.rs", "f", 0, 7, 1]])
    x, y = symbol(65535 * 16), symbol(65536 * 16)
    yield from sample([y], 65536, x)
    yield from sample([x], 65536, y)
    yield from sample([x], 65536)
    yield from sample([y], 65535, x)
    yield from sample([y], 65536, x, 0)
    yield from sample([y], 65536, symbol(size))
    yield from sample([y], (2**32 - 1) * 65536, x)
    yield from sample([y], 2**48, x)
    ordered = [symbol(8, "z", "a.rs"), symbol(8, "a", "a.rs", 1), symbol(0, "a", "z")]
    yield from sample(ordered)
    yield from sample(ordered[::-1])


def column_measures(fixture):
    """Compare canonical page bytes, measured row widths and page statistics."""

    def page(i, rows, ds, *, good=True):
        raw = encode([1, i, rows, ds])
        if not good:
            return 322, [raw], None
        e = [len(encode(k)) + len(encode(rows[k])) for k in sorted(rows)]
        d = [len(encode(x)) for x in ds]
        return 322, [raw], [len(raw), e, d]

    published = {
        raw
        for pack in fixture.packs
        for key, raw in index(pack)[1].items()
        if key[2] == 14
    }
    require(published, "published ScopeManifestPages")
    for raw in sorted(published):
        _, i, entries, ds = w.canonical(raw)
        probe = page(i, dict(entries.items), ds)
        require(probe[1] == [raw], "scope page round trip")
        yield probe

    long_path = "/".join(["p" * 255] * 16)
    for i in (0, 23, 24, 63):
        yield page(i, {}, [[None, []]])
        for alg, width in enumerate((32, 48, 64), 1):
            for value in (
                0,
                23,
                24,
                255,
                256,
                65535,
                65536,
                2**32 - 1,
                2**32,
                2**63 - 2,
            ):
                leaf = [0, [[alg, b"x" * width], value % 2 == 0, value]]
                # The raw UTF-8 order here differs from CBOR map key order.
                yield page(
                    i,
                    {"z": [1, [b"\x00"]], "aa": leaf, "é": [2, [[0, b"\xff" * 20]]]},
                    [[None, ["aa", "z", "é"]]],
                )
        for n in (1, 23, 24, 255, 256, 4095, 4096):
            yield page(i, {long_path: [1, [b"s" * n]], "q": [2, [[1, bytes(32)]]]}, [])
        for n in (1, 23, 24, 255, 256, 1024):
            names = [f"child-{j:04d}" for j in range(n)]
            yield page(i, {}, [[long_path, names]])
        for entry in (
            [1, [b""]],
            [1, [bytes(4097)]],
            [2, [[1, bytes(20)]]],
            [2, [[0, bytes(32)]]],
            [0, [[3, bytes(32)], True, 0]],
            [0, [[3, bytes(64)], False, 2**63 - 1]],
            [0, [[3, bytes(64)], 1, 1]],
            [3, []],
        ):
            yield page(i, {"x": entry}, [], good=False)
        for directory in (
            [None, ["a", "a"]],
            [None, ["b", "a"]],
            [None, ["á" * 128]],
            ["", []],
        ):
            yield page(i, {}, [directory], good=False)
    yield page(64, {}, [[None, []]], good=False)


def edit_pages(fixture):
    """Compare ChangePlanner with independent exhaustive splits."""
    from .wire import lead

    page = 24 << 20

    # Independent reference, allowing any shorter prefix on a page. For
    # each start position it suffices to retain the lowest reachable page
    # index because encoded integer widths are monotone.
    def possible(costs):
        n = len(costs)
        best = [0] + [65] * n
        for start in range(n):
            if best[start] >= 64:
                continue
            used = 2 + len(encode(best[start]))
            for stop in range(start + 1, min(n, start + 65536) + 1):
                used += costs[stop - 1]
                if used + len(lead(5, stop - start)) > page:
                    break
                best[stop] = min(best[stop], best[start] + 1)
        return best[-1] <= 64 and sum(costs) <= (256 << 20)

    for p in fixture.packs:
        for (_, _, kind), raw in index(p)[1].items():
            if kind == 15:
                edits = dict(w.canonical(raw)[2].items)
                costs = [len(encode(k)) + len(encode(edits[k])) for k in sorted(edits)]
                yield 325, [costs], possible(costs)
    for count in (0, 1, 2, 23, 24, 25, 63, 64, 65, 66, 100, 128, 129):
        for row in (1, 4223, page // 2 - 2, page - 5, page - 4, page - 3):
            values = [row] * count
            yield 325, [values], possible(values)
        for t in (0, 23, 24, 63):
            values = [page - 8] * t + [page - 1000, 994, 2] * count
            yield 325, [values], possible(values)
    # Uniform exact capacity tests include a real 420,000-edit budget
    # without allocating the 1.77 GB map inside a test process.
    for width in (256, 257, 4096, 4223):
        at = (256 << 20) // width
        for count in (at - 1, at, at + 1):
            yield 325, [[True, count, width]], count * width <= (256 << 20)
    yield 325, [[True, 420000, 4223]], False
    yield 325, [[True, 1048577, 1]], False


def projected_lengths(fixture):
    from .wire import lead

    names = [b"acme", b"payroll", b"web"]

    def trial(fixed, width, rows):
        def size(scope):
            return fixed + sum(
                n + 2 if scope is None or k in (None, scope) else 11 + 2 * width
                for k, n in rows
            )

        values = [size(s) for s in (None, b"", *names)]
        require(all(k in (None, *names) for k, _ in rows), "all declared classes")
        return 326, [fixed, width, rows, names], [max(values) <= 16 << 20, values]

    streams = list(fixture.streams)
    for raw in fixture.frames:
        h, k, s, entries = w.canonical(raw)
        digest = w.canonical(h)[7]
        overhead = (
            len(lead(4, 4))
            + sum(len(encode(x)) for x in (h, k, s))
            + len(lead(4, len(entries)))
        )
        rows = [[e[0].encode() if e[0] else None, len(encode(e))] for e in entries]
        case = trial(overhead, len(digest[1]), rows)
        observed = []
        for i, stream in enumerate(streams):
            n = int.from_bytes(stream[:4], "big")
            observed.append(n)
            streams[i] = stream[n + 4 :]
        require([case[2][1][0], *case[2][1][2:]] == observed, "exact frame prefixes")
        yield case
    require(not any(streams), "frame stream exhausted")
    for width in (32, 48, 64):
        for n in (1, 23, 24, 63, 64):
            cells = [[names[i % 3] if i % 4 else None, 6 + i * 3] for i in range(n)]
            highest = max(trial(0, width, cells)[2][1])
            for diff in (-1, 0, 1):
                yield trial((16 << 20) - highest + diff, width, cells)
        yield trial(140, width, [[b"acme", 16777024], [b"payroll", 40]])
    yield trial(140, 32, [[b"acme", 8000000], [b"payroll", 8777076]])

    def page(i, *sizes):
        total = 2 + len(encode(i))
        valid = 0 <= i < 65536
        for xs in sizes:
            if xs and xs[0] is True:
                _, n, width = xs
                total += len(lead(4, n)) + n * width
            else:
                n = len(xs)
                total += len(lead(4, n)) + sum(xs)
            valid &= n <= 65536
        return 327, [i, *sizes], [total, valid and total <= 16 << 20]

    for ps in fixture.pages:
        for raw in ps:
            _, i, *cols = w.canonical(raw)
            case = page(i, *([len(encode(v)) for v in column] for column in cols))
            require(case[2] == [len(raw), True], "metadata page prefix")
            yield case
    for i in (0, 23, 24, 65535, 65536):
        for n in (0, 1, 23, 24, 65536, 65537):
            for size in (160, 441, 442):
                yield page(i, [], [], [True, n, size])
        for offset in (-1, 0, 1):
            yield page(i, [(16 << 20) - 5 - len(encode(i)) + offset], [], [])
    require(65536 * 441 > (20 << 20), "reference column size")


def long_target():
    return b"/".join([b"x" * 240] * 16)


def change_limit():
    """Disjoint sets of fixed-width paths. Encoded and decoded orders
    agree. Page size includes both array and map headers.
    """
    from .wire import lead

    def width(path, row):
        require(w.path(path) and w.file_change(row), "file-change shape")
        return len(encode(path)) + len(encode(row))

    cheap = width("d00/f00000", [4, []])
    heavy = width("d63/f16383", [1, [b"x" * 1024, None]])
    require((cheap, heavy) == (14, 1042), "pair bytes")
    count = 1 << 20
    cap = 1 << 28
    page = 24 << 20

    def split(runs):
        if sum(n for n, v in runs) > count or sum(n * v for n, v in runs) > cap:
            return None
        pages = []
        n = used = 0
        for rows, v in runs:
            while rows:
                lo, hi = 0, min(65536 - n, rows)
                fixed = 2 + len(encode(len(pages)))
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if fixed + len(lead(5, n + mid)) + used + mid * v > page:
                        hi = mid - 1
                    else:
                        lo = mid
                used += lo * v
                n += lo
                rows -= lo
                if rows:
                    require(n > 0, "row cannot fit")
                    pages.append([n, used])
                    n = used = 0
        if n:
            pages.append([n, used])
        return pages

    full = [[60 * 16384, cheap], [4 * 16384, heavy]]
    layout = split(full)
    require(
        len(layout) == 18
        and layout[-1][0] == 17234
        and sum(n for _, n in layout) == 82051072,
        "18 sorted pages",
    )
    yield 342, [full], layout
    # Reach the proved maximum. Group the last 65,536 keys into
    # sixteen directories so that each immediate Tree fits in a member.
    long = width("d75/f04095", [1, [long_target(), None]])
    tight = [[60 * 16384, cheap], [16 * 4096, long]]
    pages = split(tight)
    require(
        long == 3873
        and [n for n, _ in pages] == [65536] * 15 + [6497] * 10 + [566]
        and sum(v for _, v in pages) == 267583488,
        "26 sorted pages",
    )
    yield 342, [tight], pages
    # Finely interleave the row classes instead. The feasibility claim
    # depends on whether the page keys have to be globally ordered.
    runs = [[61440, cheap], [4096, heavy]] * 16
    require(len(split(runs)) == 16, "interleaved pages")
    yield 342, [runs], split(runs)
    for pages in (0, 1, 7, 15):
        for size in (1, 24, 100000):
            runs = [[65536 * pages, cheap], [2500, size]]
            yield 342, [runs], split(runs)
    for over in (0, 1):
        a, b = divmod(cap, 100000)
        runs = [[a, 100000], [1, b + over]]
        yield 342, [runs], split(runs)
    yield 342, [[[1048577, cheap]]], None
    yield 342, [[]], []


def inventory_scale():
    """Replay both greedy schedules over run lengths, without large allocations.

    One RedactContent per 256 redactions, each replacing one DataPack by
    a TreePack containing that pack's raw 13,568-byte .widx. Count the
    corresponding reference in every case. Only CBOR dimensions matter.
    """
    cap = 1 << 24
    width = 65536

    def header(n):
        return 1 if n < 24 else 2 if n < 256 else 3 if n < 65536 else 5

    def fill(rows, width_bytes, room):
        n = min(width, rows)
        # Select the largest count in each possible header width.
        for minimum, head in ((65536, 5), (256, 3), (24, 2), (0, 1)):
            x = min(n, (room - head) // width_bytes)
            if x >= minimum:
                require(header(x) == head, "row count header")
                return x, head + width_bytes * x
        raise AssertionError("missing column header")

    def tail(data, erased):
        trees = refs = 1 << 24
        page = 1
        while trees or refs or erased or data:
            # At most one 209-byte DataPack precedes the TreePacks.
            packs = min(trees + data, width)
            body = 2 + header(page) + header(packs) + 207 * packs + 2 * data
            reds, cost = fill(erased, 47, cap - body - 1)
            retired, suffix = fill(refs, 160, cap - body - cost)
            require(
                reds == min(erased, width)
                and retired >= min(refs, 818)
                and body + cost + suffix <= cap,
                "inventory tail progress",
            )
            trees -= packs - data
            data = 0
            erased -= reds
            refs -= retired
            page += 1
        return page

    def first(packed):
        return fill(width, 47, cap - 2 - header(0) - header(width) - packed - 1)[0]

    full = first(198 + 206 + (width - 2) * 209)
    filtered = first(206 + (width - 1) * 209)
    require((full, filtered) == (width, width - 1), "redaction displacement")
    totals = tail(1, width**2 - full), tail(0, width**2 - filtered)
    require(totals == (65536, 65537), "greedy subset counterexample")
    return totals


def inventory_rows():
    """Measure rows against raw Pack bytes as well as schema-only fixtures."""
    from .log_fixtures import pack, incarnation, digest, xof
    from .log_bytes import physical

    def measured(repo, serial, entries):
        raw, meta = pack(repo, incarnation(1, serial), entries)
        fields, members = index(raw)
        require(
            w.pack(meta)
            and fields == meta[2:]
            and len(entries) == len(members)
            and physical(meta) == (1, serial),
            "inventory Pack round trip",
        )
        return raw, meta

    def data(repo, serial, count, size):
        raws = [xof(encode([serial, k]), size) for k in range(count)]
        return measured(repo, serial, [(digest(bs), 3, bs) for bs in raws])

    r = "zzzz"
    _, foreign = data("a", 1, 1, 13)
    _, short = data(r, 2, 1, 1021)
    _, wide = data(r, 3, 32, 1997)
    before, old = data(r, 4, 256, 61)
    directory = before[old[8] : -64]
    require(len(directory) == 13568, "retired directory length")
    _, archive = measured(r, 5, [(old[3], 16, directory)])
    retired = [r, old[0], old[4], old[5], old[3]]
    erased = [[r, [alg, h], 65536] for alg, h, _ in index(before)[1]]
    require(w.retired_ref(retired) and len(erased) == 256, "retired row")
    widths = [len(encode(x)) for x in (foreign, short, wide, archive, retired)]
    require(
        widths == [198, 206, 209, 207, 160]
        and all(len(encode(x)) == 47 for x in erased),
        "physical inventory widths",
    )
    require([m[8] for m in (foreign, short, wide)] == [16, 1024, 64000], "Pack offsets")
    return widths


def inventory_cases():
    """Greedy filling of three columns and rewrite supplier preflight."""
    inventory_scale()
    inventory_rows()
    empty = [[], [], []]
    small = [[[209], [47], [160]]]
    cap = 1 << 24
    width = 65536
    yield 362, [[]], False
    yield 362, [[empty]], True
    yield 362, [[empty, empty]], False
    yield 362, [[*small, empty]], False
    yield 362, [small], True
    # Fewer early rows cannot be hidden behind another column or a
    # subsequent page whose first column happens to be empty.
    for i, cost in enumerate((209, 47, 160)):
        last = empty.copy()
        last[i] = [cost]
        for n in (65535, 65536, 65537):
            first = empty.copy()
            first[i] = [True, n, cost]
            yield 362, [[first, last]], n == 65536
        middle = [[209], [], []] if i else [[], [47], []]
        yield 362, [[last, middle, last]], False
    # A full pack column has priority even if the current redaction
    # would block the following pack after it was appended.
    yield 362, [[[[cap - 54], [47], []], [[47], [], []]]], False
    for i in range(3):
        for delta in (-1, 0, 1):
            page = empty.copy()
            page[i] = [cap - 6 + delta]
            yield 362, [[page]], delta <= 0
    # Exact first pages of the compressed 2^32-redaction witness. A
    # two-page prefix suffices to check which column pays the lost row.
    first = [False, [198, 206], width - 2, 209]
    projected = [False, [206], width - 1, 209]
    tombs = [True, width, 47]
    refs = [True, width, 160]
    local_page = [projected, [True, width - 1, 47], []]
    yield 362, [[[first, tombs, []], [[209], tombs, refs]]], True
    yield 362, [[[projected, tombs, []], [[], tombs, refs]]], False
    yield 362, [[local_page, [[], tombs, refs], [[], [47], []]]], True
    for miss in (1, 2):
        bad = [projected, [True, width - 1 - miss, 47], []]
        yield 362, [[bad, [[], tombs, refs]]], False

    def before(request, ok, *, size=16000, siblings=(), full=small, local=small):
        return 363, [request, list(siblings), 140, 32, size, full, local], ok

    red = [[256, [262144] * 64], 64, 256]
    cons = [None, 128, 256]
    for request in (red, cons):
        yield before(request, True)
        yield before(request, True, size=cap - 142)
        yield before(request, False, size=cap - 141)
        yield before(request, False, local=[empty, empty])
        yield before(request, False, full=[empty, empty])
        yield before([request[0], request[1] + 1, 256], False)
        yield before([request[0], request[1], 257], False)
        yield before(request, request == cons, siblings=[[b"r", 121]])
    for commands in ([], [0], [262145], [1] * 65):
        yield before([[1, commands], 1, 1], False)
    for n in (0, 1, 255, 256, 257):
        yield before([[n, [5500]], 1, 1], 1 <= n <= 256)
    yield before([None, 0, 0], True)
    yield before(cons, False, siblings=[[b"r", 51]] * 64)
    yield before(cons, True, siblings=[[b"r", 51]] * 63)
    yield before([[1, [1]], 0, 1], False)
    yield before([[1, [1]], 1, 0], False)


def literal_inventory():
    """Encode the first greedy page twice. Do not materialize 2^32 rows."""
    import runpy
    from . import review, VECTORS
    from .log_fixtures import incarnation

    review.check_scope(review.load())
    api = runpy.run_path(str(VECTORS))
    dump = api["cbor_encode"]

    def pack_row(repo, i, offset, count):
        h = i.to_bytes(32, "big")
        key = f"packs/{repo}/data/{h.hex()}-{incarnation(1, i)}.wdpack"
        length = 1024 + 49 * count
        return [
            key,
            repo,
            [1, h],
            [1, (i + 1).to_bytes(32, "big")],
            2,
            1,
            offset + length + 64,
            count,
            offset,
            length,
        ]

    width = 65536
    r = "zzzz"
    # Structural metadata at the packet-length boundary. These widths
    # depend only on field sizes. No underlying payload hash is assumed.
    packs = [pack_row("a", 1, 16, 1), pack_row(r, 2, 1024, 1)]
    packs.extend(pack_row(r, i, 64000, 32) for i in range(3, width + 2))
    reds = [[r, [1, i.to_bytes(32, "big")], 65536 + i // 256] for i in range(width)]
    require(
        [len(dump(x)) for x in packs[:3] + reds[:1]] == [198, 206, 209, 47],
        "CBOR widths",
    )
    require(all(w.pack(x) for x in packs), "pack fields")
    require([x[0] for x in packs] == sorted(x[0] for x in packs), "key order")

    def measure(p, e):
        page = [1, 0, p, e, []]
        encoded = dump(page)
        require(encode(page) == encoded, "independent page encoding")
        return len(encoded)

    full = measure(packs[:width], reds)
    moved = measure(packs[1:], reds)
    filtered = measure(packs[1:], reds[:-1])
    require((full, moved, filtered) == (16777216, 16777227, 16777178), "first page")
    require(width**2 - (width - 1) > (width - 1) * width, "one excess redaction")
    return full, moved, filtered


def literal_change_pages():
    """Optional full-size check against the pinned file-change codec.

    The regular native corpus uses run lengths. This probe constructs
    every key, checks the Tree dimensions, and reopens every emitted map.
    """
    import hashlib
    import runpy
    from . import VECTORS, review

    review.check_scope(review.load())
    api = runpy.run_path(str(VECTORS))
    dump, load = api["cbor_encode"], api["cbor_decode"]

    def digest(domain, payload):
        return [2, hashlib.sha384(domain + payload).digest()]

    def trees(first, dirs, size, target):
        # One shared child per root. Charge the child at each occurrence.
        child = dump(
            [1, False, False, [[f"f{i:05}", [1, [target]]] for i in range(size)]]
        )
        key = digest(b"wvn-tree-v1\0", child)
        root = dump(
            [
                1,
                False,
                False,
                [
                    [f"d{i:02}", [2, [key, False, False]]]
                    for i in range(first, first + dirs)
                ],
            ]
        )
        leaves = size * dirs
        charge = leaves * (10 + len(target)) + dirs * (3 + size * 6) + 3 * dirs
        require(max(len(child), len(root)) < (24 << 20), "child or root too large")
        require(
            len(load(child)[3]) == size and len(load(root)[3]) == dirs, "Tree sizes"
        )
        require(
            leaves <= (1 << 20)
            and dirs + 1 <= (1 << 20)
            and charge + 32 * (dirs + 1) <= (256 << 20),
            "expanded Tree budget",
        )

    def verify(target, dirs, want):
        size = 65536 // dirs
        trees(60, dirs, size, target)
        deleted = [4, []]
        added = [1, [target, None]]
        rows = [(f"d{d:02}/f{i:05}", deleted) for d in range(60) for i in range(16384)]
        rows.extend(
            (f"d{d:02}/f{i:05}", added)
            for d in range(60, 60 + dirs)
            for i in range(size)
        )
        ids, pages = api["pack_file_change_set"](rows, 2)
        require(
            ids == [1, [digest(b"wvn-fc-page-v1\0", x) for _, x in pages]], "page list"
        )
        observed = []
        prior, position = b"", 0
        for page_index, (key, raw) in enumerate(pages):
            require(
                key == ids[1][page_index] and len(raw) <= 24 << 20, "page ID or budget"
            )
            version, seq, entries = load(raw)
            n = len(entries.items)
            require(
                version == 1 and seq == page_index and 0 < n <= 65536,
                "FileChangePage header",
            )
            require(
                list(entries.items) == rows[position : position + n],
                "file-change recovery",
            )
            total = 0
            for name, row in entries.items:
                encoded = dump(name)
                require(len(name) == 10 and prior < encoded, "ordered file-change keys")
                prior = encoded
                total += len(encoded) + len(dump(row))
            observed.append([n, total])
            position += n
        require(
            position == len(rows) == 1 << 20 and observed == want,
            "literal change layout",
        )
        print(
            f"PASS {position:,} ordered changes  {sum(s for _, s in observed):,} pair bytes, {len(pages)} pages",
            flush=True,
        )

    trees(0, 60, 16384, b"t")
    layouts = {tuple(map(tuple, runs)): want for _, (runs,), want in change_limit()}
    verify(b"/".join([b"x" * 204] * 5), 4, layouts[((983040, 14), (65536, 1042))])
    verify(long_target(), 16, layouts[((983040, 14), (65536, 3873))])


if __name__ == "__main__":
    literal_change_pages()
    print(
        "PASS first inventory page, repacked trial and filtered cut",
        literal_inventory(),
    )
