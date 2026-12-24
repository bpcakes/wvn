"""Signed PS-WIRE-LOG-05 group, landing and filtered-prefix controls."""

from copy import deepcopy
from itertools import permutations, product

from . import core_wire as w
from .access_matrix import checked
from .branch_vectors import Branch
from .consumer_vectors import pinned
from .log_fixtures import incarnation, named, signed_branch
from .wire import encode, require


def group_specs(number, addresses, *, salts=None, algorithms=None):
    """Assemble independent canonical member and group hash observations."""
    g = incarnation(1, number)
    if salts is None:
        salts = [bytes([i + 1]) * 32 for i in range(len(addresses))]
    if algorithms is None:
        algorithms = [1] * len(addresses)
    payloads = [b"M" + salt + encode(list(key)) for salt, key in zip(salts, addresses, strict=True)]
    tags = [named("coland", msg, alg) for msg, alg in zip(payloads, algorithms, strict=True)]
    group = b"G" + encode([g, sorted(tags, key=encode)])
    domain = b"wvn-coland-v1\0"
    obs = [[tag[0], domain + msg, tag[1]] for msg, tag in zip(payloads, tags, strict=True)]
    specs = []
    for salt, alg in zip(salts, algorithms, strict=True):
        d = named("coland", group, alg)
        specs.append([g, salt, len(tags), d])
        obs.append([alg, domain + group, d[1]])
    return specs, obs


def wire(rows):
    return list(map(encode, rows))


def paired_commands(b, entries):
    addresses = [(r, "main", body[0]) for r, t, body in entries[4] if t == 10]
    require([a[0] for a in addresses] == ["acme", "payroll"], "paired publications")

    def build(n):
        specs, _ = group_specs(900 + n, addresses)
        out = []
        for (r, br, change), g in zip(addresses, specs, strict=True):
            rev = next(x[1] for repo, tag, x in entries[4] if repo == r and tag == 10)
            b.repo = r
            op = [0, [n, br, change, rev, None, g]]
            out.append(b.client(16, [op], f"queue_{r}_{n}"))
        return out

    leaves, clears = [], []
    for r, br, change in addresses:
        b.repo = r
        leaves.append(b.client(16, [[1, [br, change]]], "queue_" + r + "_0"))
        clears.append(b.client(11, [change, 2], "queue_" + r + "_clear"))
    return build(1), leaves, clears, build(2)


def replay(repo, blocks, expected, obs=()):
    steps = [[wire(xs) for xs in block] for block in blocks]
    return 398, [repo.encode(), steps, list(obs)], expected


def observation(count, live, spent=()):
    return [True, count, list(range(1, count + 1)), list(live), [s.encode() for s in spent]]


def fenced(q, incoming, *, exits=(), joins=(), windows=(), allowed, before, after):
    """Compare the shared read with the complete queue admission test."""
    block = [wire(exits), wire(joins), wire(windows)]
    require(not allowed or before == after, "admission changed under the fence")
    return 394, [wire(q), encode(incoming), block], [allowed, before, after]


def alternatives(first):
    """All membership and authentication bytes here pass through the native decoder."""
    for size, alg in product((2, 3, 8, 15, 16), (1, 2, 3)):
        members = [(f"r{i}", f"main/{i}", f"c{i}") for i in range(size)]
        specs, obs = group_specs(1000 + size, members, algorithms=[alg] * size)
        tags = [[a[0], a[2]] for a in obs[:size]]
        for i in {0, size - 1}:
            row = deepcopy(first[0])
            r, branch, change = members[i]
            row[0] = r
            row[2][0][1][1:4] = [branch, change, [alg, bytes({1: 32, 2: 48, 3: 64}[alg])]]
            row[2][0][1][5] = specs[i]
            raw = encode(row)
            for values in (tags, tags[::-1], tags[1:] + tags[:1]):
                yield 391, [raw, values], [obs[i][1], obs[-1][1]]
            for values in ([], tags[:1], tags * 17, [[1, bytes(31)], tags[1]]):
                yield 391, [raw, values], None
    # Mixed default algorithms must sort by the encoded Digest including
    # its tag. Compare every member with each of the six input orders.
    addresses = [(f"team{i}", "main", f"c{i}") for i in range(3)]
    for algs in permutations([1, 2, 3]):
        specs, obs = group_specs(988, addresses, algorithms=algs)
        tags = [[a, raw] for a, _, raw in obs[:3]]
        for j, (r, branch, name) in enumerate(addresses):
            row = deepcopy(first[0])
            row[0] = r
            row[2][0][1][1:] = [branch, name, tags[j], None, specs[j]]
            for perm in permutations(tags):
                yield 391, [encode(row), list(perm)], [obs[j][1], obs[j+3][1]]
    for index, value in ((0, "."), (1, bytes(31)), (1, bytes(33)), (2, 1),
                         (2, True), (2, 17), (3, [2, bytes(48)])):
        row = deepcopy(first[1])
        row[2][0][1][5][index] = value
        yield 391, [encode(row), [[1, bytes(32)]] * 2], None
    for bad in ([incarnation(1, 1), 2], None, []):
        row = deepcopy(first[0])
        row[2][0][1][5] = bad
        yield 391, [encode(row), [[1, bytes(32)]] * 2], None


def cases(tool, temp, base, *, probe=True):
    entries = [w.canonical(raw)[3] for raw in base.frames[:9]]
    b = Branch(tool, temp, base)
    first, exits, clear, again = paired_commands(b, entries)
    yield from alternatives(first)
    addresses = [(e[0], *e[2][0][1][1:3]) for e in first]
    _, obs = group_specs(901, addresses)
    windows = entries[8]
    require(all(w.entry(e) for e in first + windows), "opening records")
    # The two landing entries consume the same group. A third Repository
    # only observes it through the separate global group-ID test.
    for same_group, reversed_slots in product((False, True), repeat=2):
        ws = windows[::-1] if reversed_slots else windows
        external = deepcopy(first[0])
        external[0] = "web"
        external[2][0][1][2] = "side"
        if not same_group:
            external[2][0][1][5] = again[0][2][0][1][5]
        yield fenced(first, external, windows=ws, allowed=not same_group,
                     before=True, after=not same_group)
        # Another Repository may edit a local row without consuming G.
        other = [exits[0], clear[1]]
        yield fenced(first, external, exits=other[::-1] if reversed_slots else other, allowed=True,
                     before=True, after=True)
        yield fenced([], external, joins=first[::-1] if reversed_slots else first, allowed=True,
                     before=True, after=True)
    b.repo = "payroll"
    split = [windows[0], b.client(17, [incarnation(1, 905), windows[1][2][1]], "split")]
    denial = ("ERR_INCOMPLETE_COLAND_GROUP: co_land_group requires 2 distinct repositories "
              "co-landing in one frame with matching landing_group_id")
    bad = deepcopy(first)
    op = bad[1][2][0]
    op[1][-1][1] = b"\xff" * 32
    bad[1] = b.client(16, [op], "wrong_nonce")
    mismatch = "ERR_COLAND_GROUP_MISMATCH: co-landed partners disagree with cryptographic CoLandGroupSpec.group_commit"
    for pair, tail, reason in ((first, windows, None), (first, windows[:1], denial),
                               (first, split, denial), (bad, windows, mismatch)):
        suffix = [(1230, pair), (1260, entries[6]), (1275, entries[7]), (1290, tail)]
        signed = signed_branch(base, 6, suffix, b.media, b.requests, b.alice, b.writer)
        events = [w.canonical(raw)[3] for raw in signed.frames]
        require(events[6:] == [es for _, es in suffix], "signed landing suffix")
        yield 312, [checked(events)], True
        if probe:
            for i in (range(4) if not reason else (0,)):
                require(pinned(temp, signed, i, denial=reason) == (reason is None), "group replay")
        for q, ws in product(permutations(pair), permutations(tail)):
            yield 390, [wire(q), wire(ws), obs], not reason

    for j in range(len(obs)):
        missing = [v for k, v in enumerate(obs) if j != k and v != obs[j]]
        yield 390, [wire(first), wire(windows), missing], False
        mutated = deepcopy(obs)
        mutated[j][2] = bytes(32)
        yield 390, [wire(first), wire(windows), mutated], False

    # Count and attestation are the only foreign inputs to filtered checks.
    for own, landing in zip(first, windows, strict=True):
        r = own[0].encode()
        for width in (2, 3, 8, 15, 16):
            row = deepcopy(own)
            row[2][0][1][5][2] = width
            for n in sorted({0, width - 2, width - 1, width, 63, 64}):
                for trust in (True, False):
                    args = [r, wire([row]), wire([landing]), n, trust]
                    yield 397, args, trust and width - 1 <= n < 64
        solo = deepcopy(own)
        solo[2][0][1][5] = None
        auto = deepcopy(landing)
        auto[2][-1] = [2, []]
        stale = deepcopy(solo)
        stale[2][0][1][3] = [1, bytes(32)]
        for q, allowed in (([], False), ([solo], True), ([stale], False)):
            yield 397, [r, wire(q), wire([auto]), 0, True], allowed
            yield 390, [wire(q), wire([auto]), []], allowed
            yield 390, [wire(q), wire([landing]), []], True


        # Operation 398 observes queue authority, independently of the
        # active branch's auto_land bit and all other landing predicates.
        # An empty block is the queue projection of an unrelated frame.
        drop = next(row for row in exits if row[0] == own[0])
        b.repo = own[0]

        def join(n, branch):
            fields = deepcopy(solo[2][0])
            fields[1][:2] = [n, branch]
            entry = b.client(16, [fields], f"solo_{b.repo}_{n}_{branch}")
            return [], [entry], []

        begin, fresh, other = join(1, "main"), join(2, "main"), join(2, "other")
        ended = ([drop], [], [])
        writer = ([], [], [auto])
        direct = ([], [], [landing])
        yield replay(own[0], [begin, writer], observation(1, []))
        for gap in (0, 1, 7, 64):
            prefix = [begin, ended] + [([], [], [])] * gap
            yield replay(own[0], prefix, observation(1, []))
            yield replay(own[0], [*prefix, writer], None)
            yield replay(own[0], [*prefix, direct], observation(1, []))
            yield replay(own[0], [*prefix, begin, writer], None)
            yield replay(own[0], [*prefix, other, writer], None)
            yield replay(own[0], [*prefix, fresh, writer], observation(2, []))

    # Order comes from the actual window, not queue position or caller mode.
    tree = deepcopy(windows)
    rows = tree[0][2][1][5]
    child = deepcopy(rows[0])
    rows[0][-1] = False
    child[0] = "child"
    vote = w.canonical(child[1][0])
    vote[2] = child[0]
    child[1][0] = encode(vote)
    child[3] = rows[0][2]
    child[5] = child[4]
    rows.append(child)
    require(w.entry(tree[0]), "landing chain shape")
    for inverted in (False, True):
        queue = deepcopy(first)
        nxt = deepcopy(queue[0])
        data = nxt[2][0][1]
        data[0], data[2], data[5] = 2, "child", None
        if inverted:
            queue[0][2][0][1][4] = "child"
        else:
            data[4] = queue[0][2][0][1][2]
        queue.append(nxt)
        for ws in (tree, windows):
            yield 390, [wire(queue), wire(ws), obs], not inverted

    for reverse, (i, j), r in product((False, True), ((0, 1), (1, 0)), ("acme", "payroll", "web")):
        fold = lambda xs: xs[::-1] if reverse else xs
        # A partner left behind stays active. It can later be withdrawn and
        # both members can rejoin with their own next serial.
        history = [([], fold(first), []), ([exits[i]], [], []), ([clear[j]], [], []),
                   ([], fold(again), []), (fold(exits), [], [])]
        for n in range(len(history) + 1):
            count = int(n >= 1) + int(n >= 4) if r != "web" else 0
            active = n == 1 or n == 2 and r == first[j][0] or n == 4
            yield replay(r, history[:n], observation(count, [count] if active and count else []))
        landed = [([], fold(first), []), ([], [], fold(windows))]
        spent = [incarnation(1, 901)] if r != "web" else []
        yield replay(r, landed, observation(int(bool(spent)), [], spent), obs)
        reuse = deepcopy(again)
        for x, y in zip(reuse, first, strict=True):
            x[2][0][1][5] = y[2][0][1][5]
        yield replay(r, [*landed, ([], reuse, [])], None, obs)
        yield replay(r, [history[0], (fold(exits), [], []), ([], reuse, [])],
                     observation(2, [2]) if r != "web" else observation(0, []))
