"""Local and linked wire cases for sharded WIRE-PACK-03 through sharded WIRE-DER-01.

These test schemas. Supplying an expected signature outcome does not establish
cryptographic verification or current authority by itself.
"""
from itertools import product

from .pack_vectors import BLOB, TREE, EMPTY, DIRECTORY, EMPTY_TREE, FILE, SKELETON, TICKET, SKEL, archive, DATA_PACK
from .protocol_vectors import M, HASH, SIG, change, prefix, journal, window, pack_key
from .wire import encode, Map

THRESHOLD = 262144
CHUNK_MAX = 4194304
PIECES = [1, BLOB, THRESHOLD+1, [[TREE, THRESHOLD], [HASH, 1]]]
CHUNKED = [0, [BLOB, HASH, True, True, THRESHOLD+1]]
LINK = [1, [b"../lib"]]
MODULE_TERM = [2, [b"x"*20]]
MODULE = [3, MODULE_TERM[1]]
SUB = [2, [HASH, False, False]]
OCCURRENCE = ["chg_1", HASH, 1, "main"]


def sides(*terms):
    return sorted([[t, OCCURRENCE] for t in terms], key=encode)


CONFLICT = [4, [None, sides(FILE, LINK)]]
COPY = [HASH, "src/main.rs"]
UPSERT = [0, [*FILE[1], COPY, BLOB]]
DELETE = [4, []]
EDITS = {"aa": UPSERT, "b": DELETE}  # shorter CBOR key first, regardless of raw UTF-8 order
PROVENANCE = ["agent", 1, "fleet", "agy", "model_1", "thread", None, "task"]
HEADER = [1, "ds", "chg", HASH, [HASH], EDITS, TREE, True, 1, "d", PROVENANCE, 1000]
DAG = [1, 255, 7, 42, [0, 6], HASH]
FAST = [1, HASH, "src/copy.rs", COPY]
BLAME = [1, 2, 1, HASH, "chg", "task", True, PROVENANCE]
RESPONSE = [False, "src", b"\x01\x01\x01z"]
EXAMPLES = (PIECES, DIRECTORY, DIRECTORY, FILE, UPSERT, EDITS, HEADER, PROVENANCE,
            TICKET, SKELETON, RESPONSE, DAG, FAST, BLAME)


def record(tag, obj, valid=True):
    return 107, [tag, encode(obj)], valid


TRIGRAM = [1, TREE, ["a", "b"], [[b"abc", [0, 1]], [b"def", [1]]]]
SYMBOL = [1, TREE, [["a", "A", 0, 1, 1], ["b", "B", 7, 0, 2**32-1]]]


def shape():
    for tag, sample in enumerate((*EXAMPLES, TRIGRAM, SYMBOL)):
        yield record(tag, sample)
        raw = encode(sample)
        for bad in (b"", b"\xf6", raw[:-1], raw+b"\0", raw+b"\x80", b"\x9f"+raw+b"\xff"):
            yield 107, [tag, bad], False
        if isinstance(sample, list):
            yield record(tag, sample[:-1], False)
            yield record(tag, [*sample, None], False)
    for tag in (16, 255):
        yield record(tag, [], None)
    for size in (1, 262143, 262144, 262145, CHUNK_MAX, CHUNK_MAX+1):
        for sizes in ([size], [size, 1], [THRESHOLD, size], [THRESHOLD, size, 1]):
            expected = (sum(sizes) > THRESHOLD and min(sizes[:-1] or [THRESHOLD]) >= THRESHOLD
                        and max(sizes) <= CHUNK_MAX)
            yield record(0, [1, BLOB, sum(sizes), [[HASH, n] for n in sizes]], expected)
    for path, replacement in (((0,), 2), ((1,), HASH[1:]), ((2,), M), ((2,), THRESHOLD),
                              ((2,), THRESHOLD+2), ((3,), []), ((3, 0, 0), HASH[1:]),
                              ((3, 1, 1), 0), ((3, 1, 1), True)):
        yield record(0, change(PIECES, path, replacement), False)


def content():
    for tag in (1, 2):
        yield record(tag, EMPTY_TREE, tag == 1)
        for c, m, row in ((False, False, FILE), (False, False, CHUNKED), (False, False, LINK),
                          (True, False, CONFLICT), (True, False, [4, [LINK, sides(FILE, FILE)]]),
                          (True, True, [4, [MODULE_TERM, sides(FILE, LINK)]]),
                          (True, True, [4, [None, sides(LINK, MODULE_TERM)]]),
                          (False, True, MODULE), (True, True, [2, [TREE, True, True]]),
                          (False, False, SUB)):
            for a, b in product((False, True), repeat=2):
                yield record(tag, [1, a, b, [["x", row]]], (a, b) == (c, m))
    for n, same, chunked in product((0, 262144, 262145, M-1, M), (True, False), (True, False)):
        valid = n < M and ((n <= THRESHOLD and same and not chunked) or (n > THRESHOLD and chunked))
        body = [BLOB, BLOB if same else HASH, chunked, False, n]
        yield record(1, [1, False, False, [["x", [0, body]]]], valid)
        yield record(3, [0, body], valid)
        yield record(4, [0, [*body, None, None]], valid)
    for row in ([0, []], [1, [b""]], [1, [bytes(4097)]], [2, [TREE, False]],
                [2, [TREE, 0, True]], [3, [bytes(32)]], [4, [FILE, [LINK]]],
                [4, [DELETE, [FILE, LINK]]], [4, [None, [LINK, FILE]]],
                [4, [None, [LINK]*17]], [4, [None, [FILE, SUB]]], [5, []], UPSERT):
        for c, m in product((False, True), repeat=2):
            yield record(1, [1, c, m, [["m", row]]], False)
    for names, good in ((["z", "aa"], False), (["aa", "z"], True), (["a", "a"], False),
                        (["a/b"], False), (["."], False), (["Z", "z"], False),
                        (["e\u0301"], False), (["\u00e9"], True), (["a"*256], False),
                        (["\u212a"], False), (["a"*255], True)):
        yield record(1, [1, False, False, [[n, FILE] for n in names]], good)
        yield record(9, [1, TREE, [[n, 0, None] for n in names]], good)
    for term in (FILE, LINK, MODULE_TERM, [1, [bytes(4096)]]):
        yield record(3, term)
    for term in (MODULE, CONFLICT, SUB, DELETE, [2, [b""]]):
        yield record(3, term, False)


def history():
    for good in (UPSERT, [1, [b"target", COPY]], MODULE_TERM, [3, CONFLICT[1]], DELETE):
        yield record(4, good)
    for bad in (FILE, LINK, [2, [HASH]], [3, [None, [LINK, FILE]]], [4, [None]],
                [5, []], change(UPSERT, (1, 5, 1), "../p"), change(UPSERT, (1, 6), b"")):
        yield record(4, bad, False)
    for names, valid in (([], True), (["a", "a-b", "a/b"], False), (["foo/a", "Foo/b"], False),
                         (["x", "xy"], True), (["a", "A"], False), (["A/t", "a/t/b"], False),
                         (["é/a", "é/b"], True), (["é", "e\u0301"], False), (["."], False),
                         (["src/lib", "src2/lib"], True), (["a", "b", "c"], True)):
        edits = {name: DELETE for name in names}
        yield record(5, edits, valid)
        yield record(6, change(HEADER, (5,), edits), valid)
    yield record(5, Map((("a", DELETE), ("a", UPSERT))), False)
    yield 107, [5, b"\xa2baa"+encode(UPSERT)+b"ab"+encode(DELETE)], False
    for i, bad in ((0, 0), (1, "ds/"), (2, ""), (3, HASH[2:]), (4, [HASH]*17), (5, []),
                   (6, b""), (7, 1), (8, 7), (9, b"d"), (10, PROVENANCE[:-1]), (11, M)):
        yield record(6, change(HEADER, (i,), bad), False)
    for source in range(7):
        yield record(6, change(HEADER, (8,), source))
    for i, bad in ((0, "a/b"), (1, 2), (2, None), (3, 1), (4, ""), (5, None), (6, "a/"), (7, b"")):
        yield record(7, change(PROVENANCE, (i,), bad), False)


def projections():
    for k, s in product((0, 1, 2), (None, b"", SKEL)):
        yield record(9, [1, TREE, [["sub", k, s]]], (k == 0 and s is None) or (k == 1 and s == SKEL))
    for z, path, flags, n in product((True, False), ("", ".", "src"), (0, 1, 2, 3), (0, 1, 32, 33)):
        valid = path == "src" and ((z and (flags == 0 or flags == 3 and n > 32)) or flags == 1 and n > 0)
        yield record(10, [z, path, bytes((1, flags, 1))+bytes(n)], valid)
    for lo, hi, parents in product((0, 6, 7), (6, 7, M), ([], [0], [6], [1]*17)):
        valid = lo <= hi < M and len(parents) <= 16 and all(0 <= p < lo for p in parents)
        yield record(11, [1, 0, lo, hi, parents, HASH], valid)
    for src in (None, COPY, [HASH, "p"], [HASH, "p/"], [HASH, ""]):
        yield record(12, [1, BLOB, "x", src], src is None or src[1] in ("src/main.rs", "p"))
    for visible, task, src in product((True, False), (None, "task", "bad/"), (PROVENANCE, None, [])):
        valid = (visible and task != "bad/" and src != []) or (task is None and src is None)
        yield record(13, [1, 1, 4, HASH, "chg_1", task, visible, src], valid)


    for i, bad in (([0], 0), ([1], TREE[:-1]), ([2], ["z", "a"]), ([2], ["Z", "z"]),
                   ([3], TRIGRAM[3][::-1]), ([3], TRIGRAM[3]*2), ([3, 0, 0], b"four"),
                   ([3, 0, 1], []), ([3, 0, 1], [1, 0]), ([3, 1, 1], [2]), ([3, 0, 1], [0, 0])):
        yield record(14, change(TRIGRAM, i, bad), False)
    for i, bad in enumerate(("a//b", "", 8, 2, 2**32)):
        yield record(15, change(SYMBOL, [2, 0, i], bad), False)
    for x in (0, 1):
        for i, bad in enumerate(("", HASH[:-1], 2**32, "a"*257)):
            side = change(CONFLICT[1], [1, x, 1, i], bad)
            yield record(4, [3, side], False)
            yield record(1, [1, True, False, [["link", [4, side]]]], False)
    for ss in ([FILE, LINK], sides(FILE, LINK)[::-1], sides(*([FILE]*17)), sides(FILE)):
        yield record(4, [3, [None, ss]], False)
        yield record(1, [1, True, False, [["name", [4, [None, ss]]]]], False)


def redemption():
    ticket = encode([encode(TICKET), SIG])
    token, repo, root, path, blob, end = TICKET[1], *TICKET[3:]
    claims = [1, token, TICKET[2], "alice", 0, "alice", None, "thr", repo, 1,
              [path], [], [], [], [], 0, 1, end+10]
    use = [token, end+10, repo.encode(), root, path.encode(), blob, end-1, True, True, BLOB]
    args = [encode([encode(claims), SIG]), ticket, use, True, True, True, True, True, 0]
    yield 108, [ticket], prefix("blob-read")+encode(TICKET)
    yield 109, args, True
    for i, alt in ((0, 0), (1, b""), (2, b""), (3, "d/s"), (4, HASH[2:]), (5, ""), (6, HASH[1:]), (7, M)):
        bad = change(TICKET, (i,), alt)
        yield record(8, bad, False)
        yield 108, [encode([encode(bad), SIG])], None
    for i, alt in ((1, b"1"*16), (3, "other"), (4, HASH), (5, "a"), (6, HASH), (7, end-1)):
        outer = encode([encode(change(TICKET, (i,), alt)), SIG])
        yield 109, change(args, (1,), outer), False
    for i, alt in ((0, b"x"*16), (1, end), (2, b"other"), (3, HASH), (4, b"main.rs"), (5, HASH),
                   (6, end), (6, end+10), (6, 0), (7, False), (8, False), (9, HASH), (9, None)):
        yield 109, change(args, (2, i), alt), False
    for i in range(3, 8):
        yield 109, change(args, (i,), False), False
    for kind in (1, 2):
        yield 109, change(args, (8,), kind), False
    for i, value in ((1, b"0"*16), (8, "other"), (9, 2), (9, 0), (17, end-1)):
        outer = encode([encode(change(claims, (i,), value)), SIG])
        yield 109, change(args, (0,), outer), False
    for lifespan in (end-1, end, end+10):
        variant = change(args, (0,), encode([encode(change(claims, (17,), lifespan)), SIG]))
        yield 109, change(variant, (2, 1), lifespan), lifespan > end-1
    for raw in (ticket+b"\0", ticket[:-1], encode([encode(TICKET), SIG[:-1]]), encode(TICKET)):
        yield 108, [raw], None
        yield 109, change(args, (1,), raw), False


# Extra known answers for a two-member window under sharded WIRE-PACK-01.
# Each content hash is a separate premise, reproducible by the command below.
HEADERS = (bytes.fromhex("8dcbe320906a6f24f0cf3e72cc5ec7903f4b3695d9625a1d61c90407695d398c"),
           bytes.fromhex("0446a96be9b0ec57e8fb89d3efad03a5e80c8f88f4fb55f4d8bf2f04ab84999e"))
LANDED = bytes.fromhex("21fa5acda92c5a1464cb4c2f8c4a9fc457af2bce9eff9e1df63e9e0c61a6586e")


def recovered_revisions():
    genesis = [1, "ds", "c0", None, [], {"main.rs": [0, [*FILE[1], None, None]]},
               TREE, False, 1, "first", PROVENANCE, 5]
    second = [1, "ds", "c1", HEADERS[0], [HEADERS[0]], {}, TREE, True, 1, "second", PROVENANCE, 5]
    revisions = [encode(genesis), encode(second)]
    frames = [(TREE, encode(DIRECTORY), 1), *[(h, r, 6) for h, r in zip(HEADERS, revisions)]]
    rows = [(digest, len(raw), tag, bytes([1, 0, tag])+raw) for digest, raw, tag in frames]
    return revisions, archive(1, LANDED, rows)


def landing_record():
    meta = [pack_key("ds", 1, LANDED), "ds", LANDED, 1, 1670, 3, 435, 1171]
    data = [pack_key("ds", 2, DATA_PACK, "0"*26), "ds", DATA_PACK, 2, 1153, 1, 16, 1073]
    members = window(2)
    for i, member in enumerate(members):
        member[5:8] = [HEADERS[i], None if i == 0 else HEADERS[0], TREE]
    return [9, "main", "a", "usr_alice", 9, None, members, [meta, data], None, None, []]


def recovery():
    revisions, packed = recovered_revisions()
    yield 103, [LANDED, packed], True
    yield 103, [LANDED, packed[:1]+b"\x00\x06"+packed[3:]], False
    landing = landing_record()
    meta, data = landing[7]
    for row in (meta, data):
        yield 104, [encode(row)], True
    yield 85, [encode(journal(True, [[2, landing]]))], True
    pins = [[b"ds", meta[0].encode(), h, 6, raw, h] for h, raw in zip(HEADERS, revisions)]
    args = [b"ds", encode(landing), pins]
    yield 119, args, True
    yield 119, change(args, (2,), pins[::-1]), True
    yield 119, change(args, (2,), []), False
    yield 119, change(args, (0,), b"other"), False
    for i in range(2):
        yield 119, change(args, (2,), [pins[i]]), False
        for field, value in ((0, b"other"), (1, data[0].encode()), (1, b""), (2, HASH),
                             (3, 1), (3, 2), (4, revisions[1-i]), (4, revisions[i]+b"\0"), (5, HASH)):
            yield 119, change(args, (2, i, field), value), False
        for field, value in ((0, "wrong"), (5, HASH), (6, HASH), (7, BLOB), (9, not bool(i))):
            altered = change(landing, (6, i, field), value)
            yield 119, change(args, (1,), encode(altered)), False
    yield 119, change(args, (1,), encode(change(landing, (7,), [data]))), False


def grant():
    claim = [1, bytes(16), HASH, "agt", 0, "usr_alice", "agy", "thread", "ds", 1 << 5,
             [], [], [], [], [], 2, 1, 2000]
    ids = [8, 29]
    for t, now in ((0, 1), (1, 1), (1, 1999), (1999, 2000), (2000, 2000)):
        for kind, verified, issuer, sponsor, active in product(range(2), *([[False, True]]*4)):
            signed = encode([encode(claim), SIG])
            expected = None
            if verified and t in range(1, 2000) and kind == 0:
                expected = [encode(claim), ids, now < 2000 and issuer and sponsor and active]
            yield 118, [signed, t, now, kind, verified, issuer, sponsor, active, ids], expected
    for mask in (0, 31, 64, 4095-32, 4096+32):
        raw = encode([encode(change(claim, (9,), mask)), SIG])
        yield 118, [raw, 1, 2, 0, True, True, True, True, ids], None


MERGED = bytes.fromhex("f36721d59c61ba863a885fbe6190687171edbac83d8dd9af12e9de7a2ee31c28")
CHILD = bytes.fromhex("0635fbb9d271e78dab706b366126f08940491cbbca4d94d0ab521b5dc8595f7e")
ROOT = bytes.fromhex("4de0f524b22164b295f56c368f1385c6ef06a7299f1e0ac044084cbebb215807")


def nodes():
    files = [1, True, True, [["merged", [4, [MODULE_TERM, sides(FILE, LINK)]]]]]
    child = [1, True, True, [["gen", [2, [MERGED, True, True]]], ["x", FILE]]]
    root = [1, True, True, [["a", [2, [CHILD, True, True]]], ["hidden", LINK]]]
    return [encode(node) for node in (files, child, root)]


def splices():
    def supplied(key):
        return [key, True, True, True, True]

    def source(key):
        return [key, True, True, b"old"]

    def trial(before, edit, paths, fresh=(), seen=(), copies=(), modules=False, proofs=None):
        keys = [x.encode() for x in paths]
        return [encode(before), encode(edit), keys, keys.copy(), [HASH],
                [[HASH, old.encode()] for old in copies], [supplied(k) for k in fresh],
                [source(k) for k in seen], modules, proofs]

    file = [0, [*FILE[1], None, None]]
    public = trial({}, {"main.rs": file}, ["main.rs", "old"], [BLOB])
    yield 120, public, True
    for i in (0, 1):
        for bad in (b"", b"\0", public[i]+b"\0"):
            yield 120, change(public, [i], bad), False
    for which in range(1, 5):
        yield 120, change(public, [6, 0, which], False), False
    for field in (2, 3):
        yield 120, change(public, [field], [b"old"]), False
    for old in ("main.rs", "main.rs/x", "main.rs/y/z"):
        for edit in (file, DELETE):
            args = trial({old: FILE}, {"main.rs": edit}, ["main.rs"], [BLOB])
            yield 120, args, old == "main.rs"
            for r, w in product((False, True), repeat=2):
                allowed = change(args, [2], [b"main.rs"]+[old.encode()]*r)
                allowed = change(allowed, [3], [b"main.rs"]+[old.encode()]*w)
                yield 120, allowed, old == "main.rs" or r and w
    for old, new, ok in (("x", "x/y", False), ("old/x", "Old/y", False),
                         ("a/z", "A/y", False), ("a/x", "a/y", True), ("a", "ab", True),
                         ("Å/d", "å/b", False), ("Ä", "ä", False)):
        yield 120, trial({old: FILE}, {new: file}, [new], [BLOB]), ok
    before = {"a/x": FILE, "hidden": LINK}
    edits = {"a/gen/merged": [3, [MODULE_TERM, sides(FILE, LINK)]]}
    keys = ["a/gen/merged", "old"]
    known = [list(pair) for pair in zip(nodes(), (MERGED, CHILD, ROOT))]
    linked = trial(before, edits, keys, [], [BLOB], modules=True)
    yield 120, linked, True
    yield 120, change(linked, [8], False), False
    for i, bad in ((0, HASH), (1, False), (2, False), (3, b"hidden")):
        yield 120, change(linked, [7, 0, i], bad), False
    for i in range(3):
        yield 120, change(linked, [9], known[:i]+known[i+1:]), None
    yield 120, change(linked, [9], known), [ROOT, known[-1][0], True, True]
    yield 120, change(public, [9], [[b"\0", HASH]]), None
    yield 120, change(public, [9], [[encode(DIRECTORY), TREE]]), [TREE, encode(DIRECTORY), False, False]
    erased = trial({"main.rs": FILE}, {"main.rs": DELETE}, ["main.rs"], proofs=[[encode(EMPTY_TREE), EMPTY]])
    yield 120, erased, [EMPTY, encode(EMPTY_TREE), False, False]
    for op in ([0, [*FILE[1], COPY, HASH]], [1, [b"lib", COPY]]):
        cp = trial({}, {"y": op}, ["y", COPY[1]], [BLOB, HASH], copies=[COPY[1]])
        yield 120, cp, True
        for pos in (4, 5):
            yield 120, change(cp, [pos], []), False
        for pos in (2, 3):
            yield 120, change(cp, [pos], [b"y"]), False
    side = [0, [HASH, HASH, False, False, 4]]
    left = [0, [TREE, TREE, False, False, 6]]
    record = [3, [left, sides(side, FILE, LINK)]]
    for example, ids in ((record, [TREE, HASH, BLOB]), ([0, [*FILE[1], None, HASH]], [BLOB, HASH])):
        for choices in product(range(4), repeat=len(ids)):
            fresh = [x for x, option in zip(ids, choices) if option & 1]
            seen = [x for x, option in zip(ids, choices) if option & 2]
            yield 120, trial({}, {"y": example}, ["y", "old"], fresh, seen), all(choices)


def slot_cases():
    for mask in product((False, True), repeat=11):
        per_uid, restricted, stopped, fresh, same, separated, *controls = mask
        ordinary = ((not restricted or per_uid) and (stopped or fresh) and all(controls))
        risk = not stopped and (not per_uid or not fresh or same or not separated)
        yield 122, list(mask), [ordinary, risk, ordinary and not risk]
    for op, changed, overflow in product(range(5), range(-1, 7), (False, True)):
        old = [1, 2, 3, 4, 5, 6, 1]
        new = old.copy()
        if changed != -1:
            new[changed] += 1
        hashed = op > 2 or changed >= 0 or overflow
        yield 121, [op, True, old, new, 8, overflow, True, True, True, False], [
            True, True, hashed, op in (1, 2)]


def dag_cases():
    # The reference computes closure by a forward fold. The Lean evaluator
    # follows parent links, retaining every maximal common ancestor.
    def vertices(links):
        dag, prior = [], []
        for v, ps in enumerate(links):
            parents = list(ps)
            height = max((dag[p][1]+1 for p in parents), default=0)
            ancestors = {v}.union(*(prior[p] for p in parents))
            prior.append(ancestors)
            rev = bytes(30)+bytes([v % 2, 255-v])
            dag.append([rev, height, parents])
        return dag, prior

    def trials(links):
        dag, ancestors = vertices(links)
        for a, b in product(range(len(dag)), repeat=2):
            common = ancestors[a] & ancestors[b]
            candidates = [x for x in common if all(x == y or x not in ancestors[y] for y in common)]
            yield 123, [dag, a, b], sorted(candidates, key=lambda x: (-dag[x][1], dag[x][0]))

    for mask in range(64):
        # All DAGs on four vertices in a fixed topological order.
        yield from trials([[p for p in range(x) if (mask >> (x*(x-1)//2+p)) & 1] for x in range(4)])
    diamond = [[], [0], [0], [1, 2], [2, 1], [1], [2, 5], [5, 2], [3, 5, 4], [4, 3, 5]]
    yield from trials(diamond)
    dag, _ = vertices(diamond)
    for path, replacement in (((0, 0), b""), ((1, 0), dag[0][0]), ((1, 2), [2]),
                              ((3, 1), 3), ((1, 2), [1]), ((4, 2), [2, 2]), ((7, 2), [20])):
        yield 123, [change(dag, path, replacement), 2, 1], None
    yield 123, [dag, len(dag), 1], None
    yield 123, [[], 0, 0], None


def policy_cases():
    for cursor, epoch, scope in ((0, 0, 0), (3, 0, 1), (10, 4, 6), (M-3, M-4, 1),
                                 (M-2, 1, M-3), (M-1, 0, 1), (M, 1, 0), (1, 1, 1)):
        for n in (0, 1, 65535, 65536, 65537, M-1):
            for hit in (False, True):
                for events in ([[n, hit]], [[1, True], [n, hit]], [[n, hit], [65537, False]]):
                    local = sum(m <= 65536 and changed for m, changed in events)
                    global_bumps = sum(m > 65536 for m, _ in events)
                    expected = None
                    if cursor >= epoch+scope and cursor+len(events) < M and n:
                        expected = [cursor+len(events), epoch+global_bumps, scope+local,
                                    scope+epoch+global_bumps+local]
                    yield 124, [cursor, epoch, scope, events], expected
    for name in ("AGENTS.md", "CLAUDE.md", "GEMINI.md", "SKILL.md", ".claude/x.md",
                 ".github/workflows/x.md", ".agents/g.md", ".codex/y.md", ".wvn/policy.md"):
        for stem in ("", "sub/"):
            for value in (name, name.lower()):
                yield 125, [True, (stem+value).encode(), False, False, True, 0], False
    for invalid in ("", ".md", "a/.md", "a/../b.md", "a.md/", "a.md.sh", "e\u0301.md", "/notes.md"):
        yield 125, [True, invalid.encode(), False, False, True, 0], False
    for category in range(13):
        for opt, driver, executable, parsed in product((False, True), repeat=4):
            expected = opt and not driver and not executable and parsed and category == 0
            yield 125, [opt, b"notes/prose.md", driver, executable, parsed, category], expected
    for live in (True, False):
        # null denotes the abstract root prefix in a PathRuleSet.
        for allow in ([], [None], [b"src", b"test"]):
            for deny in ([], [b"src/inner"], [b"docs"], [b"src"]):
                for scope in ([None], [b"src"], [b"src/file", b"test"]):
                    for target in (b"src", b"src/file", b"src/inner/x", b"src2"):
                        def under(p, q):
                            return q is None or p == q or p is not None and p.startswith(q+b"/")

                        def permitted(p):
                            return any(under(p, a) for a in allow) and not any(under(p, d) for d in deny)

                        def covered(p):
                            return permitted(p) and not any(under(d, p) for d in deny)

                        ok = live and all(covered(s) for s in scope)
                        yield 126, [allow, deny, scope, live, target], [permitted(target), covered(target), ok, ok, ok]


def fragment_cases():
    # S08 framing. The digest is an opaque authenticated
    # coordinate. Compare against exact expected projected bytes too.
    data = b"\x01\x01\x01" + bytes(range(47))
    for path, cap, direct in product((None, "src", "src/é"), (1, 7, 25, 50, 64, 2**23), (False, True)):
        n = len(data)
        pieces = [[1, path, direct, n, BLOB, i, data[i:i+cap]] for i in range(0, n, cap)]
        encoded = [encode(piece) for piece in pieces]
        raw_path = path.encode() if path is not None else None
        args = [raw_path, direct, n, BLOB, cap, data, encoded, [True]*len(encoded)]
        yield 135, args, data
        for field, wrong in enumerate((2, "wrong", not direct, n-1, HASH, 1, b"")):
            head = encode(change(pieces[0], [field], wrong))
            yield 135, change(args, [6, 0], head), None
        for pos in {0, len(encoded)//2, len(encoded)-1}:
            yield 135, change(args, [7, pos], False), None
            yield 135, change(args, [6, pos], encoded[pos]+b"\x00"), None
            bad = change(pieces[pos], [6], b"\xff"*len(pieces[pos][6]))
            yield 135, change(args, [6, pos], encode(bad)), None
        for bad in ([], encoded[:-1], [encoded[0]] + encoded):
            yield 135, args[:6]+[bad, [True]*len(bad)], None
        if len(pieces) > 1:
            yield 135, change(args, [6], encoded[::-1]), None
            missing = encoded[:1]+encoded[2:]
            yield 135, args[:6]+[missing, [True]*len(missing)], None
        for idx, value in ((4, 0), (4, 2**23+1), (5, data+b"-"), (7, []), (3, BLOB[:-1])):
            yield 135, change(args, [idx], value), None
        for invalid in ("", "a/..", "e\u0301"):
            frames = [encode(change(piece, [1], invalid)) for piece in pieces]
            yield 135, change(change(args, [0], invalid.encode()), [6], frames), None
    # Well-formed packet widths alone cannot license a last fragment
    # if its total or content commitment names another response.
    for total, digest in ((0, BLOB), (134217729, BLOB), (1, BLOB[:-1])):
        raw = encode([1, None, False, total, digest, 0, b"x"])
        yield 135, [None, False, total, digest, 1, b"x", [raw], [True]], None


def syntax_cases():
    base = [[1, 10], [2, 20]]
    left = [[1, 11], [2, 20]]
    right = [[1, 10], [2, 21]]
    order = [100, 101]
    for tag in range(13):
        for parsed, same, existing, mods, outside, explicit in product((False, True), repeat=6):
            admitted = {0: same, 1: same, 2: outside and mods, 3: explicit,
                        4: same and existing and mods}.get(tag, False)
            args = [tag, parsed, same, existing, mods, outside, explicit,
                    order, order, order, base, left, right]
            yield 172, args, [admitted, True, admitted and parsed]
        # All positive context flags, then every pair of edits over two
        # bindings. Include identical writes, deletion and no change.
        for x, y in product(product((None, 10, 11), (None, 20, 21)), repeat=2):
            disjoint = all(a == b or a == c for a, b, c in zip((10, 20), x, y))
            pair = [[[i, v] for i, v in enumerate(side, 1) if v is not None] for side in (x, y)]
            yield 172, [*args[:11], *pair], [admitted, disjoint, admitted and disjoint]
        for col in (10, 11, 12):
            yield 172, change(args, [col], args[col]+[args[col][0]]), [False, True, False]
        for col in (8, 9):
            yield 172, change(args, [col], order[::-1]), [admitted, True, False]


def uid_cases():
    for per_uid, fresh, isolated, reboot in product((False, True), repeat=4):
        for uid in range(1, 5):
            for failed in (-1, 0, 1, 2, 3):
                for new in (45, 46):
                    facts = [failed != i for i in range(4)]
                    args = [per_uid, 1, 45, [2], uid, [3], fresh, isolated,
                            reboot, True, new, *facts]
                    yes = per_uid and fresh and isolated and uid == 4
                    issued = not reboot and new != 45 and all(facts)
                    yield 173, args, [4, [1, 2], not reboot, False, issued] if yes else None


def index_cases():
    # Build complete postings from the older revision. Compare the projected
    # search with an independent, authorization-filtered literal scan.
    def segment(files):
        terms = {}
        for i, (_, body) in enumerate(files):
            for j in range(len(body)-2):
                terms.setdefault(body[j:j+3], set()).add(i)
        return [1, HASH, [p for p, _ in files], [[k, sorted(terms[k])] for k in sorted(terms)]]

    old = [["a", b"xxabcdaa"], ["src/b", b"abc"], ["src/d", b"aaaa"], ["src/h", b"abcd"]]
    new = [["b", b""], ["src/b", b"abacd"], ["src/c", b"abcdabc"], ["src/d", b"aaaa"],
           ["src/h", b"abcd"], ["src2", b"\x00abc\xe2\x82\xac\x00"]]
    claim = [1, bytes(16), HASH, "usr_alice", 0, "usr_alice", None, "t", "ds", 1,
             [None], [], [], [], [], 0, 1, 2000]
    for base, curr in ((old, old), (old, new), (new, old), (new, []), ([], new), (None, new)):
        payload = encode([base or [], curr, None if base is None else segment(base),
                          None if base is None else HASH])
        for allow, deny in (([], []), ([None], []), ([None], ["src/h"]), (["src"], []),
                            (["src"], ["src/h"]), ([None], [None]), (["src"], ["src2"])):
            def permits(ls, path):
                return any(p is None or path == p or path.startswith(p+"/") for p in ls)
            token = encode([*claim[:10], allow, deny, *claim[12:]])
            for q in (b"", b"\x00", b"a", b"ab", b"abc", b"abcd", b"abcda", b"abcx",
                      b"aaaa", b"aaa", b"aaab", b"abc\xe2", b"cd", b"zzz"):
                expected = [p.encode() for p, data in curr
                            if permits(allow, p) and not permits(deny, p) and q in data]
                yield 174, [token, q, payload], expected
    for parts in ([old, new, None, None], [old, new, segment(old), TREE],
                  [old, new, segment(new), HASH], [old, new[::-1], segment(old), HASH],
                  [old, old, [*segment(old)[:3], []], HASH],
                  [old, new, [*segment(old)[:3], [[b"abc", [0, 1, 1, 3]]]], HASH],
                  [old, new, [*segment(old)[:3], [[b"abc", [3, 0]]]], HASH]):
        yield 174, [encode(claim), b"abc", encode(parts)], None
    yield 174, [encode(change(claim, [9], 2)), b"a", encode([[], new, None, None])], None


def cases():
    yield from index_cases()
    yield from syntax_cases()
    yield from uid_cases()
    yield from fragment_cases()
    yield from policy_cases()
    yield from dag_cases()
    yield from slot_cases()
    yield from splices()
    yield from grant()
    yield from recovery()
    yield from shape()
    yield from content()
    yield from history()
    yield from projections()
    yield from redemption()


if __name__ == "__main__":
    from blake3 import blake3
    from .wire import require

    raw, pack = recovered_revisions()
    require(len(pack) == 1670 and blake3(pack[:-64]).digest() == LANDED, "Wrong three-frame TreePack")
    for item, digest in zip(raw, HEADERS, strict=True):
        require(blake3(prefix("rev")+item).digest() == digest, "Wrong RevisionId")
    for tree, expected in zip(nodes(), (MERGED, CHILD, ROOT), strict=True):
        require(blake3(prefix("tree")+tree).digest() == expected, "Wrong nested TreeId")
    print("PASS both RevisionId values, their TreePack and three nested Trees")
