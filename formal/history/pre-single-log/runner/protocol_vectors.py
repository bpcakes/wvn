"""Shared constants and auxiliary regression inputs for the earlier sharded codec.

Only DOMAINS names the current registry. See log_interop.py for current journal bytes.
"""
from copy import deepcopy
import re

from .wire import Map, decode, encode, lead, rejects, require

M = 2**63 - 1
DOMAINS = ("pubkey", "cap-token", "op-sign", "approval", "mod-auth",
           "req", "jscope-global", "jscope-repo", "jbody", "jentry", "jmerkle",
           "jframe", "jframe-sig", "tree", "chunk-manifest", "fastcdc-gear", "rev",
           "intent", "skeleton", "scope-page", "scope", "check-spec", "env-fp",
           "job-req", "receipt", "settlement", "recover-job", "lock-graph", "policy",
           "release", "bundle-page", "bundle")
AUX_DOMAINS = ("tree", "chunk-manifest", "ext-op", "blob-read", "jframe", "cap-token",
           "settlement", "receipt", "recover-job", "rev", "scope", "op-sign", "skeleton",
           "check-spec", "env-fp", "policy", "lock-graph", "release", "trace-state")
SIG = bytes(range(64))  # Fixed opaque bytes. The verification result is a separate premise.
HASH = bytes([0x66]) * 32
ORIGIN = ["ds", 0, "chk_1", 2, "run_1", b"\x55"*32, b"\x44"*32, 3]
QB = ["ds", "main", "chg_1", 7, b"\x11"*32, b"\x22"*32, "chk_1", b"\x33"*32, 2]
FAILURE = [1, QB, 1, True, True, 0, None, "err"]
BODY = [1, ORIGIN, [1, FAILURE]]
MUTATIONS = ["other", "dev", "chg_2", 6, b"\x99"*32, b"\x88"*32, "chk_2", b"\x77"*32, 1]
CHAIN0 = bytes.fromhex("17a08b5606099209b119f57e1d29180116fd2bdb4c0501b96a1c4d0fb89c69ab")
CHAIN1 = bytes.fromhex("4cdd7b9c6a6dd2e07285e50366554ae348aead4b5bd01473ee0c201b538383f1")
CTL = [0, []]
DS = [1, "ds"]
CURSORS = Map(((CTL, 2), (DS, 0)))
ULID = "01ARZ3NDEKTSV4RRFFQ69G5FAV"
ISSUER = b"\xb2"*32
VECTORS = [
    [1, CTL, 0, None, 1, 1000, [[0, ["usr_alice", 0, b"\xa1"*32, "iss_main", ISSUER]]]],
    [1, CTL, 1, CHAIN0, 1, 1050, [[1, ["ds", "usr_alice"]]]],
    [1, CTL, 2, CHAIN1, 1, 1100, [[9, ["bkp_01", b"\xc3"*32, b"\xd4"*32, CURSORS,
                                         [b"\xe5"*32], 1, 1080, 86401080, 1100]]]],
    [1, DS, 0, None, 1, 1200, [[4, ["sys.queue_admissions", "usr_alice", "idem_1", HASH, 1]]]],
    BODY,
]


def prefix(name):
    return f"wvn-{name}-v1\0".encode("ascii")


def change(record, path, value):
    # Repeated values in an example may share a list in Python. Detach
    # every edited level so only this one position changes on the wire.
    out = deepcopy(record)
    i = path[0]
    out[i] = change(record[i], path[1:], value) if len(path) > 1 else deepcopy(value)
    return out


def auxiliary():
    """The sharded codec remains a regression target outside the single-log review."""
    frames = list(map(encode, VECTORS))
    for raw, logical in zip(frames, VECTORS, strict=True):
        require(decode(raw) == logical, "Wrong decoded value")
    reverse = b"\xa2"+encode(DS)+encode(0)+encode(CTL)+encode(2)
    template = frames[2].replace(encode(CURSORS), reverse)
    rejects(decode, reverse, "ERR_MAP_KEY_ORDER")
    rejects(decode, template, "ERR_MAP_KEY_ORDER")
    return frames, template


def core_cases():
    for idx, name in enumerate(AUX_DOMAINS):
        payload = encode(BODY if name == "settlement" else VECTORS[0])
        yield 16, [idx, payload], prefix(name) + payload
    for value in (0, 23, 24, 255, 256, 65535, 65536, 2**32-1, 2**32, 2**64-1):
        for v in (value, -value-1, [value, {"x": -value-1}]):
            yield 82, [encode(v)], v == value
    for raw, good in [(b"\x81"*15 + b"\x80", True), (b"\x81"*16 + b"\x80", False),
                      (b"\xa2\xf4\x00\xf5\xf4", True), (b"\xa2\x00\x01\x00\x02", False),
                      (b"\xa2\x61b\x00\x62aa\xf6", True), (b"\xa2\x62aa\xf6\x61b\x00", False),
                      (b"\x18\x01", False), (b"\x9f\xff", False), (b"\x7f\xff", False),
                      (b"\xc0\x00", False), (b"\x62\xc0\xaf", False), (b"\x61\xff", False),
                      (b"\x63\xed\xa0\x80", False), (b"\xf9\x00\x00", False),
                      (b"\xf7", False), (b"\xf4\x00", False), (b"\x40", True),
                      (b"\xa1\x20\x01", False), (b"\xf6", True), (b"\x81", False),
                      (encode("λ"*32768), True), (encode("λ"*32768+"x"), False),
                      (lead(4, 65536) + b"\xf6"*65536, True), (lead(4, 65537) + b"\xf6"*65537, False),
                      (lead(2, 16777217), False), (lead(5, 65537), False)]:
        try:
            decode(raw)
            accepted = True
        except ValueError:
            accepted = False
        require(accepted == good, "Reference CBOR profile")
        yield 82, [raw], good


def settlement_cases(body):
    def emit(msg, valid, eligible, *, qb=QB, verified=True, sig=SIG, outer=None):
        data = msg if type(msg) is bytes else encode(msg)
        raw = encode([data, sig]) if outer is None else outer
        binding = encode(msg[2][1][1]) if valid else None
        yield 83, [raw], [prefix("settlement")+data, binding] if valid else None
        yield 84, [raw, encode(qb), verified], eligible

    yield from emit(BODY, True, True)
    yield from emit(BODY, True, False, verified=False)
    for i, other in enumerate(MUTATIONS):
        mutated = change(BODY, [2, 1, 1, i], other)
        yield from emit(mutated, i not in (0, 6, 8), False)
        # Bind the outer origin as well. Decode now succeeds but admission still
        # compares all nine fields. A duplicate attempt also reaches the ledger.
        if i in (0, 6, 8):
            mutated[1][{0: 0, 6: 2, 8: 3}[i]] = other
            yield from emit(mutated, True, False)
        yield from emit(BODY, True, False, qb=change(QB, [i], other))
    for j in (0, 1, 2, 6):
        for text in ("", "a"*129, "non:canonical", "é"):
            yield from emit(change(BODY, [2, 1, 1, j], text), False, False)
    for j in (4, 5, 7):
        for size in (31, 33):
            yield from emit(change(BODY, [2, 1, 1, j], bytes(size)), False, False)
    for j in (3, 8):
        for n in (False, 0, -1, M, M+1):
            yield from emit(change(BODY, [2, 1, 1, j], n), False, False)
    for i, v in [(0, "a/b"), (1, 1), (2, "a//b"), (4, "a/b"), (2, ""), (3, 0), (4, "run:1"), (5, bytes(33)),
                 (6, bytes(31)), (7, 0), (7, M)]:
        yield from emit(change(BODY, [1, i], v), False, False)
    for i, v in [(0, 0), (1, QB[:-1]), (1, QB+[2]), (2, 0), (2, 2**32), (3, 1), (4, None),
                 (5, 2), (6, bytes(31)), (7, "λ"*8193), (7, "a"*8193)]:
        yield from emit(change(BODY, [2, 1, i], v), False, False)
    for i, v, ok in [(1, None, False), (2, 2**32-1, True), (3, False, False), (4, False, False),
                     (5, 1, False), (6, bytes(32), True), (7, "λ"*8192, True)]:
        yield from emit(change(BODY, [2, 1, i], v), True, ok)
    for raw, err in ((b"\x83\x18\x01"+body[2:], "ERR_NON_CANONICAL_CBOR"),
                     (body+b"\0", "ERR_TRAILING_BYTES")):
        rejects(decode, raw, err)
        yield from emit(raw, False, False)
    for bad in (BODY[:-1], BODY + [None], [0, *BODY[1:]], [1, ORIGIN[:-1], BODY[2]],
                [1, ORIGIN, [1, FAILURE[:-1]]], [1, ORIGIN, [2, FAILURE]]):
        yield from emit(bad, False, False)
    for sig in (SIG[1:], SIG+b"\0"):
        yield from emit(BODY, False, False, sig=sig)
    for outer in (encode([body]), encode([body, SIG, 0]), encode([body, SIG])+b"\0", encode(BODY)):
        yield from emit(BODY, False, False, outer=outer)
    for k in range(len(body)):
        yield 83, [encode([body[:k], SIG])], None


def token_cases():
    claims = [1, bytes(16), HASH, "agt", 0, "usr_alice", "agy", "thread", "ds", 2**12-1,
              ["a", "z"], ["x"], ["a/b"], [], ["prod", "test"], 2, 1, 2000]

    def signed(c):
        return encode([encode(c), SIG])

    def token(c, ok):
        return 87, [signed(c)], prefix("cap-token")+encode(c) if ok else None

    yield token(claims, True)
    for i in range(10, 14):
        for ps in ([], [None], ["p"]):
            yield token(change(claims, [i], ps), True)
        for ps in ([""], [None, "p"], ["p", None], [None, None], None):
            yield token(change(claims, [i], ps), False)
    direct = change(claims, [3], "usr_alice")
    yield token(direct, False)
    yield token(change(direct, [6], None), True)
    for i, v in [(4, 1), (6, "codex"), (6, "claude"), (9, 0), (10, ["界"]),
                 (10, ["a", "ab"]), (10, ["/".join(["a"*255]*15+["b"*254,"c"])]), (15, 0), (16, 0), (17, M-1)]:
        yield token(change(claims, [i], v), True)
    for i, v in [(0, 0), (1, bytes(15)), (2, bytes(33)), (3, ""), (3, "a/b"), (4, 2), (5, "a:b"),
                 (6, "unknown"), (6, None), (7, "usr #1"), (8, "a/b"), (9, 2**32), (9, 4096), (9, 2**32-1),
                 (10, ["a"*256]), (10, ["e\u0301"]), (10, ["B/a", "b/b"]), (10, ["ß", "ẞ"]),
                 (10, ["a", "a-", "a/b"]), (11, ["test", "test"]), (12, ["z", "a"]),
                 (13, ["./z"]), (14, ["prod", "prod"]), (15, 3), (16, 2000), (17, M),
                 (14, [f"e{i:02}" for i in range(65)]), (11, [f"p{i:03}" for i in range(257)]),
                 (12, ["a"*4097]), (10, [s*4096 for s in "abcd"])]:
        yield token(change(claims, [i], v), False)
    for bad in (claims[:-1], claims+[0], None, []):
        yield token(bad, False)
    for bad in (encode([encode(claims), SIG[:-1]]), encode([encode(claims)+b"\0", SIG]),
                encode([encode(claims), SIG, 0]), encode([claims, SIG])):
        yield 87, [bad], None
    for i in range(128):
        now = (0, 1, 1999, 2000)[i%4]
        flags = [bool(i & (1 << j)) for j in range(2, 7)]
        verified, issuer, human, sponsored, active = flags
        yield 88, [signed(claims), now, verified, issuer, 0 if human else 1, sponsored, active], (
            1 <= now < 2000 and all(flags))
    yield 88, [signed(claims), 2, True, True, 2, True, True], False


def journal(repo, entries, ordinal=5, previous=HASH, generation=1):
    return [1, DS if repo else CTL, ordinal, None if ordinal == 0 else previous, generation, 10, entries]


def pack_key(repo, kind, digest, incarnation=ULID):
    lane, ext = ("trees", "wtpack") if kind == 1 else ("data", "wdpack")
    return f"packs/{repo}/{lane}/{digest.hex()}-{incarnation}.{ext}"


PACK = [pack_key("ds", 1, HASH), "ds", HASH, 1, 1228, 1, 91, 1073]


def window(count):
    return [[f"c{i}", HASH, "reviewer", "admin", 3, bytes([i])*32, bytes([i-1])*32 if i else None,
             HASH, 5, i == count-1] for i in range(count)]


COMMIT = [9, "main", "a", "usr_alice", 9, None, window(2), [PACK],
          [["checks/compile"], ["usr_alice"], [SIG], "reason"], None, []]
ADMIN = ["admin", "idem", HASH]
CONTROL = [
    VECTORS[0][-1][0][1], ["ds", "usr_alice"], ["a", 0, "a", HASH, *ADMIN],
    ["issuer", ISSUER, *ADMIN], [HASH, "agent", "ds", "linux", 1, ["test"], 1, *ADMIN],
    [None, "a", 0, *ADMIN], [None, "a", 0, *ADMIN], ["kek", HASH, *ADMIN], [60001],
    ["bk", HASH, HASH, CURSORS, [HASH], 1, 5, 11, 10],
    [1, [0, HASH], 5, *ADMIN], [2, [1, "a"], 3], [ULID, "bk", 2],
    [ULID, "bk", 2, 4, {"ds": 9}, 6, 60006],
]
REPO = {
    0: [1, 2, [2, "run"]], 1: [ULID, 2, 4], 2: COMMIT, 3: [9, "dev"],
    4: ["id", "a", "k", HASH, 7],
    5: ["event", "a", "root", "thr", "k", HASH, "task", "t", 3, 5, None],
    6: ["event", "a", "k", HASH, "task", 3],
    7: ["event", "a", "root", "k", HASH, "task", 3, 4, bytes(16), "force"],
    17: [ULID, "usr_alice", 7, [PACK], [pack_key("ds", 2, HASH)], ["bk"]],
}


def frame_cases(frames, bad_map):
    for i, raw in enumerate(frames):
        if i != 4:
            yield 85, [raw], True
            for j in range(len(raw)):
                yield 85, [raw[:j]], False
    yield 85, [bad_map], False

    def row(repo, tag, body, other=None):
        return encode(journal(repo, [[tag, body]] + ([] if other is None else [other]),
                              0 if not repo and tag == 0 else 5))

    for repo, entries in ((False, dict(enumerate(CONTROL))), (True, REPO)):
        for t, payload in entries.items():
            for bad in (payload[:-1], payload+[None], [], None):
                yield 85, [row(repo, t, bad)], False
            for i in range(len(payload)):
                yield 85, [row(repo, t, change(payload, [i], False))], False
            yield 85, [row(repo, t, payload)], True
            singleton = t in (1, 17) if repo else t in (0, 1, 12, 13)
            other = [3, [44, "x"]] if repo else [8, [62111]]
            yield 85, [row(repo, t, payload, other)], not singleton
        for t in range(20):
            if t not in entries:
                yield 85, [row(repo, t, [])], False
        for size in (0, 1, 32, 33):
            batch = [[3, [i+1, f"b{i}"]] if repo else [8, [60001]] for i in range(size)]
            yield 85, [encode(journal(repo, batch))], 1 <= size <= 32
    base = journal(True, [[3, REPO[3]]])
    for i, v in [(0, 0), (1, [0]), (1, [0, 1]), (1, [1, "a/b"]), (1, [2, "ds"]),
                 (2, 0), (2, M-1), (3, None), (3, HASH[1:]), (4, 0), (5, M), (6, [[3, REPO[3], 0]])]:
        yield 85, [encode(change(base, [i], v))], False
    for i, v in [(2, M-2), (4, M-1), (5, M-1)]:
        yield 85, [encode(change(base, [i], v))], True
    for tag in range(14):
        for ordinal in (0, 5):
            yield 85, [encode(journal(False, [[tag, CONTROL[tag]]], ordinal))], (tag == 0) == (ordinal == 0)
    for role in range(7):
        for scope in (None, "ds"):
            yield 85, [row(False, 6, [scope, "a", role, *ADMIN])], (scope is None) == (role == 0) and role <= 5
    for tag, target in enumerate((HASH, "root", "run", bytes(16), ISSUER)):
        yield 85, [row(False, 10, [2, [tag, target], 5, *ADMIN])], True
        yield 85, [row(False, 11, [2, [tag, target], 4])], True
        yield 85, [row(True, 0, [2, 2, [tag, target]])], True
    for repo, tag, path, val in [
        (False, 0, [3], "usr_alice"), (False, 0, [2], ISSUER), (False, 1, [1], "x/y"),
        (False, 2, [2], "other"), (False, 2, [3], None), (False, 2, [1], 2),
        (False, 3, [3], ""), (False, 4, [5], ["z", "aa"]), (False, 5, [2], "role:lead"),
        (False, 8, [0], 9), (False, 9, [3], {"control": 1, "repo:ds": 1}), (False, 9, [3], {}),
        (False, 9, [8], 11), (False, 9, [5], 65537), (False, 9, [4], []),
        (False, 9, [4], [HASH]*1025), (False, 10, [2], 4), (False, 10, [1, 0], 3),
        (False, 11, [2], 5), (False, 13, [3], 5), (False, 13, [6], 60007),
        (True, 4, [1], ""), (True, 4, [2], "x"*257), (True, 5, [3], ""), (True, 4, [0], "a//b"),
        (True, 7, [7], 5), (True, 7, [8], bytes(17)), (True, 2, [5], HASH), (True, 2, [6], []),
        (True, 2, [6, 0, 9], True), (True, 2, [6, 1, 9], False), (True, 2, [6, 1, 6], HASH),
        (True, 2, [7, 0, 3], 3), (True, 2, [7, 0, 5], 262145), (True, 2, [8, 0], []),
        (True, 2, [7], []), (True, 2, [8, 2], []), (True, 2, [9], [HASH, [HASH], False]),
        (True, 2, [10], [["lib", "dev", None, M]]), (True, 17, [0], ULID.lower()), (True, 17, [4], []),
    ]:
        payload = change((REPO if repo else CONTROL)[tag], path, val)
        yield 85, [row(repo, tag, payload)], False
    for n in (1, 64, 65):
        value = change(COMMIT, [6], window(n))
        yield 85, [row(True, 2, value)], n <= 64
    for digests, bump, ok in [([], True, True), ([HASH], False, True), ([HASH], True, False),
                              ([], False, False), ([HASH, HASH], False, False),
                              ([ISSUER, HASH], False, False), ([HASH, ISSUER], False, True)]:
        doc = change(change(COMMIT, [6], window(1)), [9], [HASH, digests, bump])
        yield 85, [row(True, 2, doc)], ok
    for i in (ULID, "0"*26, "Z"*26, "a-b", "a", "0"*27, "I"*26, "L"*26, "O"*26, "U"*26):
        yield 86, [encode([1, i, "b-c", M-1])], i in (ULID, "0"*26, "Z"*26)
    for bad in ([1, ULID, "", 0], [1, ULID, "b", M], [1, ULID, "b"], [2, ULID, "b", 1]):
        yield 86, [encode(bad)], False


def footprint_cases():
    for value in (ULID.encode(), b"A"*26, b"7"*26, b"0"*26, b"Z"*26):
        yield 89, [value], [True, False, True]
    for value in (b"a", b"a/b", b"tmp.a", b"a.COMPLETE", b"x:y", b"a"*26, b"0"*25,
                  b"K"*27, b"A"*25+b"/", b"I"*26, b"L"*26, b"O"*26, b"U"*26):
        yield 89, [value], [False, False, False]
    yield 89, [b"\xff"], None
    keys = [[12, 3, 7], [12, 4, 7], [27, 1], [28, 1], [29, 1], [30, 1], [31, 1, 7], [32],
            [0, 7], [0, 8], [1], [2, 1], [3, None, 1, 2], [3, 0, 1, 2],
            [4, 1, 7], [4, 2, 7], [5, 1], [6, 1], [7], [8, 1], [9, 1], [10], [11],
            [12, 0, 7], [12, 1, 7], [12, 2, 7], [13], [14, 1], [15, 1], [16, 1],
            [17, 1], [18, 1], [19, 1, 7], [20, 1], [21, 1], [22, 1], [23, 1, 2, 3],
            [24, 1, 2, 3], [25, 1, 2, 3, 4], [26, 1], [33], [34, 1, 1], [34, 1, 2],
            [35, 1], [35, 2], [36, 1], [36, 2], [37, None, 1, 2], [37, 0, 1, 2],
            [37, 0, 2, 2], [37, 0, 1, 3], [38, 1, 7]]
    require({k[0] for k in keys} == set(range(39)), "Incomplete selector matrix")

    def control(x):
        return x[0] < 12 or 27 <= x[0] <= 31 or x[0] == 33

    for x in keys:
        for y in keys:
            hit = (x == y or {x[0], y[0]} in ({0, 1}, {18, 32}) or
                   (control(x) and control(y) and 11 in (x[0], y[0])) or
                   (not control(x) and not control(y) and 13 in (x[0], y[0])))
            for writes_x, writes_y in ((True, True), (True, False), (False, True), (False, False)):
                left = [[], [x]] if writes_x else [[x], []]
                right = [[], [y]] if writes_y else [[y], []]
                yield 90, [[left, right]], not (hit and (writes_x or writes_y))
    yield 90, [[[[], [[10]]], [[], [[9, 7]]], [[[0, 4]], [[10]]]]], False
    first = [1, 8, 2]
    for repo in (1, 2, 3):
        for signer in (8, 9):
            for runner in (2, 3):
                other = [repo, signer, runner]
                qualified = repo != 3 and (repo, signer) != (1, 8)
                fresh = qualified and signer != 8 and runner != 2
                yield 91, [[1, 2], 7, [], [first, other]], [qualified, fresh]
                yield 91, [[1, 2], 7, [first], [other]], [fresh, fresh]
    earlier = [1, 7, 5, 21, 1]
    for ledger in ([], [earlier], [earlier, [2, 8, 5, 22, 1]], [earlier, [1, 7, 6, 22, 2]]):
        for actor in (7, 8):
            for key in (5, 6, 7):
                for digest in (21, 22):
                    got = next((e for e in ledger if e[1:3] == [actor, key]), None)
                    result = [0] if got is None else [2, got[4]] if got[3] == digest else [1]
                    yield 92, [ledger, actor, key, digest], result
    for other in (earlier, [2, 7, 5, 22, 1], [1, 9, 6, 25, 3], [2, 9, 5, 21, 0]):
        yield 92, [[earlier, other], 7, 5, 21], None


def worker_cases():
    r = [1, 5, 0, 99, 100]
    t = [1, 0, [[[0]]]]
    for boot, owner in ((True, False), (False, True), (False, False)):
        for count in range(9):
            c = [boot, owner, count, 120]
            for now in (99, 100, 101):
                action = [2, 0] if boot or now >= 100 else [1, 0] if owner else [0]
                yield 94, [c, r, now], action
            for relaxed in (True, False):
                for ok in (True, False):
                    for now in (98, 99, 100, 120, 121):
                        retry = ok and not boot and ((owner and now < 100) or relaxed) and count < 8 and 99 <= now <= 120
                        result = [6, [1, 5, 1, now, now+1]] if retry else [5]
                        yield 93, [relaxed, c, r, r, t, 1, [now, 1, ok]], result
                for rows, value in (([], 1), ([[[1, 5]]], 3), ([[[2, 5]]], 4), ([[[3]]], 2),
                                    ([[[4]]], 2), ([[[5]]], 2), ([[[0]], [[3]]], 2),
                                    ([[[1, 5], [2, 5]]], 2), ([[[0]], [[1, 5]]], 2)):
                    yield 93, [relaxed, c, r, r, [1, 0, rows], len(rows), [100, 1, True]], [value]
                for live, cursor, outcome in ((r, 0, 2), (r, 2, 2), (None, 1, 0),
                                              (r[:2]+[1, 100, 101], 1, 0), ([2]+r[1:], 1, 0)):
                    yield 93, [relaxed, c, r, live, t, cursor, [100, 1, True]], [outcome]
    for tip in (M-8195, M-8194, M-1):
        hold = [1, 5, tip-1, 99, M-1]
        for now in (100, M-2, M-1):
            success = tip == M-8195 and now < M-1
            yield 93, [False, [False, True, 7, M-1], hold, hold, [1, tip-1, [[[0]]]], tip,
                       [now, 1, True]], [6, [1, 5, tip, now, now+1]] if success else [5]


def release_cases():
    args = [9, 10, 20, 21, 1, True, True, True, False, True, True, True, 16777216]
    yield 95, args, True
    yield 95, change(args, [12], 0), True
    for i, bad in [(0, 10), (1, 8), (1, 9), (1, None), (2, 8), (2, M), (3, 9), (3, M),
                   (4, 0), (4, 2), (5, False), (6, False), (7, False), (8, True),
                   (9, False), (10, False), (11, False), (12, 16777217)]:
        yield 95, change(args, [i], bad), False
    for ok in (True, False):
        for residue in (True, False):
            for removed in (True, False):
                yield 96, [ok, residue, removed], [not ok, not residue or removed]
                yield 111, [residue, removed, ok], ok and (not residue or removed)
    for mask in range(128):
        yield 110, [bool(mask & 2**i) for i in range(7)], mask == 127
    before = [0, False, 8, 0, 0, 1, False, 6, 6, False, 1, False, 1, 0, 0, 0, True, 0, False]
    after = [1, False, 8, 0, 0, 1, True, 6, 6, False, 1, False, 1, 8, 10, 8, True, 0, False]
    for event in range(17):
        yield 97, [event, before], after if event == 0 else None

    for outcome in (1, 2):
        ready = [5, False, 10, outcome, 0, 1, True, outcome, 6, False, 1, False, 1,
                 8, 10, 8, True, 0, False]
        middle = change(change(change(ready, [0], 6), [12], 2), [8], outcome)
        done = change(change(middle, [6], False), [0], 7)
        yield 102, [ready], [middle, done]
        yield 102, [middle], None
        yield 102, [done], None
        for field, value in ((0, 1), (12, 2), (6, False), (10, 2), (7, 0), (3, 5)):
            yield 102, [change(ready, [field], value)], None
        for other in (0, 3, 4, 5):
            yield 102, [change(change(ready, [3], other), [7], other)], None


def attempt_cases():
    key = [1, 4, 3, 7, 30]
    target = [key, 80, 11, 17, 81, 31, 1]
    logs = [[3, 30, False], [4, 40, False]]
    queue = [[3, 20, None], [4, 30, 3], [5, 40, 4]]
    first = [key, 80, 11, 17, 1, False]
    last = [key, 80, 11, 17, 2, False]
    args = [key, target, 80, True, False, [first], last, logs, queue]
    yes = [[2, 1], True, False, True, [[3, True], [4, False], [5, False]]]
    veto = [[1], False, False, True, []]
    ignored = [[1], False, False, False, []]
    policy = [1, 11, 17, 10, True]
    rule = [policy, True, True, True, 1, 5, [1], [6]]
    context = [31, 81, 100, 12, 13, 1, [8], [], [policy]]
    receipt = [policy, True, 0, True, True, 1, 8, 1, True, 12, 13, 1, 6, 99, 31]
    for now in (98, 99, 100, 104, 105, M-1):
        for health in (False, True):
            for recorded in (False, True):
                ledger = [change(first, [5], recorded)]
                variables = [key, target, 80, health, rule, change(context, [2], now), [receipt], ledger, last]
                reuse = 99 <= now <= 104
                write = health and not reuse
                yield 117, variables, [[2, 1] if write else [1], (2 if recorded else 3) if write else 1, reuse]
                for kind in (0, 1):
                    yield 117, change(variables, [8], kind), [[1], 0, reuse]
                yield 117, change(variables, [8, 5], True), [[2, 1], 2, reuse]
                yield 117, change(variables, [7], ledger*2), None
                yield 117, change(variables, [7], []), [[2] if health and not reuse else [],
                                                       2 if health and not reuse else 1, reuse]
    yield 98, args, yes
    yield 98, change(args, [4], True), veto
    yield 98, change(args, [3], False), ignored
    yield 98, change(args, [6, 5], True), [[2, 1], False, True, False, []]
    yield 98, change(args, [5, 0, 5], True), [[2, 1], False, True, False, []]
    yield 98, change(args, [5], []), [[2], False, False, False, []]
    yield 98, change(args, [5], [first, first]), None
    yield 98, change(args, [5], [first, change(first, [0, 3], 8)]), None
    yield 98, change(args, [7], []), None
    yield 98, change(args, [8], []), None
    yield 98, change(args, [8], queue[::-1]), None
    for p, bad in [([0], None), ([0, 3], 8), ([2], 79), ([6, 4], 0), ([6, 4], M)]:
        yield 98, change(args, p, bad), ignored
    # Fields 0..4 under the entry key, then base, check, config and the duplicate attempt.
    for i in range(9):
        path = [6, 0, i] if i < 5 else [6, i-4]
        yield 98, change(args, path, 1 if i == 8 else 99), ignored
    # A pass for a different queue binding does not veto this admission.
    for i in range(8):
        other = change(first, [0, i] if i < 5 else [i-4], 99)
        other[4:] = [3, True]
        yield 98, change(args, [5], [first, other]), [[2, 1, 3], *yes[1:]]
    # The primary key is coarser than the matching tuple.
    other = change(last, [0, 3], 6)
    yield 98, change(args, [5], [first, other]), [[1, 2], *ignored[1:]]
    yield 98, change(args, [5], [first, change(first, [4], 3)]), [[2, 1, 3], *yes[1:]]
    yield 98, change(args, [1, 6], 2), [[2, 1], False, False, False, []]


def signed_attempts(body):
    first = encode(change(QB, [8], 1))
    row = [first, False]
    args = [encode([body, SIG]), encode(ORIGIN), encode(QB), encode(QB), QB[5],
            1, True, False, True, [row]]
    quiet = [False, False, False]
    yield 99, args, [True, True, True]
    for i, bad in enumerate(MUTATIONS):
        edited = change(BODY, [2, 1, 1, i], bad)
        yield 99, change(args, [0], encode([encode(edited), SIG])), quiet
        if i in (0, 6, 8):
            edited[1][{0: 0, 6: 2, 8: 3}[i]] = bad
            yield 99, change(args, [0], encode([encode(edited), SIG])), quiet
        yield 99, change(args, [2], encode(change(QB, [i], bad))), quiet
        if i < 5:
            yield 99, change(args, [3], encode(change(QB, [i], bad))), quiet
    for i, bad in enumerate(("other", 2, "chk_2", 1, "other", bytes(32), HASH, 2)):
        yield 99, change(args, [1], encode(change(ORIGIN, [i], bad))), quiet
    for i, bad in ((0, b""), (3, None), (4, HASH), (8, False),
                   (9, [row, [encode(QB), False]])):
        yield 99, change(args, [i], bad), quiet
    yield 99, change(args, [6], False), quiet
    yield 99, change(args, [7], True), [False, False, True]
    yield 99, change(args, [9], []), [True, False, False]
    yield 99, change(args, [9], [[first, True]]), [True, False, False]
    for i, bad in ((1, b""), (2, b""), (3, b""), (4, bytes(31)), (9, [row, row]), (9, [[]])):
        yield 99, change(args, [i], bad), None


def admission_cases():
    # Signature, entry-specific authorization and prefix state are premises.
    evidence = [2, ["a", "usr_alice"], [HASH], [HASH], [["compile", HASH, "mac", 1]], bytes(16), ISSUER]
    ok, no, gap = [True, True], [False, False], [True, False]

    # The caller context is authenticated evidence for op 100. Op 112
    # additionally decodes the claims and checks actor, Sponsor and verb.
    def context(repo, tag, body):
        if repo:
            if tag == 2:
                return evidence
            if tag in (4, 5, 6, 7):
                return [3, [body[1], "root", b"T"*16, ISSUER]]
        elif tag == 10 and body[1][0] == 1:
            return [4, False]
        return None

    def case(repo, entries, expect, *, n=5, hints=None, recovery=False, k=0, g=1,
             roster=("ds", "dev"), cursor=None, current=1, ceiling=20, floor=8,
             previous=HASH, past=(), offline=False):
        doc = journal(repo, entries, n, generation=g)
        if hints is None:
            hints = [[n, True, context(repo, tag, payload)] for tag, payload in entries]
        c = n if cursor is None else cursor
        aux = [list(roster), c, current, floor, ceiling, recovery, k, hints,
               previous if c else None, list(past), offline]
        return 100, [encode(doc), encode(aux)], expect

    for tag, body in enumerate(CONTROL):
        yield case(False, [[tag, body]], ok, n=0 if tag == 0 else 5, recovery=tag >= 12, k=int(tag == 11))
    for tag, body in REPO.items():
        yield case(True, [[tag, body]], ok, recovery=tag == 1, offline=tag == 17)
    yield case(True, [[17, REPO[17]]], gap)
    yield case(False, [[1, CONTROL[1]]], gap, previous=bytes(32))
    yield case(False, [[1, CONTROL[1]]], None, previous=bytes(31))
    for t, old in [(0, [0, "usr_alice"]), (0, [1, ISSUER]), (1, [0, "ds"]),
                   (2, [0, "a"]), (2, [1, HASH]), (3, [0, "issuer"]), (3, [1, ISSUER]),
                   (4, [1, HASH]), (4, [0, "agent"]), (5, [4, "admin", "idem"]),
                   (7, [0, "kek"]), (9, [0, "bk"]), (10, [2, 1]), (12, [0, ULID])]:
        yield case(False, [[t, CONTROL[t]]], gap, n=0 if t == 0 else 5, past=[old], recovery=t == 12)
    for t in (4, 5, 6, 7):
        yield case(True, [[t, REPO[t]]], gap, past=[[3, "a", "k"]])
        yield case(True, [[t, REPO[t]]], ok, past=[[3, "b", "k"]])
    # sharded MUT-COORD-01. A relied-on Sponsor, issuer or token blocks the pair.
    grant = [1, b"T"*16, ISSUER, "a", 0, "root", "agy", "thr", "ds", 4095,
             [], [], [], [], [], 0, 0, 100]
    for tag in (4, 5, 6, 7):
        for subject in ([0, HASH], [1, "root"], [1, "other"], [2, "other"],
                        [3, b"T"*16], [3, bytes(16)], [4, ISSUER], [4, HASH]):
            pair = [[0, [1, 2, subject]], [tag, REPO[tag]]]
            direct = not (subject == [3, bytes(16)] and tag == 7)
            guard = direct and subject not in [[1, "root"], [3, b"T"*16], [4, ISSUER]]
            yield case(True, pair, ok if guard else no)
            yield case(True, pair[::-1], ok if guard else no)
            raw = encode(journal(True, pair))
            yield 112, [encode(grant), raw], [direct, guard]
            for i, bad in ((3, "other"), (8, "dev"), (9, 0)):
                yield 112, [encode(change(grant, [i], bad)), raw], None
            if tag in (5, 7):
                yield 112, [encode(change(grant, [5], "other")), raw], None
    for tag in (4, 5, 6, 7):
        yield case(True, [[tag, REPO[tag]]], None, hints=[[5, True, None]])
        yield case(True, [[tag, REPO[tag]]], None,
                   hints=[[5, True, [3, ["other", "root", b"T"*16, ISSUER]]]])
    # ForceRelease cannot target the live caller token itself.
    yield case(True, [[7, change(REPO[7], [8], b"T"*16)]], None)
    a = change(REPO[5], [-1], "ext1")
    b = ["event2", "b", "root", "thr", "k2", HASH, "task2", "t", 3, 5, "ext1"]
    for row in (b, change(b, [8], 4), change(b, [-1], "ext2"), change(b, [-1], None)):
        for pair in ((a, row), (row, a)):
            yield case(True, [[5, x] for x in pair], no if row == b else ok)
    yield case(True, [[5, a]], gap, past=[[5, "ext1", 3]])
    yield case(True, [[5, a]], ok, past=[[5, "ext1", 4]])
    # Distinct idempotency keys, principals and roles isolate the
    # CtlGlobalAdminSet selector from caller-role conflicts.
    x = [6, [None, "u", 0, "root1", "key1", HASH]]
    y = [6, [None, "v", 0, "root2", "key2", HASH]]
    revoke = [10, [2, [1, "v"], 5, "root2", "key2", HASH]]
    for i, j in ((0, 1), (1, 0)):
        yield case(False, [[x, y][i], [x, y][j]], no)
        for flag, want in ((True, no), (False, ok)):
            hints = [[5, True, None], [5, True, [4, flag]]]
            yield case(False, [[x, revoke][i], [x, revoke][j]], want, hints=[hints[i], hints[j]])
        role = change(x, [1, 1], "root2")
        yield case(False, [[role, revoke][i], [role, revoke][j]], no)
    yield case(False, [revoke], None, hints=[[5, True, None]])
    for n in (M-8195, M-8194, M-2, M-1):
        yield case(True, [[3, REPO[3]]], ok if n < M-8194 else no if n < M-1 else None, n=n)
    for k in (0, 4095, 4096, 4097):
        for n in (5, M-65539, M-65538):
            yield case(False, [[10, change(CONTROL[10], [2], n)]],
                       ok if k < 4096 and n < M-65538 else no, n=n, k=k)
        yield case(False, [[11, CONTROL[11]]], ok if k in (4095, 4096) else no, k=k)
    for k in (0, 1, 4096):
        for extra in (0, 1):
            yield case(False, [[12, CONTROL[12]]], no if extra else ok, n=M-k-3+extra,
                       k=k, recovery=True)
            tag = 0 if k else 1
            status = (no if k else None) if extra else ok
            yield case(True, [[tag, REPO[tag]]], status, n=M-k-2+extra, k=k, recovery=True)
    for prop in (dict(g=0), dict(g=M), dict(cursor=6), dict(current=2), dict(ceiling=9),
                 dict(floor=11), dict(ceiling=M), dict(roster=("dev",)), dict(hints=[]),
                 dict(hints=[[4, True, None]]), dict(hints=[[5, False, None]]),
                 dict(hints=[[5, True, None]]*2), dict(roster=("ds", "ds"))):
        yield case(True, [[3, REPO[3]]], None if {"g", "hints"}.intersection(prop)
                   or prop.get("roster") == ("ds", "ds") else no, **prop)
    for a in (10, 11):
        for b in (10, 11):
            yield case(False, [[a, CONTROL[a]], [b, change(CONTROL[b], [0], 3)]], None, k=2)
    for other in (8, 9, 10, 11):
        yield case(False, [[8, CONTROL[8]], [other, CONTROL[other]]],
                   no if other in (8, 9) else ok, k=1)
    for repo in ("ds", "dev"):
        for key in (HASH, bytes(32)):
            for runner in ("agent", "unique"):
                body = [key, runner, repo, *CONTROL[4][3:]]
                body[-2] = "second"
                yield case(False, [[4, CONTROL[4]], [4, body]], no if runner == "agent" or key == HASH else ok)
    for b in (2, 3, 5, 7):
        yield case(False, [[4, CONTROL[4]], [b, CONTROL[b]]], no)
    # A same-frame root key duplicate remains a clash even across sorts.
    yield case(False, [[4, CONTROL[4]], [2, change(CONTROL[2], [-2], "root")]], no)
    for i, sub in enumerate(([0, HASH], [1, "a"], [2, "run"], [3, bytes(16)], [4, ISSUER])):
        yield case(True, [[0, [1, 2, sub]], [2, REPO[2]]], ok if i == 2 else no)
        yield case(True, [[0, [1, 2, sub]], [0, [2, 1, sub]]], no)
    yield case(True, [[7, REPO[7]], [2, REPO[2]]], no)
    yield case(True, [[3, [8, "main"]], [2, REPO[2]]], no)
    yield case(True, [[3, [8, "dev"]], [2, REPO[2]]], ok)
    for i in (0, 2, 4):
        yield case(True, [[i, REPO[i]]], ok if i == 0 else None, hints=[[5, True, None]])
    yield case(False, [[11, [2, [0, HASH], 3]]], None, k=1)
    yield case(False, [[11, [2, [0, HASH], 3]]], ok, hints=[[5, True, [1, "ds"]]], k=1)
    for count in (1, 2, 31, 32, 33):
        entries = [[4, [f"n{i}", "a", f"k{i}", HASH, 1]] for i in range(count)]
        yield case(True, entries, ok if count <= 32 else None)
    for other in (4, 5, 6, 7):
        body = ["other", "a", "k", bytes(32), 1] if other == 4 else REPO[other]
        for actor in ("a", "b"):
            yield case(True, [[4, REPO[4]], [other, change(body, [1], actor)]], no if actor == "a" else ok)
    yield case(True, [[4, REPO[4]], [4, change(REPO[4], [2], "different")]], no)


def cut_cases():
    # Only the second bit uses the published tagged ShardId map.
    control = [0, []]
    key = [1, "ds"]
    good, empty, fail = [False, True], [True, False], [False, False]

    def case(n, rows, value, result):
        return 101, [n, encode(rows), value if type(value) is bytes else encode(value)], result

    booked = [["ds", 1, 0], ["control", 3, 5], ["later", 4, 0]]
    pairs = [(control, 4), (key, 0), ([1, "control"], 5)]
    yield case(4, booked, Map(tuple(pairs)), good)
    yield case(4, booked[::-1], Map(tuple(pairs)), good)
    yield case(4, booked, {"control": 4, "repo:ds": 0, "repo:control": 5}, fail)
    yield case(4, booked, {"control": 4, "ds": 0}, fail)
    for n in (0, 1, 2, 3, 4, 5):
        cut = [([1, name], v) for name, created, v in booked if created < n]
        yield case(n, booked, {"control": n}, fail if cut else empty)
        yield case(n, booked, Map(((control, n), *cut)), good)
    for i, (k, v) in enumerate(pairs):
        remainder = pairs[:i]+pairs[i+1:]
        yield case(4, booked, Map(tuple(remainder)), fail)
        for malformed in ((k, v+1), (k, M), ([2, k], v), (k, True)):
            yield case(4, booked, Map((*remainder, malformed)), fail)
        yield case(4, booked, Map((*pairs, (k, v))), fail)
    for k in ("ds", "repo:ds", [1, "later"], [1, "repo:ds"], [0, "ds"]):
        yield case(4, booked, Map((*pairs, (k, 0))), fail)
    unsorted = b"\xa3" + b"".join(encode(k)+encode(v) for k, v in reversed(pairs))
    yield case(4, booked, unsorted, fail)
    for rows in (booked + [booked[1]], [["a/b", 1, 0]], [["ds", M-1, 0]], [["ds", 0, M]]):
        yield case(4, rows, Map(tuple(pairs)), fail)
    for name in ("control", "a", "x"*128, "x"*129, "", "repo:control", "é", "a/b"):
        valid = name in ("control", "a", "x"*128)
        yield case(M-1, [[name, M-2, M-1]], Map(((control, M-1), ([1, name], M-1))),
                   good if valid else fail)
    yield case(M, [], {"control": M}, fail)
    yield case(1, [["ds", 0]], {}, None)
    yield 101, [1, b"", b""], None


def root_cases():
    first = encode([0, CONTROL[0]])
    alice = "usr_alice"
    create = [1, ["ds", alice]]
    direct = [1, bytes(16), ISSUER, alice, 0, alice, None, "t", "ds", 1, [], [], [], [], [], 0, 100, 200]
    agent = change(change(direct, (3,), "agt"), (6,), "agy")
    enrollment = [2, ["agt", 2, alice, None, alice, "id1", HASH]]
    fleet = [2, ["fleet", 1, "fleet", HASH, alice, "id2", HASH]]
    issue = [3, ["issuer", SIG[:32], alice, "id3", HASH]]
    signer = [4, [SIG[32:], "run", "ds", "linux", 1, [], 0, alice, "id4", HASH]]
    remove = [6, [None, alice, 0, alice, "id5", HASH]]
    promote = [5, [None, "fleet", 0, alice, "id6", HASH]]
    history = [create, enrollment, fleet, issue, signer, promote, remove]

    def linked(events, token=direct, blocked=(), now=100):
        return [first, [[encode(e), True] for e in events], [encode(s) for s in blocked],
                encode([encode(token), SIG]), now, True]

    # Allocate once by exact path. The second answer tests a renewal on
    # a previously opened handle. No fresh allocation is implied by it.
    key = f"authority/exports/{ULID}.alloc.cbor".encode()
    record = [1, ULID, alice, 100]
    for token in (change(direct, [10], [None]), agent):
        x = [*linked(history[:-1], token, now=111), key, encode(record), False, 120, 130, 130,
             1, True, True, False, True, 16777216]
        yield 171, x, [True, True]
        yield 171, change(x, [8], True), [False, True]
        for col, val in ((1, linked(history)[1]), (4, 99), (5, False),
                         (7, encode(change(record, [2], "fleet"))), (7, encode(change(record, [3], 112))),
                         (9, 111), (10, 111), (11, 110), (11, M), (12, 0), (12, 2), (13, False),
                         (14, False), (15, True), (16, False), (17, 16777217)):
            yield 171, change(x, [col], val), [True, False]
        for subject in ([1, alice], [4, ISSUER], [3, bytes(16)], [1, "other"]):
            yield 171, change(x, [2], [encode(subject)]), [True, subject == [1, "other"]]
        for other in (key.replace(b".alloc", b""), b"area/"+key, key.upper(), key+b"/", b""):
            yield 171, change(x, [6], other), None
        for i, bad in ((1, ULID.lower()), (2, "a/b"), (3, M)):
            yield 171, change(x, [7], encode(change(record, [i], bad))), None
        deadline = [*x[:4], 200, *x[5:9], 201, 202, 202, *x[12:]]
        yield 171, deadline, [True, False]
    for token in (direct, agent):
        for size in range(8):
            valid = size >= (2 if token == agent else 1)
            prefix_ids = 2+min(size, 5)
            prefix_keys = 2+max(0, min(size, 5)-2)
            args = linked(history[:size], token)
            yield 128, args, [prefix_ids, prefix_keys, valid]
            for i in range(size):
                yield 128, change(args, (1, i, 1), False), None
                if i < 5:
                    yield 128, change(args, (1,), [*args[1], args[1][i]]), None
    for subject in ([1, alice], [4, ISSUER], [3, bytes(16)]):
        for token in (direct, agent):
            yield 128, linked(history, token, [subject]), [7, 5, False]
    for denied in ([0, SIG[32:]], [2, "run"], [1, "other"], [4, HASH], [3, b"z"*16]):
        yield 128, linked(history, agent, [denied]), [7, 5, True]
    for i, bad in ((2, HASH), (3, "missing"), (4, 1), (5, "fleet"), (8, "wrong")):
        yield 128, linked(history, change(agent, (i,), bad)), [7, 5, False]
    for moment in (0, 99, 100, 199, 200):
        yield 128, linked(history, agent, now=moment), [7, 5, 100 <= moment < 200]
    new_issuer = change(direct, (2,), SIG[:32])
    yield 128, linked(history, new_issuer), [7, 5, True]
    yield 128, linked(history, new_issuer, [[4, ISSUER]]), [7, 5, True]
    yield 128, linked(history, new_issuer, [[4, SIG[:32]]]), [7, 5, False]
    for tail in ([remove], [signer], [create, remove], [create, change(enrollment, (1, 2), "missing")],
                 [create, change(issue, (1, 0), "ds")], [change(fleet, (1, 3), ISSUER)],
                 [create, change(signer, (1, 1), alice)], [create, change(signer, (1, 0), ISSUER)],
                 [fleet, promote, remove, create]):
        yield 128, linked(tail), None
    yield 128, linked([fleet, promote, remove, change(create, (1, 1), "fleet")]), [4, 3, True]
    for left in (1, 2, 3):
        for right in (1, 2, 3):
            ops = [[left, left, 1], [right, right, 2]]
            for live in ([1, 2], [1, 2, 3]):
                enough = left != right and left in live and right in live
                yield 129, [live, ops], [enough, enough and len(live) > 2]


def name_cases():
    names = ["policy:fast", "web:typecheck", "rust:acme-db", "rust:acme-compile",
             "smoke:hosted-profiles", "smoke:prod-health"]
    for s in [*names, *(name.replace(":", "/") for name in names), "", ".", "..", "a", "A", "_",
              ":x", "x:", "x:y", "a:b/c", "x:a:b", "a/b:c", "a:b/c:", "a:b//c", "a:"+"b"*126,
              "a:"+"b"*127, "a::b", "deploy:ecs-prod", "tier1:sqlx",
              "abc///", "a//b", "/", "/x", "x/", "é", "a\n", ULID, ULID.lower(), "I"*26,
              "Z"*26, "x"*128, "x"*129, "x/"*63+"ab", "x/"*63+"abc"]:
        segment = re.fullmatch(r"[a-zA-Z0-9._-]{1,128}", s) is not None
        slash = len(s) <= 128 and all(re.fullmatch(r"[a-zA-Z0-9._-]+", t) for t in s.split("/"))
        fixed = re.fullmatch(r"[0-9A-HJKMNP-TV-Z]{26}", s) is not None
        scoped = len(s) <= 128 and re.fullmatch(r"[A-Za-z0-9._-]+(?::[A-Za-z0-9._-]+)?(?:/[A-Za-z0-9._-]+)*", s)
        yield 130, [s.encode()], [segment, slash, fixed, bool(scoped)]
    yield 130, [b"\xff"], None


def admin_cases():
    # Project authenticated GlobalAdmin changes onto one live prefix.
    roots = ["a", "b", "c"]
    cut = [roots, ["a", "b"], []]
    yes, no, unsafe = [True, True], [False, False], [True, False]
    off = [6, [None, "a", 0, "a", "drop", HASH]]
    other = [6, [None, "b", 0, "b", "drop", HASH]]
    add = [5, [None, "c", 0, "b", "give", HASH]]
    begin = [10, [2, [1, "b"], 5, "b", "begin", HASH]]

    def admin(before, entries, expect):
        return 163, [encode(before), encode(journal(False, entries))], expect

    for batch, expect in (([off], yes), ([begin], yes), ([off, add], yes), ([off, other], no),
                          ([begin, off], no), ([add, other], no), ([add, add], no)):
        yield admin(cut, batch, expect)
        yield admin(cut, batch[::-1], expect)
    for before in ([roots, ["a"], []], [roots, ["a", "b"], ["b"]]):
        yield admin(before, [off], unsafe)
        yield admin(before, [other], None)
        yield admin(before, [change(begin, [1, 3], "a")], yes)
        yield admin(before, [change(change(begin, [1, 1, 1], "a"), [1, 3], "a")], unsafe)
        yield admin(before, [off, change(add, [1, 3], "a")], no)
    yield admin(cut, [change(add, [1, 1], "agent")], None)
    yield admin(cut, [change(begin, [1, 2], 4)], None)


def claim_book_cases():
    # The input is the Claim event slice of an already authorized Repository prefix.
    first = [5, ["e1", "actor", "root", "thr", "k1", HASH, "task", "T", 1, 1, "external"]]
    release = [6, ["r1", "actor", "k2", HASH, "task", 1]]
    second = [5, ["e2", "actor", "root", "thr", "k3", HASH, "task", "T", 2, 2, "external"]]
    force = [7, ["r2", "lead", "root", "k4", HASH, "task", 2, 3, bytes(16), "reason"]]
    native = [5, ["e4", "lead", "root", "thr2", "k5", HASH, "task", "T", 4, 3, None]]
    history = [first, release, second, force, native]
    for i in range(len(history)+1):
        for event in ("e1", "r1", "e2", "r2", "e4", "missing"):
            for ext, gen in (("other", 1), ("external", 1), ("external", 2), ("external", 4)):
                expected = any(x[1][0] == event for x in history[:i])
                imported = expected and ext == "external" and (event, gen) in (("e1", 1), ("e2", 2))
                yield 167, [encode(history[:i]), ext.encode(), gen, event.encode()], [expected, imported]
    for bad in [*history, change(second, [1, 0], "fresh"), change(first, [1, 0], "later"),
                change(force, [1, 7], 2), change(first, [1, 8], M),
                change(second, [1, 10], ""), [8, first[1]]]:
        yield 167, [encode([*history, bad]), b"external", 1, b"e1"], None
    for bad in (change(force, [1, 7], 2), change(first, [1, 8], M),
                change(second, [1, 10], ""), [8, first[1]]):
        yield 167, [encode([bad]), b"external", 1, b"e1"], None


def offline_cases():
    # Selected index and verification facts come from the physical reader.
    old = pack_key("ds", 2, HASH, ULID[:-1]+"1")
    tree = PACK[0]
    chunk = pack_key("ds", 2, HASH, ULID[:-1]+"2")
    dictionary = pack_key("ds", 2, HASH, ULID[:-1]+"3")
    unrelated = pack_key("ds", 2, HASH, ULID[:-1]+"4")
    metadata = [chunk, "ds", HASH, 2, 1228, 1, 91, 1073]
    payload = [ULID, "usr_alice", 7, [PACK, metadata], [old], ["bk"]]

    def record(body):
        return encode(journal(True, [[17, body]]))

    wire = record(payload)
    yield 85, [wire], True
    for key in ("x", tree, chunk, old.replace("ds/", "other/"), old+"x", old.upper()):
        yield 85, [record(change(payload, [4, 0], key))], False
    state = [False, True, 0, 0, False, 6, 10, [[6, 10]]]
    prior = [old.encode(), dictionary.encode(), unrelated.encode()]
    members = [[1, tree.encode(), 2, 88, False, True, [2], None],
               [2, chunk.encode(), 4, 4000, False, True, [], 3],
               [3, dictionary.encode(), 5, 120, True, True, [], None],
               [4, unrelated.encode(), 3, 5, True, True, [], None]]
    for held in (False, True):
        for expiry in (9, 10, 11):
            live = held or expiry > 10
            cuts = [[b"bk", expiry, held, [old.encode()], [1]]]
            args = [wire, state, prior, [4], cuts, members]
            yes = [True, [live]]
            no = [False, [live]]
            yield 169, args, yes
            for i, bad in ((0, True), (1, False), (2, 1), (3, 1), (4, True), (5, 5), (7, [[6, 11]])):
                yield 169, change(args, [1, i], bad), None if i == 5 else no
            yield 169, change(args, [1], [*state[:5], 5, 10, []]), no
            for keys in (prior[1:], prior+[chunk.encode()], prior[:-1]):
                yield 169, change(args, [2], keys), no
            for bad in (members[1:], [members[0], *members[2:]], members[:2]+members[3:],
                        change(members, [1, 1], old.encode()), change(members, [2, 5], False),
                        change(members, [1, 7], 2), change(members, [2, 4], False)):
                yield 169, change(args, [5], bad), no if live else yes
            for i, bad in ((2, 6), (2, M-1), (4, [old, old]), (5, [])):
                yield 169, change(args, [0], record(change(payload, [i], bad))), [
                    i == 5 and not live, [live, live] if i == 4 else [live]]
            yield 169, change(args, [5, 0, 1], chunk.encode()), None
            yield 169, change(args, [5, 2, 1], tree.encode()), None
            yield 169, change(args, [3], [3, 4]), yes
            yield 169, change(change(args, [3], [3, 4]), [5, 2, 4], False), no
            yield 169, change(args, [5], members+[members[0]]), no
            yield 169, change(args, [1, 7], [[7, 11]]), None
            yield 169, change(args, [4, 0, 3], [unrelated.encode()]), [True, [False]]


def cases():
    yield from offline_cases()
    yield from claim_book_cases()
    yield from admin_cases()
    yield from name_cases()
    yield from root_cases()
    frames, bad_map = auxiliary()
    yield from core_cases()
    for raw in frames:
        yield 82, [raw], True
    yield 82, [bad_map], False
    yield from settlement_cases(frames[4])
    yield 106, list(frames), [False, False, False]
    for qadm in (1, 2, 7):
        for gen in (1, 2, 3):
            msg = change(change(BODY, (1, 7), gen), (2, 1, 1, 3), qadm)
            yield 106, [*frames[:4], encode(msg)], [qadm == 1, gen == 1, False]
    for i, raw in enumerate(frames):
        bad = list(frames)
        bad[i] = raw + b"\x00"
        yield 106, bad, None
    for i, path, value in ((1, (4,), 2), (1, (6, 0, 1, 0), "bad"),
                           (3, (6, 0, 1, 0), "unrelated"), (3, (6, 0, 1, 4), 2)):
        bad = list(frames)
        bad[i] = encode(change(VECTORS[i], path, value))
        yield 106, bad, None
    yield from token_cases()
    yield from frame_cases(frames, bad_map)
    yield from footprint_cases()
    yield from worker_cases()
    yield from release_cases()
    yield from attempt_cases()
    yield from signed_attempts(frames[4])
    yield from admission_cases()
    yield from cut_cases()
