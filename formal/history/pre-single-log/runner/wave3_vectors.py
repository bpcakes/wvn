"""Sharded job and delivery regressions. Use log_interop.py for current evidence."""
from itertools import product

from .pack_vectors import BLOB, TREE, EMPTY, FILE, DIRECTORY, EMPTY_TREE, DATA_PACK, archive
from .protocol_vectors import CTL, DS, M, SIG, ULID, VECTORS, change, pack_key, prefix
from .wire import decode, encode, require

SEAL_ID = bytes.fromhex("09e82dedd1b24a0eb6fc35a3f0c83dd5753f37bb8d32dc90a64d4ab03a0903c1")
ISSUE_ID = bytes.fromhex("c4acb657714a466f74d2ce95250efd649c247018d8460953e32728dfcf3fd000")
TREE_A = bytes.fromhex("6ea19a94163f2fd7f16dc07cd9caf099fcaaaafe199041a9a24ee3408ac683b9")
TREE_B = bytes.fromhex("166a9b9a076c70b9c5778e9f22b2d62211edd4eb8debb4ab35af187421d19b03")
EMPTY_FRAME_ID = bytes.fromhex("b7e2fc6b9e1f88662069a774739b63c25fbff68ac69759ddeb4d830cdba4652f")
REV = bytes.fromhex("36ba88abc60ec58ad75be6da39c65dba315de5dc6fff9e3e72f533dc291b83f7")
TP_ID = bytes.fromhex("194834c3c545fac7ff8e0c891069325dae733d08756471eb90761466f13e59a0")
COMMAND_ID = bytes.fromhex("56e6b1ade092028f83cc59bc218d67ad45439ab231bdbb01be8c9d230e7d314a")
CONTROL_ID = bytes.fromhex("dec7680ca4a73142a836516b06ab7189230f55f7a38d3d34180e21bfb65dda96")
SCOPE_ID = bytes.fromhex("3a9c32c1b5a452d2ecff8a7c7e83092066d215fe3aea628ebcfd9d1a3707ce9d")
PARITY_SCOPE_ID = bytes.fromhex("3f2427fe4654bb54c0826ac8d5f9019a7814412d3ea2013357b82ec8f5cad011")
SPEC_ID = bytes.fromhex("d935a22be5267f0574ef9dc903c52cd5ef9b4a05fb8365395107629f078197f3")
ENV_ID = bytes.fromhex("31015a7c146ccfb39ff158e7d5302e231efc0e95ed365e12571cccb01188675f")
RECEIPT_ID = bytes.fromhex("202a755795e3aae589e2c94772d3df3d5e8cfdf30f5ba0db6c4a5d47119fcdd4")
PARITY_ID = bytes.fromhex("43c9511979b06c9b4f1229ca924810769d88cbd189e60dc0b2ab578b149bd065")
PASS_ID = bytes.fromhex("beedf3fb8f89d3c7449075f3a23ea9d68f4e38fe33a79d20cea3de1bd3a9170c")
NEG_ID = bytes.fromhex("da1a9e91a0790fbf8b31617e88a6d41b57b0973210e392c93f6fafd219fa10d8")
QUAL_ID = bytes.fromhex("316e67505746d26a4fbfa5c9b1e371626433807902d989eccb5c15151a70e8fb")
LAND_ID = bytes.fromhex("9659ff967b9ec58b257887072973d29657c0e6eab9d8925a12fc7c48d2db3e10")
DISPATCH_ID = bytes.fromhex("b5bb6c478d8c332bea1d4cbe0df45d09f08ffb409b54b24963e3592c4bea78a4")
BUILD_ID = bytes.fromhex("0db7c40aa132fbfac023dbae501f673eebecc293fe0cb1f00f3087c37e92ed99")
SETTLE_ID = bytes.fromhex("fb69cba5d6a11e6d74bde099828ae0d49f490a5b39ceb644a5ef16bbee9da745")
PUBLISH_ID = bytes.fromhex("b545b1e6bba607bcafef8caa3c7a9bb53876b9f7ca67e8c1d169d96cb201c8cb")
FAIL_ID = bytes.fromhex("d048032e50e1d2118f126683d860c025226cb81fb8e09c58be8720c3b49ae575")
RECOVER_ID = bytes.fromhex("f928ea9cab53919a5d5b4362fae1acb7e251c91713f5f43c4b15644ed2c0184b")

ALICE, BOB = "usr_alice", "usr_bob"
SIGNER = b"\x55"*32
CHECK = "rust:compile"
BUILD = "ios:archive"
LINKS = [[1, [b"a"]], [1, [b"b"]]]
ORIGINS = [["chg_1", b"\x11"*32, 10, "sym_a"], ["chg_2", b"\x22"*32, 20, "sym_b"]]


def conflict(sources):
    positive = [[t, o] for t, o in zip(LINKS, sources, strict=True)]
    return [1, True, False, [["link.txt", [4, [None, positive]]]]]


A = conflict(ORIGINS)
B = conflict(ORIGINS[::-1])
FRAME = b"\x01\x00\x01"+encode(EMPTY_TREE)
PART = [1, None, True, 8, EMPTY_FRAME_ID, 0, FRAME]
PROV = [ALICE, 0, ALICE, None, None, "thr_1", None, None]
EDITS = {"main.rs": [0, [*FILE[1], None, None]]}
HEADER = [1, "ds", "chg_1", None, [], EDITS, TREE, True, 1, "init main.rs", PROV, 1210]
TREEPACK = archive(1, TP_ID, [(id_, len(body), k, bytes([1, 0, k])+body)
                              for id_, k, body in [(TREE, 1, encode(DIRECTORY)), (REV, 6, encode(HEADER))]])
DP = [pack_key("ds", 2, DATA_PACK), "ds", DATA_PACK, 2, 1153, 1, 16, 1073]
TP = [pack_key("ds", 1, TP_ID, ULID[:-1]+"X"), "ds", TP_ID, 1, 1462, 2, 276, 1122]
PINS = [DP, TP]
ENROLL = [SIGNER, "run_1", "ds", "linux", 1, ["prod"], 2]
COMMAND = [1, 1, ALICE, "idem_ctl3", 1240, 1840, [4, ENROLL]]
CONTROL = [1, CTL, 3, SEAL_ID, 1, 1250, [[4, [*ENROLL, ALICE, "idem_ctl3", b"\x71"*32]]]]
SCOPE = [1, False, {"main.rs": [0, [BLOB, False, 13]]}, [[None, ["main.rs"]]]]
WHOLE = change(SCOPE, [1], True)
SPEC = [1, CHECK, ["cargo", "check"], True, False, False, True, {}, ["**/*.rs", "Cargo.toml"], 1, 0]
ENV = [1, SPEC[2], {"CARGO_BUILD_JOBS": "4"}, b"\x91"*32, b"\x92"*32, []]
RECEIPT = [1, "ds", SIGNER, CHECK, SPEC_ID, 1, "linux", "default", TREE, SCOPE_ID, None, True, 0,
           ENV_ID, 0, True, True, 4, {}, None, 1260, 1280]


def origin(n, request_byte, kind=0, job=CHECK):
    return ["ds", kind, job, n, "run_1", SIGNER, bytes([request_byte])*32, 1]


PASS = [1, origin(1, 0x44), [0, [encode(RECEIPT), SIG]]]
NEG = [1, origin(2, 0x46), [1, [1, None, 1, True, True, 0, None, "error[E0308]: mismatched types"]]]
QUAL = [CHECK, SPEC_ID, "linux", 1, REV, TREE, RECEIPT_ID, PARITY_ID, NEG_ID, EMPTY,
        "error[E0308]", PINS, ALICE, ALICE, "idem_qual1", b"\x72"*32]
ITEM = ["chg_1", REV, BOB, BOB, 1290, REV, None, TREE, 1310, True]
LAND = [1, "main", ALICE, ALICE, 1315, None, [ITEM], PINS, None, None, []]
JOB = origin(3, 0x45, 2, BUILD)
DISPATCH = [JOB, None]
SETTLE = [JOB, 0, [BUILD_ID, [BLOB], [DP]]]
ARTIFACTS = {"app/acme.ipa": [0, [BLOB, BLOB, False, 13, "ipa", {"arch": "arm64"}]]}
PUBLISH = [ULID[:-1]+"W", "ios", REV, TREE, BUILD_ID, ENV_ID, {"cf_bundle_version": "1"}, PROV,
           ARTIFACTS, [], PINS, ALICE, ALICE, "idem_rel1", b"\x73"*32]
REPO = [[1, DS, i, prev, 1, at, [[tag, payload]]]
        for i, (prev, at, tag, payload) in enumerate((
            (ISSUE_ID, 1300, 10, QUAL), (QUAL_ID, 1320, 2, LAND), (LAND_ID, 1335, 8, DISPATCH),
            (DISPATCH_ID, 1390, 9, SETTLE), (SETTLE_ID, 1420, 12, PUBLISH)), 1)]
BINDING = ["ds", "main", "chg_2", 1, b"\x85"*32, REV, CHECK, SPEC_ID, 4]
FAIL = [1, origin(4, 0x47), [1, [1, BINDING, 1, True, True, 0, None, "compile failed"]]]
RECOVER = [1, FAIL[1], 1430, [1, [True]]]
RECORDS = (A, B, PART, HEADER, COMMAND, CONTROL, SCOPE, SPEC, ENV, RECEIPT, PASS, NEG, *REPO, FAIL, RECOVER)
LENGTHS = (128, 128, 49, 182, 89, 159, 63, 55, 104, 218, 385, 138, 712, 543, 144, 376, 765, 252, 103)


def auxiliary():
    """Retain synthetic sharded inputs to detect changes to the earlier codec."""
    records = tuple(map(encode, RECORDS))
    require(tuple(map(len, records)) == LENGTHS, "Wrong regression record sizes")
    for raw in records:
        require(encode(decode(raw)) == raw, "Noncanonical auxiliary record")
    return records


def known_answers():
    auxiliary()
    for name, value, digest in (
            ("jframe", VECTORS[2], SEAL_ID), ("jframe", VECTORS[3], ISSUE_ID),
            ("tree", A, TREE_A), ("tree", B, TREE_B), ("rev", HEADER, REV),
            ("op-sign", COMMAND, COMMAND_ID), ("jframe", CONTROL, CONTROL_ID),
            ("scope", SCOPE, SCOPE_ID), ("scope", WHOLE, PARITY_SCOPE_ID),
            ("check-spec", SPEC, SPEC_ID), ("env-fp", ENV, ENV_ID), ("receipt", RECEIPT, RECEIPT_ID),
            ("settlement", PASS, PASS_ID), ("settlement", NEG, NEG_ID),
            *(("jframe", record, h) for record, h in zip(
                REPO, (QUAL_ID, LAND_ID, DISPATCH_ID, SETTLE_ID, PUBLISH_ID), strict=True)),
            ("settlement", FAIL, FAIL_ID), ("recover-job", RECOVER, RECOVER_ID)):
        yield name, prefix(name)+encode(value), digest
    yield "projected", FRAME, EMPTY_FRAME_ID
    yield "pack", TREEPACK[:-64], TP_ID


POLICY_CHECK = [SPEC_ID, "linux", 1, ["default"], [ENV_ID], 50, 1]
POLICY = [1, [4, 5], 1, [], [], {CHECK: POLICY_CHECK}, {}, {}, {}, {}, [], []]
APPROVAL = [1, "ds", "chg_1", REV, TREE, None, BOB, BOB, 0, "thr_2", 1290]
LOCK = [1, 0, [[0, ["a", "1.0", "Cargo.toml"]], [1, ["b", "1.0", "registry+index", "abc"]]],
        [["a", "b", 0]], ["a", "b"]]
EXTERNAL = [1, ["oci://release", 1, TREE, "image", {}]]
WAIVER = ["ds", "main", None, SPEC_ID, ENV_ID, REV, [CHECK], "blocked"]
BUNDLE = [1, "ds", *PUBLISH[:10]]
LEASE = [1, "run_1", SIGNER, "linux", 1, ["default"], 8000, 2048]
OFFER = [1, PASS[1], None, TREE, None, TREE, SCOPE_ID, SPEC, 0, 1500, None]
SUBMIT = [1, 1, "ds", "chg_1", ULID, [], None, EDITS, 1, "init main.rs", "idem"]
CLAIMS = [1, bytes(16), b"\xb2"*32, ALICE, 0, ALICE, None, "t", "ds", 33,
          [None], [], [None], [], [], 0, 1, 2000]
RESERVATION = [1, 1, "ds", "main", encode(CLAIMS), [RECEIPT_ID], [ITEM], PINS, None,
               None, [["lib", "dev", None, 4], ["lib", "main", REV, 5]], 1315, 1515, 0, 2]
SAMPLES = (SCOPE, SPEC, ENV, EXTERNAL, POLICY_CHECK, APPROVAL, LOCK, ["ds", "prod", 0, "m/1"],
           WAIVER, BUNDLE, LEASE, OFFER, [1, JOB, 1024, 1340], [1, False, 1500], [1, JOB],
           [1, 4, BUILD_ID], SUBMIT, [1, REV, TREE, [REV], 2], RESERVATION,
           [1, ULID, "bkp_01", 2, 4], [1, ULID, ALICE, 1200], [1, [DS, 4, 0]])


def records():
    for raw in auxiliary():
        yield 82, [raw], True
    for tag, record in ((1, A), (1, B), (6, HEADER)):
        yield 107, [tag, encode(record)], True
    yield 103, [TP_ID, TREEPACK], True
    for frame in (CONTROL, *REPO):
        raw = encode(frame)
        yield 85, [raw], True
        for n in (1, len(raw)//2, len(raw)-1):
            yield 85, [raw[:n]], False
        for body in (frame[6][0][1][:-1], frame[6][0][1]+[None]):
            yield 85, [encode(change(frame, [6, 0, 1], body))], False
    for tag, record in enumerate(SAMPLES):
        raw = encode(record)
        yield 137, [tag, raw], True
        for invalid in (raw[:-1], raw+b"\0", encode(record[:-1]), encode(record+[None]), encode([])):
            yield 137, [tag, invalid], False
    for tag, path, value in (
            (0, [2], {"a": SCOPE[2]["main.rs"], "a/b": SCOPE[2]["main.rs"]}),
            (0, [3], [["x", []], [None, []]]), (0, [3, 0, 0], ""), (0, [3, 0, 1], ["z", "a"]),
            (0, [3, 0, 1], ["a", "a"]), (0, [3, 0, 1], ["a", "A"]), (0, [3, 0, 1], ["../lib"]),
            (1, [1], "x:y:z"), (1, [2], []), (1, [7], {"bad/": [TREE, False]}), (1, [10], 9),
            (2, [1], [""]), (2, [2], {"": "0"}), (2, [4], bytes(31)), (2, [5], [["path/x", TREE]]),
            (3, [0], 2), (3, [1, 1], 2), (3, [1, 2], TREE[:-1]), (4, [3], ["v", "v"]),
            (4, [4], [ENV_ID]*2), (4, [4], []), (4, [5], 0), (5, [8], 2), (5, [9], "a/b"),
            (6, [1], 2), (6, [2, 1, 1, 3], ""), (6, [3, 0, 2], 3), (7, [2], 4), (7, [3], "bad/"),
            (8, [6], []), (8, [6], ["a/b:c"]), (8, [7], ""), (9, [2], ULID.lower()),
            (9, [11], ["z", "a"]), (9, [11], ["a"]*2), (10, [5], []), (10, [6], 2**32),
            (11, [2], 0), (11, [7, 3], False), (11, [7, 6], False), (11, [8], M),
            (12, [3], M), (13, [1], 0), (14, [1, 0], "bad/id"), (15, [2], b""),
            (16, [5], [REV]*17), (16, [7], {"a/": [4, []]}), (17, [3], []), (17, [4], 8),
            (18, [2], "other"), (18, [4], encode(change(CLAIMS, [9], 1))),
            (18, [4], encode(change(CLAIMS, [17], 1315))), (18, [5], [b""]), (18, [6, 0, 9], False),
            (18, [10], RESERVATION[10][::-1]), (18, [10], [RESERVATION[10][0]]*2),
            (18, [10, 0, 2], b""), (18, [10, 0, 3], M), (18, [12], 1315),
            (18, [13], 9), (18, [14], M-8194), (19, [3], 0), (20, [1], ".."), (21, [1, 2], 32)):
        yield 137, [tag, encode(change(SAMPLES[tag], path, value))], False
    for tag, value in ((0, WHOLE), (0, [1, True, {"a": [1, [b"outside"]], "b": [2, [bytes(20)]]}, []]),
                       (3, ARTIFACTS["app/acme.ipa"]), (4, change(POLICY_CHECK, [5], None)),
                       (7, ["ds", None, 3, "a"]), (11, None), (11, change(change(OFFER, [7, 6], False), [2], 0)),
                       (16, change(SUBMIT, [7], {"x": [3, A[3][0][1][1]]})),
                       (18, change(RESERVATION, [13], 8)), (21, [0, 1]), (21, [1, [CTL, 0, 31]])):
        yield 137, [tag, encode(value)], True
    for tag in (11, 13, 14, 15, 16, 18):
        for body in (DISPATCH, SETTLE, QUAL, PUBLISH):
            yield 85, [encode(change(REPO[2], [6], [[tag, body]]))], False
    for field, value in ((1, [1, "other"]), (4, 2), (6, [[8, [JOB, []]]])):
        yield 85, [encode(change(REPO[2], [field], value))], False
    for f in (REPO[0], REPO[1], REPO[3], REPO[4]):
        yield 85, [encode(change(f, [1], [1, "other"]))], False
    for i, t in ((1, M-60000), (1, M-60001), (2, 0)):
        yield 85, [encode(change(change(VECTORS[0], [4], i), [5], t))], i == 1 and t < M-60000
    for ix, value in ((0, 0), (1, ["check", "sub"]), (2, 0), (3, [".", "."])):
        yield 142, [encode(change(POLICY, [ix], value))], None
    for i in (6, 7, 8, 9):
        yield 142, [encode(change(POLICY, [i], {"x": []}))], False
    yield 142, [encode(POLICY)], prefix("policy")+encode(POLICY)


def envelope(body, sig=SIG):
    return encode([encode(body), sig])


def settlements():
    for value in (RECEIPT, change(RECEIPT, [10], bytes(32))):
        yield 138, [encode(value)], prefix("receipt")+encode(value)
    for i, invalid in enumerate((2, "a/b", b"", "/x", b"s", 2, "r:", "", 1, None, False, 0, M,
                                 bytes(31), 1, False, False, 2**32, [], 0, 1281, M)):
        altered = change(RECEIPT, [i], invalid)
        yield 138, [encode(altered)], None
        yield 139, [envelope(change(PASS, [2, 1], [encode(altered), SIG])), True, True], None
    for i, invalid in ((1, "abc"), (2, b"z"*32), (3, "rust:other")):
        bad = change(PASS, [2, 1, 0], encode(change(RECEIPT, [i], invalid)))
        yield 139, [envelope(bad), True, True], None
    for b in (PASS, NEG, FAIL, [1, JOB, [2, [1, True, "cancel"]]], [1, JOB, [2, [1, False, ""]]]):
        for verified in (True, False):
            for inner in (True, False):
                want = [b[1][3], b[2][0]] if verified and (inner or b != PASS) else None
                yield 139, [envelope(b), verified, inner], want
        for raw in (envelope(b, SIG[:-1]), encode(b), envelope(b)+b"\0"):
            yield 139, [raw, True, True], None
    for arm in ([0, []], [1, PASS[2][1]], [2, [1, True, "x"*4097]], [3, []]):
        yield 139, [envelope(change(PASS, [2], arm)), True, True], None
    for value, expected in (([0, []], [0, False]), ([1, [True]], [1, True]), ([1, [False]], None),
                            ([2, [0, 0, True]], [2, True]), ([2, [1, 1, False]], [2, False]),
                            ([2, [2, 0, False]], [2, False]), ([2, [0, 1, True]], None),
                            ([2, [1, 0, True]], None), ([3, []], None)):
        msg = envelope(change(RECOVER, [3], value))
        yield 140, [msg, encode(RECOVER[1]), True], expected
        yield 140, [msg, encode(RECOVER[1]), False], None
    for i, other in enumerate(("else", 1, "other", 17, "a", TREE, TREE, 2)):
        yield 140, [envelope(RECOVER), encode(change(RECOVER[1], [i], other)), True], None
        yield 144, [encode(change(JOB, [i], other)), encode(SETTLE), 3, 4], False
    for n in (2, 3, 4):
        yield 144, [encode(JOB), encode(SETTLE), 3, n], n == 4
    for k in range(4):
        job = origin(3, 0x45, k, "stage/unit")
        for t in range(3):
            for retained in (None, SETTLE[2]):
                # A passing Check / DeployStep may also retain outputs.
                yield 144, [encode(job), encode([job, t, retained]), 3, 4], (
                    t == 0 if retained else t != 0 or k not in (1, 2))
        for ext in (None, [ULID, "prod", PUBLISH[0], TREE]):
            msg = change(REPO[2], [6, 0, 1], [job, ext])
            yield 85, [encode(msg)], (k == 3) == (ext is not None)
    yield 85, [encode(change(REPO[2], [6, 0, 1], [origin(3, 1, 3, "ns:deploy"),
                                                 [ULID, "prod", PUBLISH[0], TREE]]))], False


def root_commands():
    args = [envelope(COMMAND), ALICE.encode(), 1, 1250, True, COMMAND_ID, encode(CONTROL)]
    signed = prefix("op-sign")+encode(COMMAND)
    corrected = change(CONTROL, [6, 0, 1, 9], COMMAND_ID)
    yield 141, args, [signed, False]
    yield 141, change(args, [6], encode(corrected)), [signed, True]
    for i, bad in ((1, b"absent"), (2, 2), (3, 1239), (3, 1840), (4, False)):
        yield 141, change(args, [i], bad), None
    for i, bad in enumerate((2, 0, "", "", 1840, M, [22, []])):
        yield 141, change(args, [0], envelope(change(COMMAND, [i], bad))), None
    for i, bad in enumerate((TREE, "other", "repo", "mac", 0, ["qa"], 1, "other", "other", TREE)):
        yield 141, change(args, [6], encode(change(corrected, [6, 0, 1, i], bad))), [signed, False]


def sessions():
    revs = [bytes([i])*32 for i in range(5)]
    for outcome, lo, hi in ((True, 3, 4), (False, 1, 2), (None, 0, 4)):
        for policy in (True, False):
            for changed in (True, False):
                history = [1, ULID, "ds", "main", CHECK, revs[-1], changed, revs, [0, 2, 4],
                           [True, True, outcome, True, False], 2, lo, hi, 3]
                event = ([0, [hi, revs[hi], "culprit", policy and not changed]] if hi == lo+1 else
                         [1, [lo+1, hi, revs[lo+1:hi+1]]])
                args = [2, encode(history), policy, b"culprit"]
                yield 143, args, [2, encode(event)]
                yield 143, change(args, [0], 1), None
                for field, value in ((5, REV), (7, revs[:4]), (8, [0, 2, 2, 4]), (8, [0, 2, 3]),
                                     (9, [True, True, True, False, None]), (10, 3), (11, hi), (12, 5), (13, 2**32)):
                    yield 143, change(args, [1], encode(change(history, [field], value))), None
                yield 143, change(args, [1], encode(change(history, [10], 0))), [0, None]
                other = change(change(history, [11], 0), [12], 1)
                yield 143, change(args, [1], encode(other)), [2, None]


# Additional positive closure examples are independent of sharded WIRE-VEC-03.
# Only their structure and physical presence are tested. Signatures are opaque.
PARITY = change(change(RECEIPT, [9], PARITY_SCOPE_ID), [11], False)
BUILD_RECEIPT = change(change(RECEIPT, [3], BUILD), [18], ARTIFACTS)
SIGNED = tuple(encode([encode(body), SIG]) for body in (RECEIPT, PARITY, NEG, BUILD_RECEIPT))
EX_PARITY = bytes.fromhex("22014b832ce6331dc9fa9e846e9aa0e4a045d72dcc7babc19a4c4edc84344892")
EX_BUILD = bytes.fromhex("04060f4d40ccd106c1f1c08a66e85d51ce182c22ac9aeed8266e3d473e274897")
EX_BLOB_0 = bytes.fromhex("193e9b630ca1fb6ebf5f9b8281cc1a2589005ac15dfb48c447df313c1000c042")
EX_BLOB_1 = bytes.fromhex("4114037b53b0a2deac64714bfb94f270866593f109ab31e52f29b48b0d19a3f5")
EX_BLOB_2 = bytes.fromhex("198997e99305042af36984150ce0871d60106275aebc6e98f316b6b822b13c93")
EX_BLOB_3 = bytes.fromhex("7fd09afc20d7a2183304b8fe3cc189cff9a6896b81e65f529a055326acc3fe1a")
EX_DATA = bytes.fromhex("98c7f397ee250a5efb2039b6993449fbe5c62da1545eccdc7325fc2ec53dd8d6")
EX_EMPTY = bytes.fromhex("ba9162bcf15cb985effa6df40f1628b25ca21e55976ac34ade94a1122560c634")

EX_IDS = (EX_BLOB_0, EX_BLOB_1, EX_BLOB_2, EX_BLOB_3)
SUPPLEMENT = archive(2, EX_DATA, [(mid, len(raw), 3, b"\1\0\3"+raw)
                                  for mid, raw in zip(EX_IDS, SIGNED, strict=True)])
NEG_TREE = archive(1, EX_EMPTY, [(EMPTY, len(encode(EMPTY_TREE)), 1, FRAME)])


def extra_answers():
    yield "parity", prefix("receipt")+encode(PARITY), EX_PARITY
    yield "build", prefix("receipt")+encode(BUILD_RECEIPT), EX_BUILD
    for raw, mid in zip(SIGNED, EX_IDS, strict=True):
        yield "blob", raw, mid
    yield "supplement", SUPPLEMENT[:-64], EX_DATA
    yield "empty tree pack", NEG_TREE[:-64], EX_EMPTY
    yield "visible frame", VISIBLE_FRAME, VISIBLE_ID
    yield "relative spec", prefix("check-spec")+encode(DIFF_SPEC), DIFF_ID


def history():
    from .pack_vectors import known_answers as base_answers, packs

    answers = [*base_answers(), *known_answers(), *extra_answers()]
    chain = [[x, v] for k, x, v in answers if k in {"jframe", "GenesisBootstrap", "CreateRepository"}]
    cs = list(map(encode, [*VECTORS[:3], CONTROL]))
    rs = list(map(encode, [VECTORS[3], *REPO]))
    # Unenrolled approver persists even with both hash chains intact.
    yield 145, [b"ds", cs, rs, chain], [True, True, False]
    yield 145, [b"ds", cs[1:], rs, chain], [False, True, False]
    yield 145, [b"ds", cs, rs[1:], chain], [True, False, False]
    yield 145, [b"ds", cs, rs, chain[1:]], [False, True, False]
    yield 145, [b"dt", cs, rs, chain], [True, False, False]
    yield 145, [b"ds", cs, rs[:-1]+[rs[-1]+b"\x00"], chain], None
    bob = [1, CTL, 4, CONTROL_ID, 1, 1255, [[2, [BOB, 0, BOB, b"\x81"*32, ALICE, "enrol", b"\x82"*32]]]]
    yield 145, [b"ds", [*cs, encode(bob)], rs, chain], [True, True, True]

    def archive_row(k, digest, raw, count, suffix):
        width = 1024+count*49
        return [pack_key("ds", k, digest, ULID[:-1]+suffix), "ds", digest, k, len(raw),
                count, len(raw)-64-width, width]
    signed = archive_row(2, EX_DATA, SUPPLEMENT, 4, "S")
    empty = archive_row(1, EX_EMPTY, NEG_TREE, 1, "T")
    store = [[meta[0].encode(), body, meta[2]] for meta, body in
             ((DP, packs()[0]), (TP, TREEPACK), (signed, SUPPLEMENT), (empty, NEG_TREE))]
    digests = [[x, v] for k, x, v in answers if k not in {"jframe", "GenesisBootstrap", "CreateRepository"}]
    pins = sorted([DP, TP, signed, empty], key=lambda meta: meta[0])
    new_qual = change(change(QUAL, [7], EX_PARITY), [11], pins)
    new_settle = [JOB, 0, [EX_BUILD, [BLOB], pins]]
    new_pub = change(change(PUBLISH, [4], EX_BUILD), [10], pins)
    for i, original, replacement in ((0, [True]+[False]*4, new_qual),
                                      (3, [False, True], new_settle),
                                      (4, [True, True, False], new_pub)):
        entry, = REPO[i][-1]
        args = [encode(entry), store[:2], digests]
        yield 146, args, original
        # Additional unpinned Packs are never considered.
        yield 146, [encode(entry), store, digests], original
        new = [encode([entry[0], replacement]), store, digests]
        yield 146, new, [True]*len(original)
        for pos in range(len(store)):
            yield 146, change(new, [1], store[:pos]+store[pos+1:]), None
            raw = store[pos][1]
            yield 146, change(new, [1, pos, 1], raw[:3]+bytes([raw[3]^1])+raw[4:]), None
        for answer in (EX_BLOB_0, EX_DATA, EX_EMPTY, BLOB, TREE, REV):
            yield 146, change(new, [2], [p for p in digests if p[1] != answer]), None
    yield 147, [encode(FAIL), encode(RECOVER)], True
    for index, value in ((0, "dt"), (1, 1), (2, "other"), (3, 5), (4, "runner"),
                         (5, bytes(32)), (6, bytes(32)), (7, 2)):
        yield 147, [encode(FAIL), encode(change(RECOVER, [1, index], value))], index >= 4
    yield 147, [encode(FAIL), encode(change(RECOVER, [3, 1, 0], False))], None


VISIBLE_FRAME = b"\1\0\1"+encode(DIRECTORY)
VISIBLE_ID = bytes.fromhex("2cc8f14c1299504080e8b6a0ba96d5fd50816bd94403fc9b8729460ca84438e9")


def projection():
    def claims(allow, deny, verbs=33):
        return envelope([*CLAIMS[:9], verbs, allow, deny, *CLAIMS[12:]])

    paths = [None, b"src", b"src/a", b"src/private", b"src/private/sub", b"srcx", b"other"]
    truth = [True]*len(paths)
    none = [False]*len(paths)
    for allow, deny, read, entire in (
            ([None], [], truth, truth), ([], [], none, none), ([None], [None], none, none),
            (["src"], [], [False, True, True, True, True, False, False],
             [False, True, True, True, True, False, False]),
            (["src"], ["src/private"], [False, True, True, False, False, False, False],
             [False, False, True, False, False, False, False]),
            ([None], ["src/private"], [True, True, True, False, False, True, True],
             [False, False, True, False, False, True, True])):
        full = allow == [None] and not deny
        for verbs in (1, 0, 3):
            args = [claims(allow, deny, verbs), 1, 0, True, True, paths]
            yield 149, args, [full, read if verbs else none, entire]
            for i, bad in ((1, 0), (1, 2000), (2, 1), (3, False), (4, False),
                           (5, [b""]), (5, [b"src//a"]), (5, [b"src/.."])):
                yield 149, change(args, [i], bad), None

    token = claims(["src"], [])
    table = [[FRAME, EMPTY_FRAME_ID], [VISIBLE_FRAME, VISIBLE_ID]]
    raw = [token, 999, 0, True, True, True, [encode(PART)], table]
    yield 148, raw, [False, False, False, False]
    yield 148, change(raw, [6], [encode(change(PART, [2], False))]), [False, False, False, True]
    for i, error in ((0, claims([None, "src"], [])), (0, claims(["src"], [], 0)), (1, 2000),
                     (3, False), (4, False), (6, []), (6, [encode(PART)]*2), (7, [])):
        yield 148, change(raw, [i], error), None
    for field, value in ((1, ""), (1, "src"), (3, 9), (4, VISIBLE_ID), (5, 1), (6, FRAME[:-1])):
        yield 148, change(raw, [6], [encode(change(PART, [field], value))]), None
    for path in (None, "src", "src/a", "other"):
        for dict_ok in (True, False):
            for direct in (True, False):
                visible = [1, path, direct, len(VISIBLE_FRAME), VISIBLE_ID, 0, VISIBLE_FRAME]
                mode = dict_ok and path in ("src", "src/a")
                yield 148, [*raw[:5], dict_ok, [encode(visible)], table], [False, True, mode, mode == direct]


def retention():
    for job in (PASS[1], JOB, origin(8, 0x11, 1, "regen")):
        for required in (True, False):
            for strict in (True, False):
                for safe in (True, False):
                    spec = change(change(SPEC, [3], strict), [6], safe)
                    pure = job[1] == 0 and strict and safe
                    entry = [job, 0, [RECEIPT_ID, [], [DP]]]
                    args = [required, 5, 6, encode(job), encode(spec), encode(entry)]
                    yield 153, args, [pure, not pure, required or not pure]
                    for i in (0, 4, 5):
                        yield 153, change(args, [2], i), [pure, False, False]
                    for bad in ([job, 0, None], [job, 1, None], [job, 2, None],
                                [job, 0, [RECEIPT_ID, [], []]], change(entry, [0, 5], bytes(32))):
                        yield 153, change(args, [5], encode(bad)), [pure, False, False]
                    yield 153, change(args, [4], b""), None


DIFF_SPEC = change(SPEC, [4], True)
DIFF_ID = bytes.fromhex("02c829a49199fc40c7c8da94675653ed770e88bdc79b8828c204332a6e93dbb5")


def decisions():
    lookup = [[prefix("check-spec")+encode(SPEC), SPEC_ID],
              [prefix("check-spec")+encode(DIFF_SPEC), DIFF_ID]]
    cut = [1330, 1400, 0, 0, TREE, EMPTY, SCOPE_ID, bytes(32), [SIGNER], [], True]
    right = change(cut, [4], TREE_A)
    proofs = [[envelope(RECEIPT), True]]
    args = [b"ds", encode(SPEC), encode(POLICY_CHECK), True, cut, right, proofs, lookup]
    yes, no = [True]*4, [False]*4
    yield 155, args, yes
    yield 155, change(args, [3], False), [True, True, False, False]
    yield 155, change(args, [0], b"repo"), no
    yield 155, change(args, [4, 10], False), [True, True, True, False]
    yield 155, change(args, [5, 10], False), [True, False, True, False]
    for path, invalid in (([1], encode(DIFF_SPEC)), ([2], encode(change(POLICY_CHECK, [6], 2))),
                          ([4, 1], 1329), ([4, 1], M), ([4, 2], M), ([5, 3], M),
                          ([5, 4], bytes(31)), ([4, 8], [bytes(31)]), ([7], [])):
        yield 155, change(args, path, invalid), None
    yield 155, change(change(args, [4, 2], 1), [4, 3], M-1), None
    for i, bad in ((0, 1279), (0, 1331), (2, 1), (3, 1), (6, EMPTY), (8, []), (9, [SIGNER])):
        yield 155, change(args, [4, i], bad), [False, True, False, False]
        yield 155, change(args, [5, i], bad), [True, False, True, False]
    for i, bad in ((0, 2), (1, "other"), (2, TREE), (3, "other"), (4, EMPTY), (5, 0), (6, "mac"),
                   (7, "debug"), (9, TREE_A), (10, bytes(32)), (11, False), (12, 1), (13, EMPTY),
                   (14, 1), (15, False), (16, False), (17, 0), (20, 1281), (21, 1331)):
        invalid = [envelope(change(RECEIPT, [i], bad)), True]
        yield 155, change(args, [6], [invalid]), no
        yield 155, change(args, [6], [invalid, *proofs]), yes
    yield 155, change(args, [6, 0, 1], False), no
    yield 155, change(args, [6], []), no
    # A decision must use one row. Independent valid rows at two roots
    # cannot authorize skipping a base-relative check between them.
    split = [[envelope(change(RECEIPT, [i], v)), True] for i, v in ((7, "other"), (17, 0))]
    yield 155, change(args, [6], split), no
    rows = [[envelope(change(RECEIPT, [12], 5)), True]]
    bumped = change(change(args, [4, 2], 2), [4, 3], 3)
    yield 155, change(bumped, [6], rows), [True, False, True, False]
    diff_entry = change(POLICY_CHECK, [0], DIFF_ID)
    diff = change(change(RECEIPT, [4], DIFF_ID), [10], bytes(32))
    left = [b"ds", encode(DIFF_SPEC), encode(diff_entry), True, cut, right, [[envelope(diff), True]], lookup]
    yield 155, left, yes
    yield 155, change(left, [6, 0, 0], envelope(change(diff, [10], None))), no
    yield 155, change(left, [4, 5], TREE), [False, True, False, False]
    pair = change(left, [5, 7], ENV_ID)
    alternate = [envelope(change(diff, [10], ENV_ID)), True]
    yield 155, change(pair, [6], [*left[6], alternate]), [True, True, True, False]


def issued_pass():
    q = change(BINDING, [8], PASS[1][3])
    prior = [encode(BINDING), False]
    args = [encode(PASS[1]), encode(q), TREE, EMPTY, envelope(PASS), encode(q), REV, [prior], True, True]
    yield 156, args, [True, True, 0, False]
    for i, bad in ((0, encode(NEG[1])), (2, TREE_A), (3, b""), (4, envelope(NEG)), (8, False), (9, False)):
        yield 156, change(args, [i], bad), [False, False, 1, False]
    # The still-live admission is different, even though the head is unchanged.
    for i, bad in ((5, None), (6, TREE_A), (5, encode(change(q, [3], 2)))):
        yield 156, change(args, [i], bad), [True, False, 1, False]
    yield 156, change(args, [7], [prior, [encode(q), True]]), [True, False, 1, False]
    yield 156, change(args, [7], [prior, prior]), None
    # The Pass payload does not encode the admission. These two supplied
    # issuance contexts remain distinguishable only through retained data.
    other = encode(change(q, [3], 2))
    yield 156, change(args, [1], other), [True, False, 0, False]
    yield 156, change(change(args, [1], other), [5], other), [True, True, 0, False]


def qualifications():
    table = [[prefix("receipt")+encode(RECEIPT), RECEIPT_ID],
             [prefix("receipt")+encode(PARITY), EX_PARITY],
             [prefix("settlement")+encode(NEG), NEG_ID]]
    q = change(QUAL, [7], EX_PARITY)
    args = [b"ds", encode(q), envelope(RECEIPT), envelope(PARITY), envelope(NEG),
            [True]*3, table, encode(NEG[1]), SPEC_ID, EMPTY, 1, True, [[SIGNER], [], 0, 0, 0]]
    yield 157, args, [True, True]
    yield 157, change(args, [1], encode(QUAL)), None
    for i in range(3):
        yield 157, change(args, [5, i], False), None
        yield 157, change(args, [6], table[:i]+table[i+1:]), None
        yield 157, change(args, [2+i], b""), None
    for i, bad in ((0, b"other"), (7, encode(PASS[1])), (8, EMPTY), (9, TREE), (10, 5)):
        yield 157, change(args, [i], bad), [False, True]
    for i, bad in ((0, []), (1, [SIGNER]), (2, 1), (3, 1), (4, 1), (2, M)):
        yield 157, change(args, [12, i], bad), [True, False]
    for i, bad in ((0, "test"), (1, TREE_A), (2, "macos"), (3, 0), (5, TREE_A), (9, TREE),
                   (10, "same message"), (7, RECEIPT_ID)):
        args2 = change(args, [1], encode(change(q, [i], bad)))
        if i == 7:
            args2[3] = args2[2]
        yield 157, args2, [False, True]


def delivery_footprints():
    # Match the selectors to the wire entries. Supplied facts correspond to
    # already-authenticated job/receipt evidence, as in FrameArgs.
    g = [ALICE, ALICE, b"A"*16, b"I"*32]
    hints = {8: [5, g, SCOPE_ID], 9: [6, g],
             10: [7, g, SIGNER, b"W"*32, b"N"*32, SCOPE_ID, PARITY_SCOPE_ID],
             12: [8, g, SIGNER]}
    entries = {8: DISPATCH, 9: SETTLE, 10: QUAL, 12: PUBLISH}

    def case(batch, hs, result, past=()):
        raw = [1, DS, 5, ISSUE_ID, 1, 1500, batch]
        evidence = [[5, True, hint] for hint in hs]
        aux = [["ds"], 5, 1, 1, 1600, False, 0, evidence, ISSUE_ID, list(past), False]
        return 100, [encode(raw), encode(aux)], result

    ok, no = [True, True], [False, False]
    for tag, payload in entries.items():
        x = [tag, payload]
        hint = hints[tag]
        yield case([x], [hint], ok)
        yield case([x], [None], None)
        yield case([x, x], [hint, hint], no)
        rights = [[1, ALICE], [3, g[2]], [4, g[3]]]
        for subj in [*rights, [0, SIGNER], [0, b"N"*32], [0, b"W"*32],
                     [2, JOB[4]], [3, b"B"*16], [1, BOB]]:
            sync = [0, [8, 2, subj]]
            for i, j in ((0, 1), (1, 0)):
                pair = [[x, sync][k] for k in (i, j)]
                order = [[hint, None][k] for k in (i, j)]
                conflict = (subj in rights or subj == [0, SIGNER] or
                            tag == 10 and subj[0] == 0 or tag == 8 and subj[0] == 2)
                yield case(pair, order, no if conflict else ok)
                if tag in (8, 9):
                    machine = change(order, [i, 1], None)
                    yield case(pair, machine, no if conflict and subj not in rights else ok)
        if tag in (10, 12):
            yield case([x], [change(hint, [1, 1], BOB)], None)
            yield case([x], [hint], [True, False], [[3, ALICE, payload[-2]]])
            yield case([x], [hint], ok, [[3, BOB, payload[-2]]])
    yield case([[12, PUBLISH]], [hints[12]], [True, False], [[6, PUBLISH[0]]])
    for a, b in ((8, 9), (9, 8), (9, 10), (9, 12), (10, 12), (8, 10), (8, 12)):
        yield case([[a, entries[a]], [b, entries[b]]], [hints[a], hints[b]],
                   ok if a == 8 and b in (10, 12) else no)
    # Isolate the track selector from the Pack and reply selectors.
    other = change(PUBLISH, [0], "1"*26)
    other[10] = [change(DP, [0], pack_key("ds", 2, DATA_PACK, "2"*26))]
    other[-2] = "idem_rel2"
    for row, expected in ((other, no), (change(other, [1], "dev"), ok),
                          (change(other, [9], [CHECK]), ok)):
        yield case([[12, PUBLISH], [12, row]], [hints[12]]*2, expected)


def owner_votes():
    # Signature verification is the supplied primitive. All other
    # comparisons use actual envelope bytes at the chosen decision time.
    roots = [[ALICE, 0, True, [4], b"A"*32], [BOB, 1, True, [4], b"B"*32],
             ["spare", 0, True, [3], b"C"*32]]
    view = [roots, [4], 1, 1, 450, encode(WAIVER)]
    a = [1, 1, ALICE, "one", 400, 500, [20, WAIVER]]
    b = [1, 1, BOB, "two", 400, 600, [20, WAIVER]]
    c = [1, 1, "spare", "three", 410, 600, [20, WAIVER]]

    def check(cut, votes, want, invalid=-1):
        return 164, [encode(cut), [[envelope(v), i != invalid] for i, v in enumerate(votes)]], want

    for owners in ([4], [3], [3, 4], [1]):
        cut = change(view, [1], owners)
        for mask in range(8):
            voters = [r for i, r in enumerate((a, b, c)) if mask & (1 << i)]
            for q in (1, 2, 3):
                allowed = {r[0] for r in roots if set(owners).intersection(r[3])}
                names = {cmd[2] for cmd in voters}
                human = {ALICE, "spare"}.intersection(allowed)
                want = len(names) >= q and names <= allowed and bool(human.intersection(names))
                yield check(change(cut, [2], q), voters, want)
    yield check(change(view, [0, 0, 2], False), [b], True)
    yield check(change(view, [0, 0, 2], False), [a, b], False)
    yield check(change(view, [0, 1, 1], 0), [b], True)
    for when in (399, 400, 499, 500, 501):
        yield check(change(view, [4], when), [a, b], 400 <= when < 500)
    for i, wrong in enumerate(("other", "dev", TREE_A, TREE_B, TREE, TREE_A, [BUILD], "changed")):
        yield check(view, [a, change(b, [6, 1, i], wrong)], False)
    for i, wrong in ((1, 2), (2, "stale"), (3, ""), (4, 451), (5, 450), (6, [21, WAIVER])):
        yield check(view, [change(a, [i], wrong)], False)
    yield check(view, [a, a], False)
    yield check(view, [a, change(a, [3], "other")], False)
    yield check(view, [a, b], False, 1)
    for cut in (change(view, [0, 0, 1], 2), change(view, [0, 0, 4], b"B"*32),
                change(view, [1], [4, 4]), change(view, [1], [6]), change(view, [2], 0)):
        yield check(cut, [a], None)
    for peer in range(9):
        for amended in (False, True):
            yield 161, [peer, amended], [peer == 8 if amended else peer != 1, peer != 1, peer == 8]
    for together in (False, True):
        for reverse in (False, True):
            yield 162, [together, reverse], together and not reverse


def probe_path(tips, observed):
    def narrow(indices, lo, hi):
        seen = []
        while hi-lo > 1:
            mid = (lo+hi)//2
            i = indices[mid]
            seen.append(i)
            if observed[i] is None:
                break
            if observed[i]:
                lo = mid
            else:
                hi = mid
        return lo, hi, seen

    i, j, outer = narrow(tips, 0, len(tips)-1)
    lo, hi = tips[i], tips[j]
    inner = []
    if j == i+1:
        lo, hi, inner = narrow(range(len(observed)), lo, hi)
    return lo, hi, outer, inner


def bisect_cases():
    revs = [bytes([i])*32 for i in range(6)]
    for tips in ([0, 5], [0, 2, 5], list(range(6))):
        rows = [[[f"c{i}", rev, BOB, BOB, 9, rev, revs[i-1] if i else None, TREE, 10, i in tips],
                 encode(POLICY_CHECK)] for i, rev in enumerate(revs)]
        for middle in product((False, True, None), repeat=4):
            observed = [True, *middle, False]
            lo, hi, outer, inner = probe_path(tips, observed)
            doc = [1, ULID, "ds", "main", CHECK, revs[-1], False, revs, tips, observed,
                   2, lo, hi, len(outer)+len(inner)]
            event = ([0, [hi, revs[hi], f"c{hi}", True]] if hi == lo+1 else
                     [1, [lo+1, hi, revs[lo+1:hi+1]]])
            yield 165, [5, encode(doc), encode(rows), True], [outer, inner, False, encode(event)]
        # Final case here has an indeterminate batch midpoint.
        for idx, field in ((13, 0), (10, 0), (6, True)):
            yield 165, [5, encode(change(doc, [idx], field)), encode(rows), True], [outer, inner, False, None]
        for col, value in ((6, TREE), (9, 2 not in tips), (5, REV)):
            stale = change(rows, [2, 0, col], value)
            yield 165, [5, encode(doc), encode(stale), True], [outer, inner, False, None]
        # An intervening policy edit matters even when both endpoint policies agree.
        for p in (None, encode(change(POLICY_CHECK, [5], 5)), encode(change(POLICY_CHECK, [6], 7))):
            edited = change(rows, [2, 1], p)
            for marked in (True, False):
                yield 165, [5, encode(change(doc, [6], marked)), encode(edited), True], [
                    outer, inner, True, encode(event) if marked else None]
        doc[9] = [True]*5+[False]
        lo, hi, outer, inner = probe_path(tips, doc[9])
        doc[11:] = [lo, hi, len(outer)+len(inner)]
        doc[6] = True
        yield 165, [5, encode(doc), encode(edited), True], [
            outer, inner, True, encode([0, [hi, revs[hi], f"c{hi}", False]])]


def resample_cases():
    # The complete Window decision is supplied separately. An L2 retry
    # updates snapshots only after projecting the intervening winner.
    old = RESERVATION
    sample = [["lib", "dev", None, 4], ["lib", "main", TREE, 6]]
    next_ = [*old[:10], sample, 1400, 1600, 1, 3]
    worker = [False, True, 0, 1600]
    rows = [[[0]]]
    args = [encode(old), encode(next_), encode(sample), worker, rows, 3, 1400, 200,
            True, True, 0, True, True]
    yield 168, args, True
    for i, val in ((3, [True, False, 0, 1600]), (3, [False, False, 0, 1600]), (3, [False, True, 1, 1600]),
                   (3, [False, True, 0, 1399]), (4, []), (4, [[[1, 1]]]), (4, [[[2, 1]]]),
                   (4, [[[3]]]), (4, [[[4]]]), (4, [[[0]], [[0]]]), (5, 2), (6, 1401),
                   (7, 199), (8, False), (9, False), (10, 1), (10, 2), (11, False), (12, False)):
        yield 168, change(args, [i], val), False
    for col, value in ((1, 2), (3, "alt"), (4, encode(change(CLAIMS, [1], bytes([9])*16))),
                       (5, []), (10, old[10]), (10, []), (11, 1401), (12, 1601), (13, 0), (14, 4)):
        yield 168, change(args, [1], encode(change(next_, [col], value))), False
    for snapshots in ([], sample[:1], change(sample, [1, 0], "other"), change(sample, [1, 1], "prod")):
        yield 168, [args[0], encode(change(next_, [10], snapshots)), encode(snapshots), *args[3:]], False
    for snapshots in (sample*2, sample[::-1], change(sample, [1, 2], b"bad")):
        yield 168, change(args, [2], encode(snapshots)), None
    for view in (sample, old[10], change(sample, [0, 3], 0), change(sample, [0, 2], bytes(32))):
        for retry, now in product((0, 7), (1314, 1315, 1514, 1515)):
            before = change(old, [13], retry)
            saved = [*next_[:10], view, now, now+200, retry+1, 3]
            yield 168, [encode(before), encode(saved), encode(view),
                        change(worker, [2], retry), rows, 3, now, *args[7:]], 1315 <= now < 1515
    later = change(old, [12], 2100)
    candidate = [*next_[:11], 2000, 2200, 1, 3]
    yield 168, [encode(later), encode(candidate), args[2], change(worker, [3], 2100),
                rows, 3, 2000, *args[7:]], None


def cleanup_cases():
    # Projecting a terminal kind alone loses the signed cleanup bit.
    for clean in (False, True):
        for base in (NEG, FAIL):
            failure = change(base, [2, 1, 3], clean)
            for msg in (failure, [1, base[1], [2, [1, clean, "stopped"]]]):
                args = [envelope(msg), encode(base[1]), 2, 3, encode(None), True, True]
                yield 194, args, [True, clean]
                for i, bad in ((0, b"?"), (1, encode(JOB)), (1, b""), (4, b""), (5, False)):
                    yield 194, change(args, [i], bad), None
                for i, bad in ((2, 3), (3, 1), (4, encode([RECEIPT_ID, [], PINS]))):
                    yield 194, change(args, [i], bad), [False, False]
    for outer in (False, True):
        for inner in (False, True):
            yield 194, [envelope(PASS), encode(PASS[1]), 2, 3, encode(None), outer, inner], (
                [True, True] if outer and inner else None)


def cases():
    yield from cleanup_cases()
    yield from resample_cases()
    yield from bisect_cases()
    yield from owner_votes()
    yield from delivery_footprints()
    yield from records()
    yield from settlements()
    yield from root_commands()
    yield from sessions()
    yield from history()
    yield from projection()
    yield from retention()
    yield from decisions()
    yield from issued_pass()
    yield from qualifications()
    for state, transitions in enumerate(((1, 2, 0, 0), (1, 1, 3, 1), (2, 2, 2, 2), (3, 3, 3, 3))):
        for event, after in enumerate(transitions):
            yield 154, [state, event], after


if __name__ == "__main__":
    from blake3 import blake3

    answers = list(known_answers())
    for name, preimage, digest in [*answers, *extra_answers()]:
        require(blake3(preimage).digest() == digest, f"Digest mismatch for {name}")
    print(f"PASS {len(answers)} supplied Wave 3 preimages and {len(RECORDS)} records + 10 fixture preimages")
