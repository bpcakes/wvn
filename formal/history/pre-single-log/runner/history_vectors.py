"""Cross-record custody and ordering fixtures for the sharded log.

The supplemental chain is an independent consistency test with its own
identifiers. It uses opaque signatures, a supplied negative job context,
a supplied expansion and example command bodies for principal and role.
It is not a claim that the RFC bytes pass or that all authorization,
backup, policy, environment or runner premises are derivable.
"""
from . import pack_vectors as packs, wave3_vectors as w
from .protocol_vectors import CTL, DS, ULID, VECTORS, change, pack_key, prefix
from .wire import encode, require

ANSWERS = (
    "56e6b1ade092028f83cc59bc218d67ad45439ab231bdbb01be8c9d230e7d314a",
    "09e82dedd1b24a0eb6fc35a3f0c83dd5753f37bb8d32dc90a64d4ab03a0903c1",
    "d6caec3dff03ebbcfb6428c62ed44221e2586177a74f5e0bef7b2845100793a7",
    "cd84097477247bdbea9abcf2a098ea56edde8d189cb9acf0b3c943ad5f8adedd",
    "0241a568a1082a51caa244100a8b0eb3569b8a1aab2579458444e67cfa7d9718",
    "4b22b6a061b1f2215160b6d51ce3c739692e614b7b62cdc97134d5951ed97c47",
    "b8f7ae6223fdcfcaf84d4ea4396048552da8f5d9b679e6abd900b08e9c325a1b",
    "193e9b630ca1fb6ebf5f9b8281cc1a2589005ac15dfb48c447df313c1000c042",
    "4114037b53b0a2deac64714bfb94f270866593f109ab31e52f29b48b0d19a3f5",
    "198997e99305042af36984150ce0871d60106275aebc6e98f316b6b822b13c93",
    "897d5e6819ecfdf23c007275b9c3eeed2cebb77991427e9e86d8ed594cd75354",
    "3681f757b34d84f81cca3e284d033f98ef51d5dae7526a36bc5615a4cbd61455",
    "ded306ce7fae3e2b55e8cbd10f83178f97d3199825aa7d7989d71e9aa04b6ddc",
    "6ae5be19f0285dbfe932583cb8ca81f115f2ea0e8d40757f3c4aef0307d8db04",
    "75b89807818cb8f67cf288dce068b927439ee25c46cd7d1aa55cad997db90e26",
    "ca2e917164e01f75f68859c56e44455b811ab0430bdf94f0a1ed95317f78f0a0",
    "6f1b2d71975feef8de7416d4d2a09bfbf4c510cf274d5e97004a846aaf2d2a11",
    "a28a1a98ebced3b468969a9e7432c18a315d0e0e0f8190662dc035db1fcb3e1a",
    "21324f4f463fafe8b12cf12c210e0a79c031168745228989a467d629e43b32d2",
    "9cf7718a1726a2227669a05c0b7794ade76ec7efc5a9c8494387a206e867a881",
    "82e9b3da6bc9322f9e93e211de00e9d23afab9bb333b99cbbcfa0e67db724068",
    "3c2220c94d93731825718e81bcc4870341e5485c094964b0bfbee02da203211a",
    "41a83e2252c5c3f2fec1b5e21eb118c8d65594b0030461674a202830e5b1142e",
    "2a7c5b4adfb40f0913c522ff97bd41f63b0976d9e9ee07115b91f3f5760571da",
    "fdc159546ffd6407364142176248e0857ad1f6d911df670f9aca63312259340f",
)


NEXT = [1, "ds", "chg_2", w.REV, [], {"main.rs": [4, []]}, w.EMPTY, True, 1, "remove main.rs",
        w.PROV, 1418]


def fixture(digest):
    controls = list(VECTORS[:3])

    def append(chain, shard, at, tag, body):
        prev = digest(prefix("jframe")+encode(chain[-1])) if chain else None
        chain.append([1, shard, len(chain), prev, 1, at, [[tag, body]]])

    commands = []
    for tag, at, args in ((4, 1250, w.ENROLL), (2, 1252, [w.BOB, 0, w.BOB, b"\x81"*32]),
                          (5, 1254, ["ds", w.BOB, 3])):
        idem = f"idem_ctl{len(controls)}"
        command = [1, 1, w.ALICE, idem, 1240, 1840, [tag, args]]
        commands.append(command)
        req = digest(prefix("op-sign")+encode(command))
        append(controls, CTL, at, tag, [*args, w.ALICE, idem, req])
    require(commands[0] == w.COMMAND, "First command should match publication")
    require(controls[3] == change(w.CONTROL, [6, 0, 1, -1], w.COMMAND_ID), "Mismatched command")
    digest(prefix("jframe")+encode(controls[-1]))

    def extra(tag, lane, suffix, records):
        entries = [(digest(raw), len(raw), tag, bytes([1, 0, tag])+raw) for raw in records]
        template = packs.archive(lane, bytes(32), entries)
        key = digest(template[:-64])
        archive = template[:-32]+key
        width = 1024+49*len(entries)
        name = pack_key("ds", lane, key, ULID[:-1]+suffix)
        return [name, "ds", key, lane, len(archive), len(entries), len(archive)-64-width, width], archive

    # Directly address the parity body. It has a different identity from
    # the unsupplied parity example. Keep the negative settlement intact.
    qualification, qpack = extra(3, 2, "S", w.SIGNED[:3])
    neg = [pack_key("ds", 1, w.EX_EMPTY, ULID[:-1]+"T"), "ds", w.EX_EMPTY,
           1, len(w.NEG_TREE), 1, 8, 1073]
    build_spec = change(w.SPEC, [1], w.BUILD)
    build = [*w.BUILD_RECEIPT[:4], digest(prefix("check-spec")+encode(build_spec)),
             *w.BUILD_RECEIPT[5:20], 1340, 1380]
    build_id = digest(prefix("receipt")+encode(build))
    evidence, bpack = extra(3, 2, "R", [w.envelope(build)])
    bases = [(w.DP, packs.packs()[0]), (w.TP, w.TREEPACK)]
    archive = [[meta[0].encode(), body, meta[2]] for meta, body in
               [*bases, (qualification, qpack), (neg, w.NEG_TREE), (evidence, bpack)]]
    require(len({k.rsplit(b'-', 1)[-1].split(b'.')[0] for k, _, _ in archive}) == len(archive), "Repeated incarnation")
    qpins = sorted([*w.PINS, qualification, neg], key=lambda x: x[0])
    sp = sorted([w.DP, evidence], key=lambda x: x[0])
    pp = sorted([*w.PINS, evidence], key=lambda x: x[0])
    qual = change(change(w.QUAL, [7], w.EX_PARITY), [11], qpins)
    settle = [w.JOB, 0, [build_id, [w.BLOB], sp]]
    publish = change(change(w.PUBLISH, [4], build_id), [10], pp)

    # Admission 1 is after the first Approval. Use a separate counter
    # value for the later queued Change and a distinct NeverStarted attempt.
    repos = []
    append(repos, DS, 1300, 10, qual)
    append(repos, DS, 1312, 4, VECTORS[3][6][0][1])
    append(repos, DS, 1320, 2, w.LAND)
    append(repos, DS, 1335, 8, w.DISPATCH)
    append(repos, DS, 1390, 9, settle)
    append(repos, DS, 1420, 12, publish)
    append(repos, DS, 1425, 4, ["sys.queue_admissions", w.ALICE, "idem_2", b"\x74"*32, 2])
    digest(prefix("jframe")+encode(repos[-1]))
    failure = change(w.FAIL, [2, 1, 1, 3], 2)
    failure = change(failure, [2, 1, 1, 4], digest(prefix("rev")+encode(NEXT)))
    report = change(w.RECOVER, [1], w.origin(5, 0x48))
    digest(prefix("settlement")+encode(failure))
    digest(prefix("recover-job")+encode(report))
    return commands, controls, repos, failure, report, archive, build_id


def known_answers():
    # Keep one answer per distinct preimage. The native oracle accepts
    # only a partial function, so repeated keys cannot grant extra facts.
    expected = iter(ANSWERS)
    by_input = {}

    def digest(raw):
        if raw not in by_input:
            by_input[raw] = bytes.fromhex(next(expected))
        return by_input[raw]

    image = fixture(digest)
    require(next(expected, None) is None, "Unused reference value")
    return image, [[k, v] for k, v in by_input.items()]


def inputs():
    image, answers = known_answers()
    table = {k: v for k, v in answers}
    for _, key, value in (*packs.known_answers(), *w.known_answers(), *w.extra_answers()):
        require(table.setdefault(key, value) == value, "Inconsistent example commitment")
    return image, [[k, v] for k, v in table.items()]


def cases():
    (commands, controls, repos, failure, report, store, build_id), table = inputs()
    cs = list(map(encode, controls))
    rs = list(map(encode, repos))
    yield 145, [b"ds", cs, rs, table], [True]*3
    for i in range(len(controls)-1):
        gap = [row for row in table if row[0] != prefix("jframe")+cs[i]]
        yield 145, [b"ds", cs, rs, gap], [False, True, True]
    for i in range(len(repos)-1):
        gap = [row for row in table if row[0] != prefix("jframe")+rs[i]]
        yield 145, [b"ds", cs, rs, gap], [True, False, True]
    yield 147, [encode(failure), encode(report)], False

    # Reuse the same prefixes, policy Check, signer, evidence store and
    # credentials throughout the connected test. No transient row supplies
    # a missing retained object.
    review = [1, b"\x01"*16, w.CLAIMS[2], w.BOB, 0, w.BOB, None, "thr_2", "ds", 9, *w.CLAIMS[10:]]
    lander = change(w.CLAIMS, [9], 1+16+32+512+1024)
    head = failure[2][1][1][4]
    approval = [1, "ds", "chg_2", head, w.EMPTY, w.TREE, w.BOB, w.BOB, 0, "thr_2", 1422]
    targets = [encode(NEXT), encode(packs.EMPTY_TREE), encode(approval), w.envelope(failure),
               w.envelope(report), encode(report[1])]
    proof = [encode(w.NEG[1]), encode(w.SPEC), w.EMPTY, w.SPEC_ID, encode(w.SCOPE),
             encode(w.WHOLE), [False, [b"main.rs"], [None]], True]
    replay = [cs, list(map(w.envelope, commands)), rs, store, encode(w.POLICY_CHECK), encode(w.APPROVAL),
              w.envelope(review), w.envelope(lander), True, proof, targets, table, True]
    yield 190, replay, [w.REV, build_id, 2, 4]
    for path, bad in (
            ([0, 3], encode(w.CONTROL)), ([0], cs[:4]), ([1], replay[1][:2]),
            ([2], list(map(encode, [VECTORS[3], *w.REPO]))), ([3], store[:2]),
            ([4], encode(change(w.POLICY_CHECK, [5], 34))), ([5], encode(change(w.APPROVAL, [10], 1289))),
            ([6], w.envelope(change(review, [9], 1))), ([7], w.envelope(w.CLAIMS)), ([8], False),
            ([9, 0], encode(w.PASS[1])), ([9, 4], encode(w.WHOLE)), ([10, 0], encode(w.HEADER)),
            ([10, 1], encode(packs.DIRECTORY)), ([10, 2], encode(change(approval, [5], w.EMPTY))),
            ([10, 3], w.envelope(w.FAIL)), ([10, 4], w.envelope(w.RECOVER)),
            ([10, 5], encode(w.FAIL[1])), ([12], False)):
        yield 190, change(replay, path, bad), None
    joint = change(replay, [10, 4], w.envelope(w.RECOVER))
    yield 190, change(joint, [10, 5], encode(w.FAIL[1])), None
    for index in range(len(store)):
        yield 190, change(replay, [3], store[:index]+store[index+1:]), None

    original = list(map(encode, w.REPO))
    build = [b"ds", w.REV, w.TREE, *rs[3:6], store, table, True]
    yield 188, build, [build_id, 1340, 1380, 1]
    yield 188, [*build[:3], *original[2:5], store, table, True], None
    for i, bad in ((0, b"other"), (1, w.TREE), (2, w.EMPTY), (4, original[3]), (5, original[4]),
                   (8, False)):
        yield 188, change(build, [i], bad), None
    for i, conflict in ((3, [0, 2]), (3, [0, 3]), (3, [0, 4]), (3, [0, 5]), (3, [0, 6]),
                        (3, [0, 7]), (4, [2, 1]), (4, [2, 2]), (5, [5]), (5, [8]), (5, [10])):
        bad = {(3, 2): "other", (3, 3): 5, (3, 4): "different", (3, 5): w.ENV_ID,
               (3, 6): w.PARITY_ID, (3, 7): 2, (4, 1): [], (4, 2): [w.DP],
               (5, 5): w.BLOB, (5, 8): {}, (5, 10): w.PINS}[i, conflict[-1]]
        altered = change(repos[i], [6, 0, 1, *conflict], bad)
        yield 188, change(build, [i], encode(altered)), None
    for i, field, bad in ((3, 2, 4), (3, 5, 1341), (4, 5, 1379), (5, 2, 4), (5, 5, 1389)):
        yield 188, change(build, [i], encode(change(repos[i], [field], bad))), None

    qual = [b"ds", rs[0], encode(w.NEG[1]), encode(w.SPEC), w.EMPTY, w.SPEC_ID, encode(w.SCOPE),
            encode(w.WHOLE), [False, [b"main.rs"], [None]], True, [w.SIGNER], [], 0, 0, 0,
            store, table, True]
    yield 189, qual, [w.TREE, w.RECEIPT_ID, w.EX_PARITY, w.NEG_ID]
    for i, bad in ((0, b"other"), (1, original[0]), (1, encode(change(repos[0], [5], 1279))),
                   (2, encode(w.PASS[1])), (3, encode(change(w.SPEC, [9], 7))), (4, w.TREE),
                   (5, w.BLOB), (6, encode(w.WHOLE)), (7, encode(w.SCOPE)),
                   (8, [False, [], [None]]), (8, [False, [b"main.rs"], []]), (8, [True, [], []]),
                   (10, []), (11, [w.SIGNER]), (12, 1), (13, 1), (14, 1), (17, False)):
        yield 189, change(qual, [i], bad), None
    for op, args, index, relevant in ((188, build, 6, [0, 1, 4]), (189, qual, 15, [0, 1, 2, 3])):
        for j in relevant:
            yield op, change(args, [index], store[:j]+store[j+1:]), None
            yield op, change(args, [index, j, 1], store[j][1][:-1]), None
            reduced = [kv for kv in table if kv[1] != store[j][2]]
            yield op, change(args, [index+1], reduced), None


if __name__ == "__main__":
    from blake3 import blake3

    _, answers = inputs()
    for raw, expected in answers:
        require(blake3(raw).digest() == expected, "History input mismatch")
    print(f"PASS {len(answers)} original and supplemental commitments")
