"""sharded MUT-REL-01. A stateful pair settles after a PendingChecks cut.

The publication is the supplied starting point for the suffix. The
signature answers, scope compilation and unchanged authority cut are
inputs. Recheck all physical records used by the suffix itself.
"""
from . import pack_vectors as packs, wave3_vectors as w
from .protocol_vectors import DS, ULID, change, pack_key, prefix
from .wire import encode, require

ANSWERS = (
    "7f4e06eebbb97ef7468acf2075acc42794f2befb9eea1264e344702cb0811252",
    "e51b092bdbe8ee5c85adfde27611ef0526fea2bcf11f267e207d108112379d0d",
    "897ab14ca311d30073c70685d6796b62edb347912ecc8e198a108bbcb33e1465",
    "98cc507408cc9b2b5153f649a5bc59c5a6a1dc12d55c7c1b207b6d72d863cd8d",
    "b6af9a86a0f0b3e135c4848105301715ce3a7ed562158f34437ca2cfbe7ef17b",
    "29ea0a95620125453cc96edc59f70964a80e54dd6565366bc17e734bc3b1b04f",
    "e61d41b1e358304a79b38ce287e1dd0af7ad02aab5c0bef753a762591a1461f1",
    "693dd7ead9b79ee39f60c5d9d3349c7ed78d354ce2e3e0948a1d42b645f774f3",
    "81605b4bad7512e1a1133b06a49e1a6522013d8ff76ecd8c2903e610a24768cb",
    "0ca22774fe82fb39e9663682114fd41593e15a7e04e07d2d924bfc7fe76395bb",
    "64d0d0c5cce912c4d4d131d1e7a93a68b74de3c6cbb1dc16b6228bc7e0926330",
    "4d440361c1fe7f139f1b70b4c54816255cd27fa48fcbeec5c48225b4732a6ee6",
)


def fixture(digest):
    names = ["ios:device", "ios:reports"]
    publication = encode(change(w.REPO[4], [6, 0, 1, 9], names))
    prev = publication
    rows, probes, store = [], [], []
    for i, key in enumerate(names):
        job = w.origin(10+i, 0x64+i, 0, key)
        spec = change(change(w.SPEC, [1], key), [6], False)
        spec_id = digest(prefix("check-spec")+encode(spec))
        policy = change(w.POLICY_CHECK, [0], spec_id)
        started = 1440 + 40*i
        r = [*w.RECEIPT[:3], key, spec_id, *w.RECEIPT[5:20], started, started+10]
        ident = digest(prefix("receipt")+encode(r))
        body = w.envelope(r)
        raw = packs.archive(2, bytes(32), [(digest(body), len(body), 3, b"\1\0\3"+body)])
        pack_id = digest(raw[:-64])
        image = raw[:-32] + pack_id
        path = pack_key("ds", 2, pack_id, ULID[:-1]+str(i))
        pin = [path, "ds", pack_id, 2, len(image), 1, len(body)+3, 1073]
        store.append([path.encode(), image, pack_id])
        sent = encode([1, DS, 6+2*i, digest(prefix("jframe")+prev), 1, started-5, [[8, [job, None]]]])
        prev = encode([1, DS, 7+2*i, digest(prefix("jframe")+sent), 1, started+20,
                       [[9, [job, 0, [ident, [], [pin]]]]]])
        rows.append([sent, prev, True])
        cut = [1500, 2000, 0, 0, w.TREE, w.EMPTY, w.SCOPE_ID, bytes(32), [w.SIGNER], [], True]
        probes.append([key.encode(), encode(spec), encode(policy), True, cut])
    return [b"ds", w.TREE, [x.encode() for x in names], probes, rows, 1501, 6, publication, store]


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


def cases():
    args, lookup = known_answers()
    full = [*args, lookup]
    # The first Receipt settles at 1450, the second frame wins at 1500.
    # A WAL sampled one tick later cannot stand in for the winning cut.
    yield 196, full, [True, False]
    for ms in (1500, 1501, 1510, 1540, 1541, 2000, 2001):
        yield 196, change(full, [5], ms), [True, ms == 1500]
    for i in (0, 1):
        for j, bad in ((0, b"other"), (1, encode(w.SPEC)), (2, encode(w.POLICY_CHECK))):
            yield 196, change(full, [3, i, j], bad), [False, False]
        for j, bad in ((1, 1499), (2, 1), (3, 1), (4, w.EMPTY), (6, w.EMPTY),
                       (8, []), (9, [w.SIGNER])):
            yield 196, change(full, [3, i, 4, j], bad), [False, False]
        yield 196, change(full, [4, i, 2], False), [False, False]
        yield 196, change(full, [8], [full[8][i]]), [False, False]
        yield 196, change(full, [3], [full[3][i]]), [False, False]
        yield 196, change(full, [2], [full[2][i]]), [True, i == 1]
    for idx, bad in ((2, full[2]*2), (3, full[3]*2), (4, full[4][::-1]), (5, 1499), (6, 2),
                     (7, b""), (9, [])):
        yield 196, change(full, [idx], bad), None
    yield 196, change(full, [4], full[4][:1]), [False, False]
    yield 196, change(full, [4], []), [False, False]
    yield 196, change(full, [2], []), [True, True]


if __name__ == "__main__":
    from blake3 import blake3

    _, answers = known_answers()
    for raw, expected in answers:
        require(blake3(raw).digest() == expected, "Async Release input mismatch")
    print(f"PASS {len(answers)} supplemental promotion commitments")
