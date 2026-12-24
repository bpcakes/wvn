"""Cross the 256 KiB boundary using the literal raw format.

One file has a 32-byte final chunk. A whole-file copy of just those
same 32 bytes also exists, with a different required member kind.
"""
from . import pack_vectors as packs
from .fastcdc_vectors import GEAR, scan
from .protocol_vectors import change, pack_key, prefix, ULID
from .wire import encode, require


ANSWERS = (
    "a546d1aa2b6082d32c451b48b4f358ae5518e6b48ac3b6aa357b4b9b45ec8530",
    "dce119d746ec1cc19e592806fe6ebe11fa3803fd7464502121798418cde7ebe3",
    "e3eb8cd17bace2c6177293c86985eff5bef88a6200a60b74bd61d7d61b2ff086",
    "5b8b1d12b1e0835472eb73dd7fd96131f59bd7c61d2d226d71493815e938dddf",
    "2fa1a51b860de77f1e7663e905c095fc7422bb83470fff2739a8d54d58c56cc8",
    "b380b6d2c4eb414a625ec75d91223d87d806831b472a8145c8740b6c9769d7ae",
    "11d2f0015d6d3f24233168ad74257d6561bc65a57a41403f0ff32b58938f9f05",
    "9a74873a75b10d8d8f292ba99d50fa5e6a4b02627f487361f906e305eb98a450",
)

FIRST = (bytes(range(256))*1024 + b"mponent line\n103107 example component line\n"
         b"103108 example component line\n103109 example compone")
LAST = b"nt line\n103110 example component"


def fixture(digest):
    raw = FIRST+LAST
    lengths = [len(FIRST), len(LAST)]
    require(scan(0, 0, raw)[3] == lengths, "FastCDC cut mismatch")
    whole, big, small = map(digest, (raw, FIRST, LAST))
    manifest = encode([1, whole, len(raw), [[big, lengths[0]], [small, lengths[1]]]])
    mid = digest(prefix("chunk-manifest")+manifest)
    pins, store = [], []
    for i, (lane, key, tag, body) in enumerate(((1, mid, 2, manifest), (2, big, 4, FIRST),
                                                 (2, small, 4, LAST), (2, small, 3, LAST))):
        template = packs.single(lane, bytes(32), key, tag, body)
        commit = digest(template[:-64])
        image = template[:-32]+commit
        path = pack_key("ds", lane, commit, ULID[:-1]+str(i))
        pins.append([path, "ds", commit, lane, len(image), 1, len(body)+3, 1073])
        store.append([path.encode(), image, commit])
    return pins, store, [0, whole, mid, True, len(raw)]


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
    (pins, store, query), table = known_answers()

    def parts(raw):
        if raw == FIRST + LAST:
            return [[1, 3, len(FIRST)], [2, 3, len(LAST)]]
        if raw == FIRST:
            return [[1, 3, len(FIRST)]]
        if raw == store[1][1][:-64]:
            return [[1, 0, len(raw)]]
        return [raw]
    mapped = [[parts(raw), d] for raw, d in table]
    return [b"ds", encode(pins), store, mapped, GEAR, [query]], pins


def cases():
    args, pins = inputs()
    q = args[5][0]
    yield 198, args, [[q[-1], q[1]]]
    for i in range(3):
        partial = pins[:i]+pins[i+1:]
        yield 198, change(args, [1], encode(partial)), [None]
    yield 198, change(args, [3, 0, 0], args[3][0][0][::-1]), [None]
    yield 198, change(args, [3, 0, 0, 1, 1], 2**64-1), None
    yield 198, change(args, [3, 0, 0, 0, 2], 2**64-1), None


if __name__ == "__main__":
    from blake3 import blake3
    args, _ = inputs()
    for sections, expected in args[3]:
        data = b""
        for piece in sections:
            if isinstance(piece, bytes):
                data += piece
            else:
                i, offset, n = piece
                data += args[2][i][1][offset:offset+n]
        require(blake3(data).digest() == expected, "Pack range mismatch")
    print(f"PASS {len(args[3])} exact preimages, ordered FastCDC pieces {len(FIRST)} and {len(LAST)}")
