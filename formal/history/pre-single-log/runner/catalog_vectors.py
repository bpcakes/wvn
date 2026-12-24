"""Cross-Pack identities and materialization with direct codec answers.

Use literal=True for the published Content_Size_Flag restriction and
False for the proposed presence-of-size interpretation. Both require
the parsed size to match the row and consume exactly one frame.
"""
from . import pack_vectors as packs, wave3_vectors as w
from .fastcdc_vectors import GEAR, scan
from .protocol_vectors import change, pack_key, prefix, ULID
from .wire import encode, require

ANSWERS = (
    "baf3e8beb0a0941eeeb7b67161d80301eaa2c3f127bf4d4dfb22b169d9c6e4f5",
    "47c04e03adda47061ffd2af2067421a60899b516fc171feeed6ef1204fa70053",
    "2b168d5262477723ab774bbe063269a2a67286274da0e9e2397806848c183ed1",
    "3f0809c25dba833b98eae7f45100a360577c3333d190407701371de46374edf2",
    "d14bf7f749ffa5eee569c3649e5c6645ceb9f0f00bd469996cb25a9b00a4746d",
    "b4c56f9b5e4681ae42c717cf4506e36ff0ca164a25b8c739fa8d6a755806a496",
    "eabefd7622130ff897ccbee323e66447d2cc06391506d290f901a5dec814e0a9",
    "90a64d4eed516cbbbc669fc84588bc3c7ebcd43e719829e7744014c304ce8227",
    "46dc7c293aafd0b8943bc90c25fe34a181d475251190a3a4499c17575c819ec7",
    "fce7c66dab8bc1ee0761f2f8051a711d7f85767b8e4ffb79d9da95c9afa22374",
    "69750e3a9e5a6d8c4fa97bf741c429123b6a3fce04bca1663003025504d68cb1",
    "ff0bc08192e0224c5fe097838f67fc78a2ee81f3c47683e8fef2cf6ef1e4966e",
)

DICTIONARY = b"wvn structured record with recurring dictionary fields.\n"*13
WHOLE = DICTIONARY * 2 + b"literal"
BIG = (DICTIONARY*512)[:262145]
Z_NO_DICT = bytes.fromhex(
    "28b52ffd64b704350200b40377766e2073747275637475726564207265636f72642077697468"
    "757272696e672064696374696f6e617279206669656c64732e0a6c69746572616c0200d6b5d5"
    "0fcf163c01605314")
Z_WHOLE = bytes.fromhex(
    "28b52ffd64b7047d0000386c69746572616c0100aded5f010101605314")
Z_BIG = bytes.fromhex(
    "28b52ffda401000400440000000100fdff3b57404c000008720100fcff39100209000063d650"
    "1967")


def fixture(digest):
    dictionary = digest(DICTIONARY)
    whole = digest(WHOLE)
    blob = digest(BIG)
    require(scan(0, 0, BIG)[3] == [len(BIG)], "Expected a single final chunk")
    manifest = encode([1, blob, len(BIG), [[blob, len(BIG)]]])
    mid = digest(prefix("chunk-manifest")+manifest)
    small = [0, [whole, whole, False, False, len(WHOLE)]]
    large = [0, [blob, mid, True, False, len(BIG)]]
    tree = encode([1, False, False, [["large", large], ["small", small]]])
    root = digest(prefix("tree")+tree)
    edits = {"large": [0, [*large[1], None, None]], "small": [0, [*small[1], None, None]]}
    header = encode(change(change(w.HEADER, [5], edits), [6], root))
    rev = digest(prefix("rev")+header)
    pins, store = [], []

    def archive(lane, suffix, entries):
        raw = packs.archive(lane, bytes(32), entries)
        key = digest(raw[:-64])
        image = raw[:-32]+key
        width = 1024 + 49*len(entries)
        name = pack_key("ds", lane, key, ULID[:-1]+suffix)
        pins.append([name, "ds", key, lane, len(image), len(entries), len(image)-64-width, width])
        store.append([name.encode(), image, key])

    archive(1, "A", [(key, len(x), tag, bytes([1, 0, tag])+x) for key, tag, x in
                     ((mid, 2, manifest), (root, 1, tree), (rev, 6, header))])
    archive(2, "B", [(blob, len(BIG), 4, b"\1\3\4"+dictionary+Z_BIG)])
    archive(2, "C", [(dictionary, len(DICTIONARY), 5, b"\1\0\5"+DICTIONARY)])
    archive(2, "D", [(whole, len(WHOLE), 3, b"\1\3\3"+dictionary+Z_WHOLE)])
    archive(2, "E", [(dictionary, len(DICTIONARY), 3, b"\1\0\3"+DICTIONARY)])
    archive(2, "F", [(whole, len(WHOLE), 3, b"\1\1\3"+Z_NO_DICT)])
    return pins, store, (dictionary, whole, blob, mid, root, rev)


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


def decoded():
    return [[d, z, plain, len(plain), len(plain), len(z), 1] for d, z, plain in (
        (None, Z_NO_DICT, WHOLE), (DICTIONARY, Z_WHOLE, WHOLE), (DICTIONARY, Z_BIG, BIG))]


def cases():
    (pins, store, ids), lookup = known_answers()
    dictionary, whole, blob, mid, root, rev = ids
    z = decoded()
    dict_member = [1, 5, dictionary]
    same_bytes = [1, 3, dictionary]
    small = [0, whole, whole, False, len(WHOLE)]
    large = [0, blob, mid, True, len(BIG)]
    ds, ws, bs = [len(DICTIONARY), dictionary], [len(WHOLE), whole], [len(BIG), blob]
    tests = [dict_member, same_bytes, small, [1, 3, blob], [1, 4, whole], [1, 5, whole]]
    compact = [kv for kv in lookup if len(kv[0]) < len(BIG)]
    args = [b"ds", encode([pins[i] for i in [2, 3, 4]]), store, compact, z[:2], True, GEAR, tests]
    yield 197, args, [ds, ds, ws, None, None, None]
    for selection, expected in (([], [None]*3), ([2, 4], [ds, ds, None]),
                                ([3, 4], [None, ds, None]), ([5], [None, None, ws]),
                                ([3, 2], [ds, None, ws]), ([5, 3, 4], [None, ds, ws])):
        yield 197, change(args, [1], encode([pins[i] for i in selection])), [*expected, None, None, None]
    for i, bad in ((0, b"other"), (1, b""), (2, store[:3]), (2, store*2), (3, []),
                   (4, z[:2]*2), (6, GEAR[1:]), (7, tests*11)):
        yield 197, change(args, [i], bad), None
    for i, bad in enumerate((None, b"", WHOLE[::-1], 0, 1, len(Z_WHOLE)-1, 2)):
        yield 197, change(args, [4, 1, i], bad), [ds, ds, None, None, None, None]
    yield 197, change(args, [4], []), [ds, ds, None, None, None, None]
    grouped = [b"ds", encode(pins[:4]), store, lookup, z, False, GEAR,
               [large, [0, blob, blob, True, len(BIG)], [1, 4, blob], [2, root], [3, rev, root]]]
    yield 197, grouped, [bs, None, bs, [2, root], [2, root]]
    yield 197, change(grouped, [5], True), [None]*5
    for i in range(4):
        subset = [p for j, p in enumerate(pins[:4]) if j != i]
        yield 197, change(change(grouped, [1], encode(subset)), [7], [[3, rev, root]]), [None]
    yield 197, change(change(grouped, [4], z[:2]), [7], [large]), [None]
    yield 197, change(change(grouped, [4, 2, 6], 2), [7], [large]), [None]


if __name__ == "__main__":
    from blake3 import blake3
    import zstandard as zstd

    (pins, store, _), records = known_answers()
    for raw, expected in records:
        require(blake3(raw).digest() == expected, "Pack commitment mismatch")
    for d, z, plain, window, count, consumed, frames in decoded():
        opts = {} if d is None else {
            "dict_data": zstd.ZstdCompressionDict(d, dict_type=zstd.DICT_TYPE_RAWCONTENT)}
        header = zstd.get_frame_parameters(z)
        require(window == header.window_size and count == header.content_size, "Frame header mismatch")
        value = zstd.ZstdDecompressor(**opts).decompress(z, allow_extra_data=False)
        require(value == plain and consumed == len(z) and frames == 1, "Frame mismatch")
    print(f"PASS {len(records)} commitments, {len(store)} Packs and 3 decoded zstd frames")
