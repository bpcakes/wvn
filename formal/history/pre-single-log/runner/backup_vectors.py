"""sharded WIRE-CTL-09. A concrete backup with two independent zstd pages.

JSON here is a candidate encoding for the named fields. The Lean input
is a normalized view. Run this module with blake3 and zstandard to
verify the complete stored objects and reopen the embedded SQLite image.
"""
from contextlib import closing
import json
import sqlite3

from .protocol_vectors import change, pack_key
from .wire import Map, decode, encode, require

ROSTER = [["control", 1, 0], ["ds", 2, 5], ["later", 4, 0]]
CUT = Map((([0, []], 4), ([1, "ds"], 5), ([1, "control"], 0)))
KEYS = sorted(pack_key(repo, kind, bytes([i])*32, f"{i:026d}")
              for i, (repo, kind) in enumerate((("ds", 1), ("ds", 2), ("control", 1)), 1))
PAGES = [KEYS[:1], KEYS[1:]]
TIPS = [["control", "dev", None], ["ds", "main", bytes([8])*32]]


def json_bytes(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def manifest_doc(packed, plain):
    # Candidate only. Arrays of pairs preserve the tagged ShardId,
    # including the difference between control and a Repository named control.
    return dict(backup_id="bk", db_blake3=packed[0].hex(), uncompressed_db_blake3=plain[0].hex(),
                cut_journal_ordinals=list(CUT.items), cut_packs_pages=[d.hex() for d in packed[1:]],
                uncompressed_page_blake3s=[d.hex() for d in plain[1:]], cut_packs_total=len(KEYS),
                cut_branch_tips=[[r, b, d.hex() if d else None] for r, b, d in TIPS],
                created_at_ms=101, retain_until_ms=200)


OBJECTS = [
    bytes.fromhex(
        "28b52ffd600017b518006662794420ab361d09890875290043405c018c1614020202b234926106fa7babdd64c63b74cb"
        "7613d21e9adfd74e2b3540250f18b55f14abdfd020fe7f118df31834fbff7fef2d53680066006500a2106b2315601f26"
        "1426422f6cae19530c920b8492a03a424c2808141bb930bab2285957350eaf4e400b7a9d3c3a307a611d17ea43e2ecd9"
        "9489c5198a5641db95d47c206c91c8e2449cf54c7b66baff6bfaf37f3fe2943278f7e33768aea9fb4da03673a7082201"
        "73f63bb3351abcf58467464ef7ddec7d5a27e49912e2a565fa43ffa5e57f09b9f92f422f3cdb659be53a10ac14e303ed"
        "a518a8abc1853930d1cde3502c22be1fbe2a2ddb6e3dc15957bdabfa288084cdc16171ba40d82965d9975535b399eb52"
        "7005bb79dc3b085c5aa6efd2f1f3dfb30a270bc4ff54385511fffb0ba7ca6c90fc3ca52ff486e6d04fe9cfc6c62a9cfd"
        "705bc9d0d0208d6aae5b2a9c91c5aa7059ab7925a3442225289146d8da9b47781b61d0174e6961b397cbf66e16ab3c55"
        "0824a780fb0cefc6d0bf0f32da5cedd5383840d89665713423156d6a0dfd8a4d4c7be8c774f484647fa28c1b98eed087"
        "e9e8f1e0e441412e5b68b03dd1bc7a4b3c615350589c29a153caf007da6b2db0369b0bd14547dd40b7dca4df72f9ac25"
        "54ecf601a1d9003a1d8fab29bc9d084ccc186da8b1253186d4948c242549737082111a19227a12c0c218086324424011"
        "21111081218408a0a010212186088a4c0553e1010291e75c5f2b6209687a6a9165af689d02b6dbedfda6f36e59daaa57"
        "9c1896c83118d5241b0bf4ae50aa01df7b00e7cbbd3e888af72f3385ded800635a82dd83bed434bc3de09a013a20f0a2"
        "4d5a6c5eac03a89201cff947b8e4fdf03838ff9cf85655d280f83966b618123d67c2c572da9fc6de0e0adb211505f71b"
        "441ece69c27c030f7e879f0633d40e380060222c0a524dcd1bac4f37f5197201d96a6a1777c2eebbd0082c1d0187496f"
        "03007480fa25c4154402e007b67b9d872beaf004f89f2135606e6b09010e6bd2a2074dca17a6d89091998517cd9e8713"
        "24533b8841830a1af355ddbeca8d68381ae745a5a561af56e1de8d3b3616f803"
    ),
    bytes.fromhex(
        "28b52ffd207975010044028178767061636b732f636f6e74726f6c2f74726565732f30332d3030332e77747061636b02"
        "00a01e2dc98d01"
    ),
    bytes.fromhex(
        "28b52ffd20e6050200c4028278707061636b732f64732f646174612f30322d3030322e7764787174726565732f303131"
        "2e77747061636b060076b0c172c9eb28fc8680807a5c920b03"
    ),
]

PACKED = [
    bytes.fromhex(
        "e790cdd3ac8e77ead4c39a39338d2e782bdd315264e56839eb5581cc6a1a51be"
    ),
    bytes.fromhex(
        "c6460ea6acfe2cbc55b05a7d4cf8780fc114848d632210cc84b43e894ba7a590"
    ),
    bytes.fromhex(
        "e17df48da0591bca0d1ebf37f3e9a27c29586d9d043e094ddeec1b63b420f185"
    ),
]

PLAIN = [
    bytes.fromhex(
        "ae3d3dac85367bce84ed2b8488aa2b7c3d159295d4cc1f0f5e715d2c1ac0af18"
    ),
    bytes.fromhex(
        "9271be0200dee152092440ba36dde89ff24d9144e1f332b8a130262bc0b37829"
    ),
    bytes.fromhex(
        "77c5504023ead6d2da4ac613e248cd49aa8992dabf94822e3744502f6b4369de"
    ),
]

MANIFEST = bytes.fromhex("bda8153c7f11e11d9d2966fbfbae409886861213be6c1885a3408e5941325978")


def normalized(doc):
    return [doc["backup_id"], bytes.fromhex(doc["db_blake3"]), bytes.fromhex(doc["uncompressed_db_blake3"]),
            Map(tuple(doc["cut_journal_ordinals"])), list(map(bytes.fromhex, doc["cut_packs_pages"])),
            list(map(bytes.fromhex, doc["uncompressed_page_blake3s"])), doc["cut_packs_total"],
            encode([[r, b, bytes.fromhex(x) if x else None] for r, b, x in doc["cut_branch_tips"]]),
            doc["created_at_ms"], doc["retain_until_ms"]]


def bundle():
    doc = manifest_doc(PACKED, PLAIN)
    seal = [9, ["bk", PACKED[0], MANIFEST, CUT, PACKED[1:], 3, 101, 200, 150]]
    manifest = normalized(json.loads(json_bytes(doc)))
    booked = [4, ROSTER, KEYS, encode(TIPS)]
    observed = [MANIFEST, PACKED[0], PLAIN[0],
                [[p, q, encode(xs)] for p, q, xs in zip(PACKED[1:], PLAIN[1:], PAGES)], booked]
    return [seal, manifest, booked, observed]


def cases():
    source = bundle()
    yield 170, list(map(encode, source)), True
    absent = Map(CUT.items[:-1])
    crossed = Map((([0, []], 0), ([1, "ds"], 5), ([1, "control"], 4)))
    for cut in (absent, crossed):
        swapped = change(change(source, [0, 1, 3], cut), [1, 3], cut)
        yield 170, list(map(encode, swapped)), False
    for where, value in (
        ([0, 1, 8], 100), ([0, 1, 1], PLAIN[0]), ([0, 1, 2], PLAIN[0]),
        ([1, 0], "other"), ([1, 1], PLAIN[0]), ([1, 2], PACKED[0]), ([1, 3], absent),
        ([1, 4], PACKED[1:][::-1]), ([1, 5], PLAIN[1:][::-1]), ([1, 6], 4),
        ([1, 7], encode([])), ([1, 8], 102), ([1, 9], 201),
        ([2, 0], 5), ([2, 1], ROSTER[1:]), ([2, 2], KEYS[::-1]), ([2, 3], encode([])),
        ([3, 0], PACKED[1]), ([3, 1], PLAIN[0]), ([3, 2], PACKED[0]),
        ([3, 3], source[3][3][::-1]), ([3, 3, 1, 0], PLAIN[2]), ([3, 3, 0, 1], PACKED[1]),
        ([3, 3, 0, 2], encode([])), ([3, 3, 1, 2], encode(PAGES[0])),
        ([3, 4, 1, 0, 2], 1), ([3, 4, 2], KEYS[:2]), ([3, 4, 3], encode([]))):
        yield 170, list(map(encode, change(source, where, value))), False
    for where, value in (([0, 1, 8], 200), ([3, 3, 1, 2], encode(PAGES[1])+b"\x00"),
                         ([3, 3, 0, 1], b""), ([1, 5, 0], b""), ([0, 1, 0], "bad/id")):
        yield 170, list(map(encode, change(source, where, value))), None


def reference():
    from blake3 import blake3
    import zstandard as zstd

    def decode_frame(raw):
        header = zstd.get_frame_parameters(raw)
        require(0 < header.content_size <= 8192, "Fixture content size")
        decoded = zstd.ZstdDecompressor().decompress(raw, allow_extra_data=False)
        require(len(decoded) == header.content_size, "Declared length")
        return decoded

    bodies = list(map(decode_frame, OBJECTS))
    for raw, plain, compressed_id, decoded_id in zip(OBJECTS, bodies, PACKED, PLAIN, strict=True):
        require(blake3(raw).digest() == compressed_id, "Compressed object digest")
        require(blake3(plain).digest() == decoded_id, "Uncompressed object digest")
        try:
            decode_frame(raw+raw)
        except zstd.ZstdError:
            pass
        else:
            raise RuntimeError("Two frames accepted")
    doc = manifest_doc(PACKED, PLAIN)
    require(blake3(json_bytes(doc)).digest() == MANIFEST, "Manifest digest")
    require(list(map(decode, bodies[1:])) == PAGES, "Page order")
    with closing(sqlite3.connect(":memory:")) as db:
        db.deserialize(bodies[0])
        db.execute("PRAGMA query_only=ON")
        require(db.execute("PRAGMA integrity_check").fetchall() == [("ok",)], "Embedded DB integrity")
        selected = db.execute("SELECT physical_key FROM pack_segments WHERE state='active' ORDER BY physical_key")
        require([key for key, in selected] == [k for page in PAGES for k in page], "DB cut keys")
        tips = db.execute("SELECT * FROM branches ORDER BY repo,branch")
        require([list(row) for row in tips] == TIPS, "DB cut tips")
        cells = db.execute("SELECT * FROM journal_shard_cursors")
        actual = Map(tuple(([t, repo or []], n) for t, repo, n in cells))
        require(encode(actual) == encode(CUT), "Tagged control/Repository cursor map")
        members = db.execute("SELECT * FROM repos ORDER BY repo")
        require([list(row) for row in members] == [row[:2] for row in ROSTER if row[1] < 4], "Cut roster")
    print("PASS BackupManifest candidate, 7 BLAKE3 digests, 3 single-frame objects, pinned DB and cut keys")


if __name__ == "__main__":
    reference()
