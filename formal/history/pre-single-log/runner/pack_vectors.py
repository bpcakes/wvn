"""Regression fixtures for the pre-migration Pack and sharded log.

The default runner compares literal known answers without third-party modules.
Run 'python3 -m formal.runner.pack_vectors' with the blake3 package installed
to recompute every auxiliary digest using a separate implementation.
"""
import struct

from .protocol_vectors import (CHAIN0, CHAIN1, HASH, ISSUER, ULID, PACK, change,
                               pack_key, prefix, auxiliary)
from .wire import decode, encode, require

RAW = b"fn main() {}\n"
BLOB = bytes.fromhex("2d1ebfa706ba230165250f744796a92accba5e1b6fa357983b65319da33f8e93")
TREE = bytes.fromhex("1de5e65a24f80eaf3b43810b9cc50bb46e268eb7f0b85c207affba94944a1a46")
EMPTY = bytes.fromhex("927744d5f6731a6adaa6cfe76317f30e815062429ae293f25f389b2fcb3965f8")
SKEL = bytes.fromhex("5cb5852a76825f986465f30f45661d21429cf006ab50c528edbf8c1eef8c378d")
DATA_PACK = bytes.fromhex("56287e250d05db00a26e92af4609142336122659cd9dcf045b2f70c36ca52345")
TREE_PACK = bytes.fromhex("478c35d73557e0061dfb0d9ea6a2ef12024d72ec34fd837d3e176dc74ba025d2")
FILE = [0, [BLOB, BLOB, False, False, len(RAW)]]
DIRECTORY = [1, False, False, [["main.rs", FILE]]]
EMPTY_TREE = [1, False, False, []]
TICKET = [1, b"\x77"*16, ISSUER, "ds", b"\x88"*32, "src/main.rs", BLOB, 1700000060000]
SKELETON = [1, TREE, [["main.rs", 0, None]]]


def archive(kind, digest, entries):
    """Emit by physical order, then by member ID for the two index columns."""
    payload = bytearray()
    pairs = []
    for member, plain, tag, frame in entries:
        pairs.append((member, struct.pack("<QIIB", len(payload), len(frame), plain, tag)))
        payload.extend(frame)
    pairs.sort()
    words = struct.pack("<256I", *(sum(mid[0] <= b for mid, _ in pairs) for b in range(256)))
    index = words+b"".join(k for k, _ in pairs)+b"".join(v for _, v in pairs)
    footer = struct.pack("<8sB3sIQQ32s", b"WVNPACK1", kind, b"\1\0\0", len(entries), len(payload),
                         len(index), digest)
    return bytes(payload) + index + footer


def single(kind, digest, member, tag, body):
    return archive(kind, digest, [(member, len(body), tag, bytes([1, 0, tag])+body)])


def packs():
    return (single(2, DATA_PACK, BLOB, 3, RAW),
            single(1, TREE_PACK, TREE, 1, encode(DIRECTORY)))


def examples():
    """Pre-migration Pack layout with an implicit 32-byte member ID."""
    data, trees = packs()
    require((len(data), len(trees)) == (1153, 1228), "Wrong Pack length")
    for record in (DIRECTORY, EMPTY_TREE, TICKET, SKELETON):
        require(decode(encode(record)) == record, "Noncanonical auxiliary record")
    return data, trees


def known_answers():
    authority, _ = auxiliary()
    data, trees = examples()
    return (
        ("GenesisBootstrap", prefix("jframe")+authority[0], CHAIN0),
        ("CreateRepository", prefix("jframe")+authority[1], CHAIN1),
        ("WholeBlob", RAW, BLOB), ("DataPack", data[:-64], DATA_PACK),
        ("Tree", prefix("tree")+encode(DIRECTORY), TREE), ("TreePack", trees[:-64], TREE_PACK),
        ("empty Tree", prefix("tree")+encode(EMPTY_TREE), EMPTY),
        ("SkeletonManifest", prefix("skeleton")+encode(SKELETON), SKEL),
    )


def changed(raw, offset, value):
    out = bytearray(raw)
    out[offset] = value
    return bytes(out)


def local_names():
    # sharded WIRE-DEL-01 private directory components. The logical keys are untouched.
    allowed = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-"
    inputs = [b"", b".", b"..", b"r", b"R", b"R"*128, b"a"*129,
              b"A/B", b"a:b", b"\x00", "é".encode(), b"\xff", allowed, allowed[::-1]]
    inputs.extend(bytes([i]) for i in range(256))
    for raw in inputs:
        if not (0 < len(raw) <= 128 and all(i in allowed for i in raw)):
            yield 136, [raw], None
            continue
        high = bytes(97 + (i >> 4) for i in raw)
        low = bytes(97 + (i & 15) for i in raw)
        yield 136, [raw], [high, low]


def delete_scan_cases():
    # Project logical S3 names and private LocalPackStore paths independently.
    # A null answer means the scan failed. A false answer is permission to
    # continue only after the remaining WAL and restore checks.
    for local in (False, True):
        for kind, directory in ((1, "trees"), (2, "data")):
            for repo in ("ds", ".", "..", "r", "R", "x"*128):
                where = repo
                if local:
                    where = "/".join("".join(chr(97+((x >> shift) & 15))
                                             for x in repo.encode()) for shift in (4, 0))
                key = pack_key(repo, kind, HASH)
                fresh = pack_key(repo, kind, HASH, "F"*26)
                root = f"authority/deletes/{where}/{directory}/{ULID}/"
                attempts = [str(x)*26 for x in (0, 1)]
                opened, closed = [], []
                for i, ident in enumerate(attempts):
                    opened.append([(root+ident+".intent.cbor").encode(),
                                   encode([1, key, repo, ULID, ident, 11, 86_400_012])])
                    closed.append([(root+ident+".done.cbor").encode(),
                                   encode([1, key, ident, i, 86_400_013])])
                a, b = opened
                u, v = closed
                for rows, reply in (([], False), ([a], True), ([a, b], True),
                                    ([a, b, v], True), ([v, b, a], True),
                                    ([b, u, a, v], False), ([v, u, b, a], False),
                                    ([u], None), ([a, v], None), ([a, b, a], None),
                                    ([a, [u[0], v[1]]], None),
                                    ([a, [u[0], u[1]+b"0"]], None),
                                    ([a, [u[0], encode([1, fresh, attempts[0], 0, 2])]], None),
                                    ([[b[0], a[1]]], None)):
                    pages = [rows[:1], [], rows[1:]]
                    yield 159, [local, key.encode(), pages], reply
                    for required, verified, prior, reopen in (
                        ([key], [key], [], reply is False),
                        ([key, fresh], [fresh], [], False),
                        ([key], [key, fresh], [key], False),
                        ([fresh], [fresh], [key], reply is not None),
                        ([], [], [], reply is not None),
                    ):
                        yield 193, [local, pages, *[[k.encode() for k in ks]
                                                  for ks in (required, verified, prior)]], reopen
                yield 159, [local, fresh.encode(), [opened]], False
                yield 159, [not local, key.encode(), [opened]], None
                # sharded MUT-GC-01 uses the one final Write-Actor cut. Exercise each
                # field alone, then expiry and plan rows on the same key.
                p, q = key.encode(), fresh.encode()
                stamp, now = 11, 86_400_012
                base = [[q], [[q, None]], [q], [q], [q], [q], [q]]
                head = [local, *a, p, stamp, now]
                yield 192, [*head, base], True
                for idx in (0, 2, 3, 4, 5, 6):
                    yield 192, [*head, [*base[:idx], [q, p], *base[idx+1:]]], False
                for deadline in (now-1, now, now+1, None):
                    pending = [[p, now], [p, deadline], [q, None]]
                    yield 192, [*head, [base[0], pending, *base[2:]]], deadline in (now-1, now)
                for i, bad in enumerate((not local, b[0], a[1]+b"0", q, stamp-1, now-1)):
                    yield 192, [*head[:i], bad, *head[i+1:], base], False
                early = encode([1, key, repo, ULID, attempts[0], stamp, now-1])
                yield 192, [local, a[0], early, p, stamp, now-1, base], False


def incarnation_name(generation, issued):
    alphabet = b"0123456789ABCDEFGHJKMNPQRSTVWXYZ"
    value = (generation << 65) | issued
    return bytes(alphabet[(value >> shift) & 31] for shift in range(125, -1, -5))


def incarnation_cases():
    # Candidate durable allocator. Check boundary digits and signed limits.
    limit = (1 << 63)-1
    bounds = [0, 1, 31, 32, limit-2, limit-1, limit]
    for g in bounds:
        for old in bounds+[1 << i for i in range(0, 63, 5)]:
            want = None
            if 0 < g < limit and old < limit-1:
                want = [incarnation_name(g, old+1), old+1, g, old+1]
            yield 160, [g, old], want


def cases():
    yield from incarnation_cases()
    yield from delete_scan_cases()
    yield from local_names()
    data, trees = examples()
    for raw, digest in ((data, DATA_PACK), (trees, TREE_PACK)):
        for op in (13, 103):
            yield op, [digest, raw], True
            yield op, [digest[::-1], raw], False
        for i in range(len(raw)):
            # Single-member ID suffix changes preserve the fanout and
            # sort order. Only a recomputed external digest can catch
            # these, so supply a distinct expected result for that case.
            if i >= len(raw)-1137 or i < 3:
                suffix = len(raw)-112 <= i < len(raw)-81
                yield 103, [HASH if suffix else digest, changed(raw, i, raw[i] ^ 128)], False
        for gap in (1, 2, 15, 17):
            yield 103, [digest, changed(raw, len(raw)-73, gap)], False
        yield 103, [digest, changed(raw, -54, 1)], False
        yield 103, [digest, changed(raw, -69, 14)], False
        yield 103, [digest, raw+b"\0"], False
        yield 103, [digest, raw[:-1]], False
    # ID order is independent of physical order. The expected digest
    # is intentionally opaque in all synthetic tests.
    for order in (False, True):
        for gap in (-1, 0, 1):
            rows = [(HASH, 1, 3, b"\1\0\3a"), (BLOB, 2, 4, b"\1\0\4bc")]
            if order:
                rows.reverse()
            raw = archive(2, HASH, rows)
            second = -98 if not order else -81
            yield 103, [HASH, changed(raw, second, raw[second]+gap)], gap == 0
    for kind in range(8):
        for flags in (0, 1, 2, 3, 4, 255):
            for lane in (1, 2):
                valid = kind in ((1, 2, 6) if lane == 1 else (3, 4, 5))
                tag = bytes((1, flags, kind))
                frame = tag + (HASH if flags == 3 else b"") + b"m"
                raw = archive(lane, HASH, [(HASH, 1, kind, frame)])
                valid &= flags in (0, 1, 3) and (kind != 5 or flags == 0)
                yield 103, [HASH, raw], valid
    for bad in range(36):
        frame = (b"\1\3\3"+HASH+b"z")[:bad]
        yield 103, [HASH, archive(2, HASH, [(HASH, 1, 3, frame)])], False
    for layout in (PACK, [pack_key("ds", 2, DATA_PACK), "ds", DATA_PACK, 2, 1153, 1, 16, 1073]):
        yield 104, [encode(layout)], True
        for i, bad in enumerate(("packs/", "x", bytes(32), 0, 0, 0, 0, 0)):
            yield 104, [encode(change(layout, [i], bad))], False
    # Already-decoded pages with independent authenticated digests.
    keys = sorted(pack_key("ds", 2, bytes([i])*32) for i in range(6))
    for pos in range(len(keys)+1):
        digest = [DATA_PACK, TREE_PACK]
        parts = [[digest[0], keys[:pos]], [digest[1], keys[pos:]]]
        record = [parts, digest, len(keys), keys]
        yield 115, [encode(record)], 0 < pos < len(keys)
        for path, invalid in (((1,), digest[::-1]), ((1,), digest[:1]), ((2,), 7),
                              ((2,), 5), ((3,), keys[:-1]), ((3,), keys[1:]),
                              ((0, 0, 0), b""), ((0, 1, 0), HASH)):
            yield 115, [encode(change(record, path, invalid))], False
        for bad in ([*keys, keys[-1]], [keys[0], *keys], keys[::-1], ["blob"]):
            mutated = [[digest[0], bad[:pos]], [digest[1], bad[pos:]]]
            yield 115, [encode([mutated, digest, len(bad), bad])], False
    for n in (0, 1, 1024, 1025):
        body = [[[HASH, []]]*n, [HASH]*n, 0, []]
        yield 115, [encode(body)], n == 1
    yield 115, [b""], None
    m = 2**63-1
    for old in (0, 3, m-2, m-1):
        for epoch in (old, old+1, old+2):
            for mask in range(32):
                for readers in ([], [[old, 10]], [[old, 11]], [[old, 10], [old, 12]]):
                    clear = not mask and epoch < m and old+1 == epoch and all(p[1] <= 10 for p in readers)
                    args = [bool(mask & 1), not mask & 2, mask & 4, mask & 8,
                            bool(mask & 16), old, 10, epoch, readers]
                    yield 116, args, [clear, epoch <= old, True]
    age = 86400000
    intent = [1, PACK[0], "ds", ULID, "0"*26, 11, age+12]
    done = [1, PACK[0], "0"*26, 0, age+13]
    for repo in ("ds", "control", "a-b", "a"*128):
        for kind, directory in ((1, "trees"), (2, "data")):
            key = pack_key(repo, kind, HASH)
            new = f"authority/deletes/{repo}/{directory}/{ULID}/{'0'*26}"
            old = f"authority/deletes/{key}/{'0'*26}.cbor"
            yield 113, [encode([1, key, repo, ULID, "0"*26, 11, age+12])], [
                (new+".intent.cbor").encode(), (new+".done.cbor").encode(), old.encode()]
    for stamp in (10, 11, 12, 13, age+13):
        for mask in range(128):
            yield 114, [stamp, age+12, *(bool(mask & 2**i) for i in range(7))], (stamp < 12 and not mask)
        for outcome in range(3):
            yield 105, [encode(change(intent, [5], stamp)), encode(change(done, [3], outcome))], (
                stamp <= 11 and outcome <= 1)
    for i, bad in enumerate((0, pack_key("ds", 2, HASH), "1"*26, 2, 2**63-1)):
        yield 105, [encode(intent), encode(change(done, [i], bad))], False
    for i, bad in enumerate((0, PACK[0]+"x", "other", ULID.lower(), "u", -1, 2**63-1)):
        yield 105, [encode(change(intent, [i], bad)), encode(done)], False
        yield 113, [encode(change(intent, [i], bad))], None


if __name__ == "__main__":
    from blake3 import blake3

    fixtures = known_answers()
    for label, message, wanted in fixtures:
        require(blake3(message).digest() == wanted, f"Digest mismatch for {label}")
    print(f"PASS {len(fixtures)} auxiliary BLAKE3 answers")
