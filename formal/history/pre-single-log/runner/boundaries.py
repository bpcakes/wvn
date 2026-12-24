"""Optional independent checks at the Wave 1–3 wire limits.

Use a compiled oracle built from the same sources. These checks deliberately
run outside the default suite so it stays independent of third-party packages.
"""
import argparse
from itertools import islice, product
from pathlib import Path
import random
import subprocess

from . import pack_vectors, protocol_vectors, review, scope_vectors, wave3_vectors
from .wire import encode as wire_encode, require


def encode(value):
    # The generated limit fixtures use the same type and fixed-length names,
    # except for the control tag, which sorts first under both orderings.
    # Do not use length-first sorting as the protocol's general map order.
    import cbor2
    return cbor2.dumps(value, canonical=True)


def frame(value):
    data = encode(value)
    require(len(data) <= 1 << 20, "Probe exceeds the oracle transport limit")
    return len(data).to_bytes(4, "big") + data


def check(oracle, op, args, expected):
    request = frame([1, op, *args])
    result = subprocess.run([oracle], input=request, capture_output=True, check=True, timeout=180)
    require(result.stdout == frame([1, 0, expected]), f"Wrong result for operation {op} on {len(request)} bytes")


def published(oracle):
    import cbor2
    from blake3 import blake3

    records, _ = protocol_vectors.auxiliary()
    for name, message, wanted in pack_vectors.known_answers():
        require(blake3(message).digest() == wanted, f"Wrong {name} digest")
    for raw in records:
        require(encode(cbor2.loads(raw)) == raw, "Authority record failed to round-trip")
    for x in (pack_vectors.DIRECTORY, pack_vectors.EMPTY_TREE, pack_vectors.TICKET, pack_vectors.SKELETON):
        require(encode(x) == wire_encode(x), "Content encoders disagree")
    check(oracle, 106, records, [False, False, False])
    print("PASS nine auxiliary CBOR bodies, eight digests and three unmet settlement prerequisites")
    return cbor2.loads(records[2])


def third_wave(oracle):
    """Use a separate codec on the supplied bytes and exercise each size boundary."""
    import cbor2
    from blake3 import blake3

    bodies = wave3_vectors.auxiliary()
    for raw in bodies:
        require(encode(cbor2.loads(raw)) == raw, "Wave 3 CBOR codec disagreement")
    known = list(wave3_vectors.known_answers())
    for name, message, wanted in known:
        require(blake3(message).digest() == wanted, f"Wrong {name} commitment")
    # The published parity Receipt and build Receipt IDs have no corresponding
    # bodies here. Supplemental histories deliberately have their own digests.
    require(len(known) == 23 and len(bodies) == 19, "Review full vector coverage")
    print("PASS 19 sharded regression CBOR records and 23 reproducible commitments")

    for n in (65535, 65536, 65537):
        # Keep each individual probe below 1 MiB. Verify the structural
        # fields separately, then test both counts on an actual Tree DAG.
        keys = [f"{i:05x}" for i in range(n)]
        entries = dict.fromkeys(keys, [1, [b"x"]])
        dirs = [[None, []]]+[[s, []] for s in keys[1:]]
        for x in ([1, True, entries, []], [1, True, {}, dirs], [1, True, {}, [[None, keys]]]):
            check(oracle, 137, [0, encode(x)], n <= 65536)
    (layers, members, _), lookup = scope_vectors.known_answers()
    for message, wanted in lookup:
        require(blake3(message).digest() == wanted, "Wrong scope fixture commitment")
    for n in (15, 16, 17):
        check(oracle, 186, [layers[n], n, members, lookup], [2**n, 2**(n+1)-1, n == 15])
    print("PASS ScopeManifest field bounds and expanded counts at 15, 16 and 17 binary levels")


def sizes(oracle):
    for n in (65535, 65536, 65537):
        for value in ("A"*n, [0]*n, dict.fromkeys(range(n), 0)):
            check(oracle, 82, [encode(value)], n <= 65536)
    # A two-byte unsigned integer precedes a one-byte empty string by
    # encoded bytes. Length-first ordering would reverse them.
    check(oracle, 82, [b"\xa2\x18\x64\x00\x40\x01"], True)
    check(oracle, 82, [b"\xa2\x40\x01\x18\x64\x00"], False)
    for n in (65535, 65536, 65537):
        tree = [1, False, False, [[f"{i:05x}", [1, [b"a"]]] for i in range(n)]]
        check(oracle, 107, [1, encode(tree)], n <= 65536)
    print("PASS canonical map order and text, array, map and Tree counts around 65,536")


def cut(oracle, seal):
    from blake3 import blake3

    # Unique three-byte names let the complete roster and the complete
    # cursor map fit together in one request. Creation order is deliberately
    # opposite to encoded-key order. Genesis is at 0, creations at 1..n.
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
    n = 65535
    keys = ["".join(row) for row in islice(product(alphabet, repeat=3), n+1)]
    roster = [[k, i, 0] for i, k in enumerate(reversed(keys[:n]), 1)]
    cursors = {(0, ()): n+1} | {(1, k): 0 for k in keys[:n]}
    raw = encode(cursors)
    check(oracle, 101, [n+1, encode(roster), raw], [False, True])
    check(oracle, 101, [n+1, encode(roster[::-1]), raw], [False, True])
    duplicate = roster[:-1] + [roster[0]]
    check(oracle, 101, [n+1, encode(duplicate), raw], [False, False])
    for name in (keys[0], keys[n//2], keys[n-1]):
        changed = dict(cursors)
        del changed[1, name]
        check(oracle, 101, [n+1, encode(roster), encode(changed)], [False, False])
        changed[1, name] = 1
        check(oracle, 101, [n+1, encode(roster), encode(changed)], [False, False])

    # SealBackup structural checks only. The placeholder digests stand
    # for authenticated pages. The SQLite fixture tests actual inventory.
    seal[2] = n+1
    fields = seal[6][0][1]
    fields[3] = cursors
    for pages in (1, 1024, 1025):
        fields[4] = [blake3(i.to_bytes(4, "big")).digest() for i in range(pages)]
        fields[5] = pages * 65536
        check(oracle, 85, [encode(seal)], pages <= 1024)
    fields[4] = fields[4][:-1]
    fields[5] = 1024 * 65536 + 1
    check(oracle, 85, [encode(seal)], False)
    fields[5] -= 1
    cursors[1, keys[n]] = 0
    check(oracle, 85, [encode(seal)], False)
    print("PASS exact 65,535-Repository cut in both orders, missing and stale cursors, duplicates and page bounds")


def projection(oracle):
    import zstandard as zstd

    # Segment-prefix instance of MatchesAny. One sibling is denied.
    for i in (0, 8191, 8192):
        check(oracle, 126, [[b"dir"], [b"dir/8192"], [b"dir"], True, f"dir/{i:04d}".encode()],
              [i != 8192, i != 8192, False, False, False])
    rng = random.Random(20)
    alphabet = b"abcdefghijklmnopqrstuvwxyz012345" * 8
    entries = [[f"{i:04d}", [1, [rng.randbytes(4096).translate(alphabet)]]] for i in range(8193)]
    source_size = len(encode([1, False, False, entries]))
    require(source_size == 33656851 and source_size < 50 << 20, "Wrong source Tree size")
    visible = encode([1, False, False, entries[:-1]])
    for level in (1, 3, 7):
        payload = zstd.ZstdCompressor(level=level, write_content_size=True).compress(visible)
        header = zstd.get_frame_parameters(payload)
        require(header.content_size == len(visible) and header.window_size <= 8 << 20, "Wrong zstd profile")
        require(zstd.ZstdDecompressor().decompress(payload) == visible, "Lossy projection")
        size = 3 + len(payload)  # version, flags, kind
        require(size > 16 << 20, "This example no longer exceeds the bstr bound")
        print(f"PASS level {level} ZstdNoDict frame of {size:,} bytes exceeds 16 MiB")


def trace_corpus(oracle):
    """Check all current projection examples under each supported digest family."""
    from . import catalog, kernel_trace, record, tlc, trace_replay
    from .oracle import compare
    suite = catalog.load()
    pins, digest = review.load(), catalog.inputs()
    _, rows = record.checked_corpus(pins, digest, suite)
    projected = kernel_trace.roundtrip(suite, rows, stutters=True)
    for alg in (1, 2, 3):
        cases = kernel_trace.oracle_fixtures(suite, rows, algorithm=alg)
        count = 0
        while batch := list(islice(cases, 1024)):
            compare([str(oracle)], oracle.parent, None, batch)
            count += len(batch)
        print(f"PASS {count:,} KernelTraceEvent decisions with digest algorithm {alg}")
    trace_replay.validate(*tlc.tools(), suite, projected)
    record.check_stable(pins, digest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path, help="path to the compiled wvn-spec-oracle")
    parser.add_argument("--trace-corpus", action="store_true",
                        help="also check the Ring 0 recorded Safe paths against Lean and TLC")
    args = parser.parse_args()
    oracle = args.oracle.resolve(strict=True)
    review.check_scope(review.load())
    seal = published(oracle)
    sizes(oracle)
    third_wave(oracle)
    cut(oracle, seal)
    projection(oracle)
    if args.trace_corpus:
        trace_corpus(oracle)


if __name__ == "__main__":
    main()
