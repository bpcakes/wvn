"""Export the v0.34 decisions exercised by the Rust native oracle test."""

from copy import deepcopy
import hashlib
from itertools import permutations, product
import struct
import sys

from docs.vectors.verify_ring0_vectors import blake3_xof
from formal.runner import core_vectors, decision_vectors, restack_vectors, scenario_vectors
from formal.runner.wire import encode


def _coland_digest(alg, data):
    if alg == 1:
        return [1, blake3_xof(data, 32)]
    return [alg, {2: hashlib.sha384, 3: hashlib.sha512}[alg](data).digest()]


def _coland_alternatives(base_enqueue):
    """Pure-Python single- and mixed-algorithm QueueCohort (Op 391) cases without external wheels."""
    domain = b"wvn-coland-v1\0"

    def specs_and_obs(gid, addresses, algorithms):
        salts = [bytes([i + 1]) * 32 for i in range(len(addresses))]
        payloads = [
            b"M" + salt + encode(list(addr))
            for salt, addr in zip(salts, addresses, strict=True)
        ]
        member_pres = [domain + p for p in payloads]
        tags = [
            _coland_digest(alg, pre)
            for pre, alg in zip(member_pres, algorithms, strict=True)
        ]
        group_pre = domain + b"G" + encode([gid, sorted(tags, key=encode)])
        specs = [
            [gid, salt, len(tags), _coland_digest(alg, group_pre)]
            for salt, alg in zip(salts, algorithms, strict=True)
        ]
        return specs, member_pres, tags, group_pre

    for size, alg in product((2, 3, 8, 15, 16), (1, 2, 3)):
        gid = core_vectors.UID
        members = [(f"r{i}", f"main/{i}", f"c{i}") for i in range(size)]
        specs, mpres, tags, gpre = specs_and_obs(gid, members, [alg] * size)
        width = {1: 32, 2: 48, 3: 64}[alg]
        for i in (0, size - 1):
            row = deepcopy(base_enqueue)
            r, branch, change = members[i]
            row[0] = r
            row[2][0][1][1:4] = [branch, change, [alg, bytes(width)]]
            row[2][0][1][5] = specs[i]
            raw = encode(row)
            for values in (tags, tags[::-1], tags[1:] + tags[:1]):
                yield 391, [raw, values], [mpres[i], gpre]
            for values in ([], tags[:1], tags * 17, [[1, bytes(31)], tags[1]]):
                yield 391, [raw, values], None

    # Mixed default algorithms (BLAKE3-256 + SHA-384 + SHA-512) across all 6 algorithm orders
    # and all 6 partner-tag permutations.
    addresses = [(f"team{i}", "main", f"c{i}") for i in range(3)]
    for algs in permutations([1, 2, 3]):
        specs, mpres, tags, gpre = specs_and_obs(core_vectors.UID, addresses, algs)
        for j, (r, branch, name) in enumerate(addresses):
            row = deepcopy(base_enqueue)
            row[0] = r
            row[2][0][1][1:] = [branch, name, tags[j], None, specs[j]]
            raw = encode(row)
            for perm in permutations(tags):
                yield 391, [raw, list(perm)], [mpres[j], gpre]

    for index, value in (
        (0, "."),
        (1, bytes(31)),
        (1, bytes(33)),
        (2, 1),
        (2, True),
        (2, 17),
        (3, [2, bytes(48)]),
    ):
        row = deepcopy(base_enqueue)
        row[2][0][1][5][index] = value
        yield 391, [encode(row), [[1, bytes(32)]] * 2], None
    for bad in ([core_vectors.UID, 2], None, []):
        row = deepcopy(base_enqueue)
        row[2][0][1][5] = bad
        yield 391, [encode(row), [[1, bytes(32)]] * 2], None


def cases():
    for op, args, expected in core_vectors.schema_cases():
        if op == 203 and args[0] in (0, 1, 2, 3):
            yield op, args, expected
        elif op == 215:
            yield op, args, expected

    for op, args, expected in core_vectors.log_cases():
        if op in (207, 208):
            yield op, args, expected

    for op, args, expected in decision_vectors.scope_cases():
        if op == 218:
            yield op, args, expected

    for op, args, expected in decision_vectors.grant_cases():
        if op == 229:
            yield op, args, expected

    for op, args, expected in core_vectors.pack_cases():
        if op in (211, 213):
            yield op, args, expected

    # Explicit 8 MiB single-segment and window-descriptor boundaries for Op 211 (`CoreEnvelope.parse`).
    cap = 8 * 1024 * 1024
    for fhd, win, ulen, ok in [
        (0xA0, b"", cap, True),
        (0xA0, b"", cap + 1, False),
        (0x80, bytes([0x68]), cap + 1, True),
        (0x80, bytes([0x69]), cap + 1, False),
    ]:
        zstd = (
            bytes.fromhex("28b52ffd")
            + bytes([fhd])
            + win
            + struct.pack("<I", ulen)
            + b"\x01\x00\x00"
        )
        raw = bytes([1, 1, 1]) + zstd
        yield 211, [1, 1, 1, ulen, raw], [1, 0, len(zstd)] if ok else None
    # Truncated zstd frame with only 2 trailing bytes (< 3-byte block header).
    zstd_short = (
        bytes.fromhex("28b52ffd")
        + bytes([0xA0])
        + struct.pack("<I", 256)
        + b"\x01\x00"
    )
    yield 211, [1, 1, 1, 256, bytes([1, 1, 1]) + zstd_short], None
    # Zero-byte FastCdcChunk (`kind = 4`) must be rejected.
    yield 211, [2, 1, 4, 0, bytes([1, 0, 4])], None

    # The single-piece vectors cannot distinguish final and nonfinal minima.
    digest = [1, b"d" * 32]
    for first, last, expected in [
        (262144, 1, True),
        (1, 262144, False),
        (262143, 2, False),
        (262144, 262144, True),
        (262144, 4194305, False),
    ]:
        manifest = [1, digest, first + last, [[digest, first], [digest, last]]]
        yield 213, [encode(manifest)], expected

    yield from scenario_vectors.change_limit()
    for op, args, expected in scenario_vectors.inventory_cases():
        if op == 362:
            yield op, args, expected

    for op, args, expected in restack_vectors.cases():
        # The three-argument form of 374 returns internal alignment pairs.
        if op in (353, 354) or (op == 374 and len(args) == 4):
            yield op, args, expected

    # Embedded newline in an excluded agent Markdown filename (`ProseGuard.lean`).
    yield 353, [b"docs/AGENTS\nnotes.md", False, b"# doc\n", b"# doc2\n"], False

    # Single- and mixed-algorithm QueueCohort co-landing preimages (`Op 391`).
    base_enqueue = next(
        e
        for e in core_vectors.entries()
        if e[1] == 16 and e[2][0][0] == 0 and e[2][0][1][5] is not None
    )
    yield from _coland_alternatives(base_enqueue)


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(list(cases())))
