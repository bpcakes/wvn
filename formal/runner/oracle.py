"""Ring 0 canonical CBOR transport and differential checks."""

from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import itertools
import os
import struct
import subprocess
from . import core_vectors, decision_vectors, interop, kernel_matrix
from .wire import lead


def encode(value):
    if value is None:
        return b"\xf6"
    if type(value) is bool:
        return b"\xf5" if value else b"\xf4"
    if type(value) is int:
        return lead(0, value) if value >= 0 else lead(1, -1 - value)
    if type(value) is bytes:
        return lead(2, len(value)) + value
    if isinstance(value, (tuple, list)):
        return lead(4, len(value)) + b"".join(map(encode, value))
    raise TypeError(value)


def frame(raw):
    return struct.pack(">I", len(raw)) + raw


SINGLE_LOG = range(203, 407)
STATIC = {
    203: 131,
    204: 1247,
    205: 35,
    206: 23,
    207: 336,
    208: 160,
    209: 16,
    211: 138,
    212: 30,
    213: 3,
    214: 24,
    215: 4,
    216: 80,
    217: 121,
    218: 722,
    219: 169,
    220: 141,
    221: 237,
    222: 164,
    223: 330,
    224: 53834,
    225: 34,
    226: 60,
    227: 1251,
    228: 609,
    229: 112,
    230: 30,
    231: 288,
    232: 30,
    233: 42,
    234: 73,
    240: 1116,
    241: 404,
    250: 521,
    251: 198,
    252: 61,
    253: 113,
    254: 41,
    255: 127,
    258: 283,
    259: 304,
    260: 218,
    261: 250,
    263: 20,
    264: 134,
    265: 252,
    268: 574,
    272: 516,
    273: 120,
    274: 1350,
    277: 692,
    282: 102,
    285: 95,
    331: 53,
    339: 5632,
    340: 17645,
    348: 899,
    349: 122,
    352: 564,
    353: 830,
    354: 3645,
    356: 3843,
    358: 1248,
    364: 1148,
    374: 8092,
    375: 105,
    400: 15523,
    401: 7314,
    406: 15872,
}


def check_operations(covered):
    """Only requests expecting a typed result count, including null decisions."""
    active = {op for op in covered if op >= SINGLE_LOG.start}
    missing = set(SINGLE_LOG) - active
    extra = active - set(SINGLE_LOG)
    if missing or extra:
        raise RuntimeError(
            f"Oracle single-log operations differ. Missing {sorted(missing)}, unexpected {sorted(extra)}"
        )


def vectors(covered=None):
    from . import revert_vectors
    groups = (core_vectors.cases, decision_vectors.cases, kernel_matrix.cases, revert_vectors.cases)
    counts = Counter()
    for group in groups:
        source = group.__module__.rsplit(".", 1)[-1]
        for i, (op, args, expected) in enumerate(group()):
            counts[op] += 1
            if covered is not None:
                covered.add(op)
            yield (
                f"{source}.{group.__name__}[{i}] op={op}",
                encode([1, op, *args]),
                encode([1, 0, expected]),
            )
    interop.check_counts(STATIC, counts, "static")
    yield from malformed()


def malformed():
    for raw in (
        b"",
        b"\x18\x01",
        b"\x9f\xff",
        b"\x00\x00",
        b"\x82\x01",
        b"\x81" * 16 + b"\x00",
        b"\x99\x10\x01",
        b"\x5b" + b"\xff" * 8,
        b"\x61x",
        b"\x81\x18\x00",
        b"\xfa\0\0\0\0",
        b"\x9a\xff\xff\xff\xff",
        b"\xf7",
    ):
        yield "invalid CBOR", raw, encode([1, 1])
    # No selector takes zero arguments. Include unassigned numbers between
    # domains, the first number above the current table and the u64 bound.
    for op in (*range(SINGLE_LOG.stop + 1), (1 << 64) - 1):
        yield (
            f"missing arguments or unassigned op={op}",
            encode([1, op]),
            encode([1, 2]),
        )
    # Retired selectors stay unavailable even with formerly valid data.
    for bad in (
        [1, 60, 2, 0],
        [1, 131, 0, [], 0, []],
        [1, 132, 22, [], False, []],
        [1, 133, 31, []],
        [1, 131, 23, True, 0, []],
        [1, 132, 26, [], 0, []],
        [2, 204, b""],
        [1, 203, False, b""],
        [1, 215, 0, 0],
    ):
        yield f"invalid schema op={bad[1]}", encode(bad), encode([1, 2])


@cache
def summary():
    check_operations(STATIC.keys() | interop.HISTORY.keys())
    count = sum(STATIC.values()) + sum(1 for _ in malformed()) + interop.ORACLE_CASES
    return (
        f"PASS oracle  {count} CBOR decisions and rejections, 3 stream errors, "
        f"Ring 0 with {interop.ORACLE_CASES} single-log interop cases, "
        f"{len(SINGLE_LOG)} single-log operations exercised "
        f"({STATIC[400]:,} erasure timing, {STATIC[401]:,} exact inverse and "
        f"{STATIC[406]:,} MergeConflict path decisions)"
    )


def compare(command, directory, env, fixtures):
    requests = b"".join(frame(raw) for _, raw, _ in fixtures)
    proc = subprocess.run(
        command,
        cwd=directory,
        env=env,
        input=requests,
        capture_output=True,
        timeout=360,
    )
    if proc.returncode:
        raise RuntimeError(
            f"Oracle exited {proc.returncode} after {len(proc.stdout)} bytes\n"
            f"{proc.stderr.decode(errors='replace')}"
        )
    pos = 0
    for label, raw, expected in fixtures:
        want = frame(expected)
        actual = proc.stdout[pos : pos + len(want)]
        if actual != want:
            raise RuntimeError(
                f"Oracle mismatch {label} input {raw[:100].hex()} "
                f"expected {want[:100].hex()} ({len(want)} bytes) "
                f"received {actual[:100].hex()} ({len(actual)} bytes)"
            )
        pos += len(want)
    if len(proc.stdout) != pos:
        raise RuntimeError("Unexpected trailing oracle output")


def batches(fixtures):
    # Keep both the encoded body and the number of short decisions bounded.
    batch = []
    size = 0
    for case in fixtures:
        weight = len(case[1]) + len(case[2]) + 8
        if batch and (size + weight > 20 << 20 or len(batch) >= 30000):
            yield batch
            batch = []
            size = 0
        batch.append(case)
        size += weight
    if batch:
        yield batch


def compare_batches(command, directory, env, fixtures):
    # The driver is stateless across requests. Keep at most one batch per
    # worker in flight and check every subprocess result in source order.
    workers = min(6, max(1, (os.cpu_count() or 2) // 2))
    pending = deque()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for batch in batches(fixtures):
            if len(pending) == workers:
                pending.popleft().result()
            pending.append(pool.submit(compare, command, directory, env, batch))
        while pending:
            pending.popleft().result()


def verify(command, directory, env, extra=()):
    _, history, dynamic = interop.prepared()
    covered = set(dynamic)
    fixtures = list(vectors(covered))
    check_operations(covered)
    compare_batches(command, directory, env, itertools.chain(fixtures, history, extra))
    for invalid in (b"\x00", frame(b"\xf6")[:-1], struct.pack(">I", 4194305)):
        bad = subprocess.run(
            command,
            cwd=directory,
            env=env,
            input=invalid,
            capture_output=True,
            timeout=30,
        )
        if bad.returncode == 0 or bad.stdout:
            raise RuntimeError("Oracle accepted a partial or oversized frame")
    print(summary(), flush=True)
