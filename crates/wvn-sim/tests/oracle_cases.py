"""Export the v0.34 decisions exercised by the Rust native oracle test."""

import sys

from formal.runner import core_vectors, restack_vectors
from formal.runner.wire import encode


def cases():
    for op, args, expected in core_vectors.log_cases():
        if op == 207:
            yield op, args, expected
    for op, args, expected in core_vectors.pack_cases():
        if op == 213:
            yield op, args, expected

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

    for op, args, expected in restack_vectors.cases():
        # The three-argument form of 374 returns internal alignment pairs.
        if op in (353, 354) or (op == 374 and len(args) == 4):
            yield op, args, expected


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(list(cases())))
