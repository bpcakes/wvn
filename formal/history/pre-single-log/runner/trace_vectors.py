"""sharded PROJ-00. Structural trace vectors with separately supplied WAL endpoints."""
from itertools import product

from .wire import encode, require

DOMAIN = b"wvn-trace-state-v1\0"
STATES = ({"generation": 1, "position": 0}, {"generation": 1, "position": 1},
          {"generation": 3, "position": 0})
HASHES = [bytes.fromhex(s) for s in (
    "27d54060cb363e221ed5223fe153dc28dc50d3070a9aa03abfd64faf262f7dfb",
    "6b412aff3248741ad8471a423886267e18d2b5b725eb85b556e0bfb6576b3864",
    "3f3d37195a408201e71d5285a354ea7a71379b6ff44fd55d11252e7462eecfe3",
)]
POINTS = [[DOMAIN+encode(s), h] for s, h in zip(STATES, HASHES, strict=True)]


def event(gen=1, tag=(0, "Project"), end=1, amount=1):
    return [1, gen, [0, []], 24, 123, "RestoreMachine", list(tag), HASHES[0], HASHES[end],
            STATES[0], STATES[end], amount]


def cases():
    maximum = 2**63-1
    for field, rejected in enumerate((
        (0, 2, True), (0, maximum, False),
        (0, "control", [0, None], [0, [0]], [1, ""], [1, "a/b"], [2, "control"]),
        (False, maximum), (True, maximum), ("", "a/b", "t"*129),
        (0, [0], [1], [1, 5], [1, True], [0, 1], [0, ""], [0, "a:b"], [2, "CacheHit"]),
        (b"", HASHES[0]+b"x"), (None, b"0"*31), (-1,), (-1,), (2**32, True)
    )):
        for bad in rejected:
            row = event()
            row[field] = bad
            yield 175, [encode(row), POINTS, 1, [], 1, [1]], None
    for invalid in (encode(event())[:-1], encode(event())+b"\0", encode(event()[:-1]),
                    encode(event()+[None]), b"\x98\x0c"+encode(event())[1:]):
        yield 175, [invalid, POINTS, 1, [], 1, [1]], None
    for shard in ([0, []], [1, "control"], [1, "ds"]):
        for end in (0, 1):
            for reason in range(5):
                row = event(tag=[1, reason], end=end, amount=0)
                row[2:5] = [shard, maximum-1, maximum-1]
                yield 175, [encode(row), POINTS, 1, [10], 1, [10]], [end == 0, True, True]
    for tag, end in product(([0, "Clear"], [0, "RestoreLineageReset"]), range(3)):
        for g, j in ((1, 1), (1, 3), (3, 1), (0, 1), (1, maximum), (3, 3)):
            for out in ([1], [1, 2], [1, 2, 3], [3, 4], [3, 4, 5]):
                for count in (0, 1, 2):
                    row = event(3 if end == 2 else 1, tag, end, count)
                    if tag[1] == "Clear":
                        permitted = g == j and out[:2] == [1, 2] and len(out)-2 == count
                    else:
                        permitted = j > g and count == 0
                    ok = 0 < g < maximum and 0 < j < maximum and j == row[1] and permitted
                    yield 175, [encode(row), POINTS, g, [1, 2], j, out], [end != 0, True, ok]
    for field, val in ((7, HASHES[1]), (8, HASHES[0]), (9, {}), (10, [False])):
        row = event()
        row[field] = val
        yield 175, [encode(row), POINTS, 1, [], 1, [10]], [True, False, True]
    yield 175, [encode(event()), POINTS[:1], 1, [], 1, [10]], [True, False, True]


if __name__ == "__main__":
    from blake3 import blake3

    for msg, digest in POINTS:
        require(blake3(msg).digest() == digest, "Wrong TraceState digest")
    print("PASS 3 independent BLAKE3 TraceState commitments")
