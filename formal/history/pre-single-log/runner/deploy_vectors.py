"""Cross the Wave 3 / Wave 4 boundary at the active REP 8 payload.

These are two independently calculated known answers. The test only
accepts the companion encoding for its proposed dispatch binding.
"""
from . import wave3_vectors as w
from .protocol_vectors import change, DS, prefix, ULID
from .wire import encode, require

ANSWERS = (
    "11a749f701110a392da60ccfac43cc3c0ecbfef8c6993edb2351372d57bea588",
    "ca9775aedb023c53481bfcba56ad61a3f68baf0ae880bbc2abbdf3925a1f3227",
)


def fixture(digest):
    repo, dep, step, release = "ds", ULID, "apply/main", ULID[:-1]+"W"
    fields = [repo, dep, step, release]
    raw = [f.encode() for f in fields]
    a = prefix("ext-op")+b"".join(raw)
    b = prefix("ext-op")+encode([1, *fields])
    old, chosen = digest(a), digest(b)
    origin = w.origin(2, 0x19, 3, step)
    data = [origin, [dep, "prod", release, chosen]]
    frame = [1, DS, 1, bytes(32), 1, 2000, [[8, data]]]
    return raw, a, b, old, frame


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
    (raw, a, b, old, frame), lookup = known_answers()
    for path, value, accepted in (
            ([4], 1, True), ([6, 0, 1, 0, 3], 3, True),
            ([6, 0, 1, 0, 4], "new_runner", True),
            ([6, 0, 1, 0, 5], b"y"*32, True), ([6, 0, 1, 0, 6], b"x"*32, True),
            ([6, 0, 1, 0, 0], "other", False), ([6, 0, 1, 0, 1], 0, False),
            ([6, 0, 1, 0, 2], "check", False), ([6, 0, 1, 0, 2], "ios:archive", False),
            ([6, 0, 1, 0, 7], 2, False), ([6, 0, 1, 1, 0], ULID[:-1]+"Z", False),
            ([6, 0, 1, 1, 2], ULID, False), ([6, 0, 1, 1, 3], old, False),
            ([6, 0, 1, 1], None, False), ([6, 0, 0], 9, False)):
        yield 199, [*raw, encode(change(frame, path, value)), lookup], [a, b, accepted]
    for i, bad in enumerate((b"ds2", raw[3], b"build", raw[1])):
        args = change(raw, [i], bad)
        yield 199, [*args, encode(frame), lookup], [
            prefix("ext-op")+b"".join(args), prefix("ext-op")+encode([1, *(s.decode() for s in args)]), False]
    yield 199, [*raw, encode(frame), []], [a, b, False]


if __name__ == "__main__":
    from blake3 import blake3

    (_, a, b, _, _), pairs = known_answers()
    require(a != b, "Reassess the external operation encodings")
    for value, reference in pairs:
        require(blake3(value).digest() == reference, "External operation test mismatch")
        print(f"PASS {len(value)} B, {reference.hex()}")
