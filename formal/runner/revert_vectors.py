"""Independent exact inverse, historical availability and erasure probes."""

from itertools import product


def availability():
    # Tag 20 must name this member after the retraction. A valid late
    # erasure never excuses a second missing or previously erased input.
    for cut in (0, 20, 2**63 - 5):
        live = ([], False, True)
        gone = ([cut + 1], True, False)
        choices = [
            live, gone, ([cut], True, False), ([], True, False),
            ([], False, False), ([cut + 1], True, True),
            ([cut + 1], False, False),
        ]
        if cut:
            choices.extend((([cut - 1], True, False), ([cut - 1, cut + 1], True, False)))
        for entries in product(choices, repeat=4):
            expected = None
            if all(x in (live, gone) for x in entries):
                expected = gone in entries
            yield 400, [cut, entries], expected


def samples():
    """Changed lines have unique unchanged separators between them.

    Thus each position has a context-free answer. One conflicting
    position prevents a clean inverse of the entire file.
    """
    for ending in (b"\n", b"\r\n"):
        def text(values):
            return ending.join(
                row for i, v in enumerate(values)
                for row in (f"line {i} version {v}".encode(), f"marker {i}".encode())
            ) + ending

        bad = text([0, 0, 0])
        for before, tip in product(product(range(3), repeat=3), repeat=2):
            pred = [a if b == 0 or a == b else b if a == 0 else None
                    for a, b in zip(before, tip, strict=True)]
            clean = None if None in pred else text(pred)
            old, new = text(before), text(tip)
            # Replacing a whole file with pre_bad is valid precisely
            # when the inverse really did return those bytes.
            yield bad, old, new, clean, (old, new, bad, clean or b"", old + ending)

        head = b"front" + ending
        tail = b"back" + ending
        middle = ending + b"gap" + ending
        def file(first, last):
            return head + first + middle + last + ending + tail
        prior = file(b"left", b"back")
        original = file(b"bad", b"back")
        tip = file(b"bad", b"R")
        merged = file(b"left", b"R")
        yield original, prior, tip, merged, (prior, merged, original, tip)
        yield original, prior, file(b"right", b"R"), None, (merged, prior)
    for old in (b"a\0", b"pre\n"):
        yield b"bad", old, b"tip\0", None, (old, b"bad", b"tip\0", b"")
    # Equality shortcuts precede binary classification.
    yield b"\0", b"\0", b"tip", b"tip", (b"tip", b"\0")
    yield b"bad", b"before\0", b"bad", b"before\0", (b"bad", b"before\0")


def merge_paths():
    """Operation 406. The inputs separate Tree entries from readable bytes."""
    from hashlib import sha384
    from .wire import encode

    def regular(raw, *, mode=False, chunked=False):
        d = [2, sha384(raw).digest()]
        key = [2, sha384(b"manifest" + raw).digest()] if chunked else d
        return [encode([0, [d, key, chunked, mode, len(raw)]]), raw]

    def rows(values, clean):
        entries = [m for m, _ in values]
        distinct = len(set(entries)) == 3
        for keep in product((False, True), repeat=3):
            args = [[m, raw if ok else None] for (m, raw), ok in zip(values, keep, strict=True)]
            # The exact merge matters only if all three entries diverge,
            # are regular with the same mode and have their complete data.
            yield 406, args, distinct and not (clean and all(keep))

    # Competing replacements of a single line or a deletion of that line.
    # Structural conflicts and one-sided changes use the same path predicate.
    alternatives = (
        [None, None], [encode([1, b"target"]), None],
        regular(b""), regular(b"x\n"), regular(b"y\n"), regular(b"z\n"),
        regular(b"x\n", mode=True), regular(b"z" * 262145, chunked=True)[:1] + [None],
    )
    for values in product(alternatives, repeat=3):
        yield from rows(values, False)
    for b, a, t, expected, _ in samples():
        yield from rows([regular(v) for v in (b, a, t)], expected is not None)

    # A clean line merge must still fail with a mode mismatch or a
    # ChunkManifest. Supply readable bytes deliberately in this layer
    # to show that the immutable flags alone force refusal.
    clean = [b"a\ngap\nb\n", b"A\ngap\nb\n", b"a\ngap\nB\n"]
    for i, kwargs in product(range(3), ({"mode": True}, {"chunked": True})):
        values = [regular(v, **(kwargs if j == i else {})) for j, v in enumerate(clean)]
        yield from rows(values, False)


def cases():
    yield from merge_paths()
    yield from availability()
    for bad, before, tip, exact, candidates in samples():
        for out in candidates:
            yield 401, [bad, before, tip, out], out == exact


def compare(ns):
    """Match the pinned clean-merge function, including exact byte output."""
    decide = ns["diff3_merge_nonoverlapping"]
    for bad, before, tip, expected, _ in samples():
        actual = decide(bad, before, tip)
        if actual != expected:
            raise RuntimeError(
                f"Reference inverse {bad!r} {before!r} {tip!r}: {actual!r} != {expected!r}"
            )
