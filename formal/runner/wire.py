"""Independent deterministic fixtures for active and historical profiles.

Only the test runner uses this module. The typed record decisions are in Lean.
"""

from dataclasses import dataclass


def require(condition, code):
    if not condition:
        raise ValueError(code)


def lead(kind, n):
    tag = kind << 5
    if n < 24:
        return bytes([tag + n])
    for i, size in enumerate((1, 2, 4, 8)):
        if n < 1 << (size * 8):
            return bytes([tag + 24 + i]) + n.to_bytes(size, "big")
    raise ValueError("Exceeded the oracle integer width")


@dataclass(frozen=True)
class Map:
    # Preserve ordering, arbitrary key types and distinctions such as false vs 0.
    items: tuple


def encode(value):
    """Emit minimal fixtures, including out-of-profile values for rejection tests."""
    if value is None:
        return b"\xf6"
    if type(value) is bool:
        return b"\xf5" if value else b"\xf4"
    if type(value) is int:
        return lead(0, value) if value >= 0 else lead(1, -1 - value)
    if type(value) is bytes:
        return lead(2, len(value)) + value
    if type(value) is str:
        data = value.encode("utf-8")
        return lead(3, len(data)) + data
    if isinstance(value, (tuple, list)):
        return lead(4, len(value)) + b"".join(map(encode, value))
    if isinstance(value, (dict, Map)):
        pairs = value.items() if isinstance(value, dict) else value.items
        entries = sorted((encode(k), encode(v)) for k, v in pairs)
        return lead(5, len(entries)) + b"".join(k + v for k, v in entries)
    raise TypeError(value)


def decode(raw, *, depth_limit=16, array_limit=65536, byte_limit=16777216):
    pos = 0

    def take(n):
        nonlocal pos
        require(n <= len(raw) - pos, "ERR_TRUNCATED")
        pos += n
        return raw[pos - n : pos]

    def read(depth):
        require(depth <= depth_limit, "ERR_NESTING")
        token = take(1)[0]
        if token in (244, 245, 246):
            return (False, True, None)[token - 244]
        major, info = divmod(token, 32)
        require(major in (0, 2, 3, 4, 5) and info <= 27, "ERR_NON_CANONICAL_CBOR")
        if info < 24:
            n = info
        else:
            width = (1, 2, 4, 8)[info - 24]
            n = int.from_bytes(take(width), "big")
            require(n >= (24, 256, 65536, 1 << 32)[info - 24], "ERR_NON_CANONICAL_CBOR")
        if major == 0:
            return n
        require(
            n <= (byte_limit if major == 2 else array_limit if major == 4 else 65536),
            "ERR_SIZE",
        )
        if major == 2:
            return take(n)
        if major == 3:
            try:
                return take(n).decode("utf-8", "strict")
            except UnicodeError as err:
                raise ValueError("ERR_UTF8") from err
        if major == 4:
            return [read(depth + 1) for _ in range(n)]
        pairs = []
        previous = b""
        for _ in range(n):
            start = pos
            key = read(depth + 1)
            key_bytes = raw[start:pos]
            require(key_bytes > previous, "ERR_MAP_KEY_ORDER")
            previous = key_bytes
            pairs.append((key, read(depth + 1)))
        return Map(tuple(pairs))

    value = read(1)
    require(pos == len(raw), "ERR_TRAILING_BYTES")
    require(encode(value) == raw, "ERR_NON_CANONICAL_CBOR")
    return value


def rejects(fn, raw, expected):
    try:
        fn(raw)
    except ValueError as err:
        require(str(err) == expected, f"Expected {expected}, found {err}")
        return
    raise ValueError(f"{expected} was not rejected")
