"""sharded WIRE-PACK-01 content size and window fields.

Frame header semantics follow RFC 8878 sections 3.1.1.1.1 to 3.1.1.1.4.
https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.4
The ordinary suite uses synthetic headers and one real compressed Tree.
Running this module directly also exercises a reference codec.
"""
from .pack_vectors import DIRECTORY
from .wire import encode, require

MAGIC = bytes.fromhex("28b52ffd")
TREE = bytes.fromhex(
    "28b52ffd2058f5010064038401f4f48182676d61696e2e727382008558202d1ebfa706"
    "ba230165250f744796a92accba5e1b6fa357983b65319da33f8e93f4f40d0100531c0505")
LIMITS = (0, 52428800, 1048576, 262144, 4194304, 65536, 52428800)


def cases():
    yield 150, [1, 88, TREE], [0, True, 88, 88, 0, False, 6, True, False]
    for desc in range(256):
        flag, single = desc >> 6, bool(desc & 32)
        width = (int(single), 2, 4, 8)[flag]
        did_len = (0, 1, 2, 4)[desc & 3]
        did = b"\x80"*did_len
        body = (b"" if single else b"\x68")+did+b"\x01"*width
        n = int.from_bytes(b"\x01"*width, "little") + 256*(flag == 1)
        raw = MAGIC+bytes([desc])+body+b"\x01\0\0"
        reply = None
        if width and not desc & 8:
            window = n if single else 8388608
            ok = window <= 8388608 and n <= LIMITS[1]
            reply = [flag, single, n, window, int.from_bytes(did, "little"), bool(desc & 4),
                     len(raw)-3, ok, ok and flag == 1]
        yield 150, [1, n, raw], reply
        yield 150, [1, n, raw[:-1]], None
    for kind in range(1, 7):
        for n in (0, 64, 65, 88, 255, 256, 65791, 65792, 8388608, 8388609, LIMITS[kind], LIMITS[kind]+1):
            for flag in range(4):
                if (flag == 0 and n > 255) or (flag == 1 and not 256 <= n <= 65791):
                    continue
                single = flag < 2
                fcs = (n-256*(flag == 1)).to_bytes(1 << flag, "little")
                h = MAGIC+bytes([flag << 6 | single << 5])+(b"" if single else b"\x68")+fcs
                ok = n <= LIMITS[kind] and kind != 5
                values = [flag, single, n, n if single else 8388608, 0, False, len(h)]
                for expected in (n, n+1):
                    good = ok and expected == n
                    yield 150, [kind, expected, h+b"\x01\0\0"], [*values, good, good and flag == 1]
    for window in range(256):
        hdr = MAGIC+bytes([64, window])+b"\x00\x00\x01\x00\x00"
        w = (8 + (window & 7)) << (7+(window >> 3))
        ok = w <= 8388608
        yield 150, [1, 256, hdr], [1, False, 256, w, 0, False, 8, ok, ok]


def reference():
    import zstandard as zstd

    decoder = zstd.ZstdDecompressor()
    require(decoder.decompress(TREE) == encode(DIRECTORY), "Not the published Tree")
    encoder = zstd.ZstdCompressor(level=3, write_content_size=True)
    for n in (64, 65, 88, 255, 256, 65791, 65792, 8388608, 8388609, 52428800):
        data = b"a"*n
        encoded = encoder.compress(data)
        params = zstd.get_frame_parameters(encoded)
        require(params.content_size == n and params.window_size <= 8388608, "Unexpected header")
        require(decoder.decompress(encoded) == data, "Decompression failed")
        require(((encoded[4] >> 6) == 1) == (256 <= n <= 65791), "Unexpected flag")
    print("PASS zstd Tree and ten reference frames across all size boundaries")


if __name__ == "__main__":
    reference()
