"""Direct Git import into the three native submodule codecs and conflict terms."""
from itertools import product


def cases():
    names = (
        ([], True, True),
        ([b"README", b"Readme"], True, False),
        ([b"README", b"Readme.txt"], True, True),
        (["e\u0301".encode()], True, False),
        (["é".encode()], True, True),
        (["Σ".encode(), "ς".encode()], True, False),
        ([b"x"*255], True, True),
        ([b"x"*256], True, False),
        ([b"\xff"], False, False),
    )
    for ((entries, source, paths), size, parents, mode) in product(
            names, (20, 32), (16, 17), (100644, 100755, 120000, 40000, 160000, 100664)):
        modes = [mode]*len(entries)
        yield 200, [entries, modes, b"x"*size, parents], [
            source and 100664 not in modes, paths, True, parents <= 16, *([size == 20]*4)]
