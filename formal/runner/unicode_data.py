"""Reproduce the finite tables used by the Unicode 17 RepoPath instance.

Run with a Python linked to UCD 17.0.0. No external files or locale rules
are involved. Emit decimal scalar values to keep the Lean module independent
of a machine's Unicode tables. Use --check to compare with the reviewed data.
"""

from functools import cache
from pathlib import Path
import sys
import textwrap
import unicodedata as u

SOURCE = Path(__file__).resolve().parents[1] / "specs/changes/Unicode17.lean"
VERSION = "17.0.0"


def simple(char):
    # Three simple (S) mappings cannot be recovered from a full fold or
    # a one-code-point lowercase mapping in this UCD. No Turkic tailoring.
    code = ord(char)
    special = {0x1FD3: 0x0390, 0x1FE3: 0x03B0, 0xFB05: 0xFB06}
    if code in special:
        return chr(special[code])
    fold = char.casefold()
    if len(fold) == 1:
        return fold
    lower = char.lower()
    return lower if len(lower) == 1 else char


def tables():
    if u.unidata_version != VERSION:
        raise RuntimeError(
            f"Generating data needs UCD {VERSION}, found {u.unidata_version}"
        )
    classes, expanded, joined, folded = {}, {}, {}, {}
    for value in range(0x110000):
        s = chr(value)
        if u.category(s) in {"Cn", "Cs"}:
            continue
        if degree := u.combining(s):
            classes[value] = [degree]
        if simple(s) != s:
            folded[value] = [ord(simple(s))]
        # Precomposed Hangul syllables are handled arithmetically.
        if 0xAC00 <= value < 0xAC00 + 11172:
            continue
        nfd = u.normalize("NFD", s)
        if s != nfd:
            expanded[value] = list(map(ord, nfd))
        desc = u.decomposition(s)
        if desc and not desc.startswith("<"):
            codes = [int(x, 16) for x in desc.split()]
            if len(codes) == 2 and u.normalize("NFC", "".join(map(chr, codes))) == s:
                key = codes[0] * 0x110000 + codes[1]
                if key in joined:
                    raise RuntimeError(f"Ambiguous composition at {codes}")
                joined[key] = [value]
    return {
        "classes": classes,
        "expanded": expanded,
        "joined": joined,
        "folded": folded,
    }


def render():
    text = ""
    for name, table in tables().items():
        text += f'\ndef {name} := table "'
        rows = [".".join(map(str, (n, *v))) for n, v in sorted(table.items())]
        text += textwrap.fill(" ".join(rows), width=96)
        text += '"\n'
    return text


@cache
def pinned():
    """Read the reviewed finite instance, including on an older Python."""
    source = SOURCE.read_text(encoding="utf-8").split("-- UCD records", 1)[1]

    def rows(name):
        block = source.split(f'def {name} := table "', 1)[1].split('"', 1)[0]
        return [tuple(map(int, item.split("."))) for item in block.split()]

    return (
        dict(rows("classes")),
        {r[0]: r[1:] for r in rows("expanded")},
        dict(rows("joined")),
        dict(rows("folded")),
    )


def simple17(char):
    return chr(pinned()[3].get(ord(char), ord(char)))


def normalized17(text):
    """Canonical-order decomposition and blocked composition, including Hangul."""
    if text.isascii():
        return True
    ccc, expanded, joined, _ = pinned()

    def parts():
        for c in map(ord, text):
            i = c - 0xAC00
            if 0 <= i < 11172:
                yield 0x1100 + i // 588
                yield 0x1161 + i // 28 % 21
                if i % 28:
                    yield 0x11A7 + i % 28
            else:
                yield from expanded.get(c, (c,))

    def ordered():
        marks = []
        for c in parts():
            if c in ccc:
                marks.append(c)
            else:
                yield from sorted(marks, key=ccc.get)
                marks.clear()
                yield c
        yield from sorted(marks, key=ccc.get)

    out, start, last = [], None, 0
    for c in ordered():
        level = ccc.get(c, 0)
        if start is not None and (last == 0 or last < level):
            a = out[start]
            if 0x1100 <= a < 0x1113 and 0x1161 <= c < 0x1176:
                fused = 0xAC00 + (a - 0x1100) * 588 + (c - 0x1161) * 28
            elif 0xAC00 <= a <= 0xD7A3 and (a - 0xAC00) % 28 == 0 and 0x11A7 < c <= 0x11C2:
                fused = a + c - 0x11A7
            else:
                fused = joined.get(a * 0x110000 + c)
            if fused is not None:
                out[start] = fused
                continue
        if not level:
            start = len(out)
        last = level
        out.append(c)
    return list(map(ord, text)) == out


def check(script=None):
    text = (
        SOURCE.read_text(encoding="utf-8")
        .split("-- UCD records\n")[1]
        .split("-- End UCD")[0]
    )
    if text != render():
        raise SystemExit("Unicode table mismatch")
    if script is None:
        return
    # Match the checked-in table literally, including identity mappings
    # outside assigned Unicode scalar values. Load only the pinned verifier.
    import hashlib
    import runpy
    import tomllib

    pin = tomllib.loads(Path(__file__).with_name("review.toml").read_text("utf-8"))[
        "vectors_sha256"
    ]
    if hashlib.sha256(script.read_bytes()).hexdigest() != pin:
        raise SystemExit("Unreviewed generator")
    ns = runpy.run_path(str(script))
    word, nfc = ns["simple_casefold_u17"], ns["is_nfc_u17"]
    ccc, expanded, joined, mapping = pinned()
    for name, known in zip(
        ("_U17_CCC", "_U17_EXP", "_U17_JOIN", "_U17_FOLD"), pinned(), strict=True
    ):
        if ns[name] != known:
            raise SystemExit(f"Unicode data mismatch for {name}")

    def agree(s):
        expected = u.normalize("NFC", s) == s
        if nfc(s) != expected or normalized17(s) != expected:
            raise SystemExit(f"NFC disagreement at {ascii(s)}")

    for code in range(0x110000):
        c = chr(code)
        if word(c) != chr(mapping.get(code, code)):
            raise SystemExit(f"Simple case-fold disagreement at U+{code:04X}")
        agree(c)
    for row in expanded.values():
        agree("".join(map(chr, row)))
    for k in joined:
        agree("".join(map(chr, divmod(k, 0x110000))))
    for code in ccc:
        agree("a\u0301" + chr(code) + "\u0323")
    for code in range(0xAC00, 0xD7A4):
        agree(u.normalize("NFD", chr(code)))
    if word("ss") == word("ß"):
        raise SystemExit("Full fold used in place of simple fold")


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        check()
        print(f"PASS all UCD {VERSION} scalar tables")
    elif len(sys.argv) == 3 and sys.argv[1] == "--check-vectors":
        check(Path(sys.argv[2]))
        print("PASS 1114112 simple folds and NFC decisions plus UCD 17.0.0 tables and composition probes")
    elif not sys.argv[1:]:
        print(render(), end="")
    else:
        raise SystemExit(
            "Use --check, --check-vectors SCRIPT, or redirect stdout to a file"
        )
