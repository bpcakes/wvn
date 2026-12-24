"""Independent byte cases for PS-MUT-LAND-01.

There is no normalizing Unicode decode on the merge path. In the
Markdown cases use Python's line and whitespace definitions, with a
round trip for undecodable bytes. The Lean oracle scans raw bytes.
"""

from bisect import bisect_left
from collections import Counter, deque
from itertools import product
from runpy import run_path


def blocks(blob):
    current = []
    fence = None
    for line in blob.decode("utf8", "surrogateescape").splitlines(True):
        start = line.lstrip(" \t")
        raw = line.encode("utf8", "surrogateescape")
        if fence is not None:
            current.append(raw)
            close = start.rstrip("\r\n \t")
            if close.startswith(fence) and not close.strip(fence[0]):
                yield b"".join(current)
                current = []
                fence = None
        elif start.startswith(("\x60\x60\x60", "~~~")):
            current.append(raw)
            fence = start[: len(start) - len(start.lstrip(start[0]))]
        elif b"include_bytes!" in raw or b"include_str!" in raw:
            yield raw
    if current:
        yield b"".join(current)


def markdown():
    starts = ("```", "~~~")
    for start, lead, eol, end in product(
        starts,
        ("", " ", "\t\u00a0", "\x1f", "\u1680", "\u2007", "\u202f", "\u205f", "\u3000"),
        (
            "\n",
            "\r",
            "\r\n",
            "\v",
            "\f",
            "\x1c",
            "\x1d",
            "\x1e",
            "\x85",
            "\u2028",
            "\u2029",
        ),
        ("", "```", "~~~"),
    ):
        raw = (f"read{eol}{lead}{start}py{eol}x{eol}{lead}{end}{eol}ok").encode()
        yield 353, [raw], list(blocks(raw))

    simple = b"```t\nx\n```\n"
    for line in (
        simple,
        b"~~~\n\x80\x00\xff\n~~~",
        b"xx include_str!(file)\n",
        b"  include_bytes!(t)\r\n",
        b"```\nunterminated",
    ):
        for blob in (
            b"",
            line,
            line + line,
            b"text\n" + line,
            b"last\n" + line + b"more",
        ):
            yield 353, [blob], list(blocks(blob))
        for right in (
            b"",
            line,
            b"p\n" + line,
            line + b"X",
            b"X" + line,
            line.replace(b"x", b"y"),
        ):
            yield (
                353,
                [b"sub/README.md", False, line, right],
                list(blocks(line)) == list(blocks(right)),
            )

    for prefix, mid in product(
        ("", "d/", "guide/help/"),
        (
            "AGENTS.md",
            "CLAUDE.md",
            "GEMINI.md",
            "SKILL.md",
            ".claude/x.md",
            ".codex/x.md",
            ".agents/new/doc.md",
            ".github/actions.md",
            ".wvn/t.md",
            "tests/sub/file.md",
            "__tests__/main.md",
            "abc.test.md",
            "note.rs",
        ),
    ):
        yield 353, [(prefix + mid).encode(), False, b"", b"a"], False
    yield 353, [b"driver.md", True, b"a", b"b"], False


def linebreaks(value):
    parts = value.split(b"\n")
    return [s + b"\n" for s in parts[:-1]] + ([parts[-1]] if parts[-1] else [])


def myers(a, b):
    # A diagonal stores a persistent chain of matches. The left move
    # wins when the predecessor x coordinates are equal.
    previous = {1: (0, ())}
    n, m = len(a), len(b)
    if not n or not m:
        return []
    for depth in range(n + m + 1):
        level = {}
        for k in range(-depth, depth + 1, 2):
            left = previous.get(k - 1)
            upper = previous.get(k + 1)
            if upper is None or left and left[0] >= upper[0]:
                x, chain = left
                x += 1
            else:
                x, chain = upper
            y = x - k
            while x < n and y < m and a[x] == b[y]:
                chain = (x, y, chain)
                x += 1
                y += 1
            if x >= n and y >= m:
                out = []
                while chain:
                    x, y, chain = chain
                    out.append((x, y))
                return out[::-1]
            level[k] = (x, chain)
        previous = level
    raise AssertionError("exhausted Myers grid")


def patience(a, b):
    if len(a) + len(b) <= 128:
        return []
    ca, cb = Counter(a), Counter(b)
    columns = {s: j for j, s in enumerate(b) if cb[s] == ca[s] == 1}
    ends = []
    paths = []
    for i, line in enumerate(a):
        if line not in columns:
            continue
        j = columns[line]
        k = bisect_left(ends, j)
        path = (paths[k - 1] if k else []) + [(i, j)]
        paths[k : k + 1] = [path]
        ends[k : k + 1] = [j]
    return paths[-1] if ends else []


def matching(a, b, fallback=myers):
    p = 0
    while p < min(len(a), len(b)) and a[p] == b[p]:
        yield p, p
        p += 1
    u, v = len(a), len(b)
    while p < min(u, v) and a[u - 1] == b[v - 1]:
        u -= 1
        v -= 1
    if u > p and v > p:
        anchors = patience(a[p:u], b[p:v])
        if anchors:
            x = y = p
            for i, j in anchors:
                yield from (
                    (x + left, y + right)
                    for left, right in matching(a[x : p + i], b[y : p + j], fallback)
                )
                yield p + i, p + j
                x, y = p + i + 1, p + j + 1
            yield from (
                (x + left, y + right)
                for left, right in matching(a[x:u], b[y:v], fallback)
            )
        else:
            yield from (
                (p + left, p + right) for left, right in fallback(a[p:u], b[p:v])
            )
    yield from zip(range(u, len(a)), range(v, len(b)), strict=True)


def canonical(a, b):
    x = y = 0
    gaps = deque()
    for i, j in (*matching(a, b), (len(a), len(b))):
        if (x, y) != (i, j):
            gaps.append((x, i, y, j))
        x, y = i + 1, j + 1
    while gaps:
        start, end, x, y = gaps.popleft()
        while True:
            if gaps and (end, y) == (gaps[0][0], gaps[0][2]):
                _, end, _, y = gaps.popleft()
            elif (
                end < len(a)
                and y < len(b)
                and (start == end or a[start] == a[end])
                and (x == y or b[x] == b[y])
            ):
                start, end, x, y = start + 1, end + 1, x + 1, y + 1
            else:
                yield start, end, x, y
                break


def sequence(base, approved, onto):
    if base == approved:
        return onto
    if approved == onto or base == onto:
        return approved
    if any(b"\0" in raw for raw in (base, approved, onto)):
        return None
    lines = linebreaks(base)
    changes = []
    for tag, raw in enumerate((approved, onto)):
        side = linebreaks(raw)
        for i, j, x, y in canonical(lines, side):
            changes.append((i, j, tag, side[x:y]))
    changes.sort(key=lambda t: t[0])
    groups = []
    for start, stop, tag, text in changes:
        if not groups or groups[-1][1] < start:
            groups.append([start, stop, [], []])
        row = groups[-1]
        row[1] = max(row[1], stop)
        row[tag + 2].append((start, stop, text))

    def apply(start, stop, edits):
        cursor = start
        for lo, hi, text in edits:
            yield from lines[cursor:lo]
            yield from text
            cursor = hi
        yield from lines[cursor:stop]

    out = []
    cursor = 0
    for start, stop, left, right in groups:
        projections = {tuple(apply(start, stop, es)) for es in (left, right) if es}
        if len(projections) != 1:
            return None
        out.extend(lines[cursor:start])
        out.extend(projections.pop())
        cursor = stop
    return b"".join(out + lines[cursor:])


def swap_blocks():
    """The swapped blocks have two equal-length increasing subsequences."""
    head, tail = ([f"{label} {i}\n" for i in range(70)] for label in ("head", "tail"))

    def document(first, second, *, changed=None, moved=False):
        def block(name):
            return [
                f"block {name} {n}"
                + (" EDITED" if n == 2 and name == changed else "")
                + "\n"
                for n in (1, 2, 3)
            ]

        start = head if not moved else ["head 0 left\n", *head[1:]]
        end = tail if not moved else [*tail[:-1], "tail 69 left\n"]
        return "".join(start + block(first) + block(second) + end).encode()

    return (
        document("A", "B"),
        document("B", "A", moved=True),
        document("A", "B", changed="A"),
        document("A", "B", changed="B"),
        document("B", "A", moved=True, changed="B"),
    )


def merges():
    base, left, moving, stable, merged = swap_blocks()
    for right, out in ((moving, None), (stable, merged)):
        assert sequence(base, left, right) == out
        yield 354, [base, left, right], out
    for side in range(3):
        data = [b"a\nb\nc\n", b"x\nb\nc\n", b"a\nb\ny\n"]
        data[side] += b"\x00"
        yield 354, data, None
        for other in range(3):
            if side != other:
                shortcut = data.copy()
                shortcut[other] = shortcut[side]
                yield 354, shortcut, sequence(*shortcut)
    sample = [
        b"".join(ls) for n in range(4) for ls in product((b"x\n", b"y\n"), repeat=n)
    ]
    for args in product(sample, repeat=3):
        yield 354, list(args), sequence(*args)
    for replacement in (b"new\n", b"\x00\xff\r\n", b"x", b"x\nx\n", b"", b"\r", b"\n"):
        for middle in (b"", b"between\n", b"\n\n", "α\nβ\n".encode(), b"x\ry\n"):
            args = [
                b"old\n" + middle + b"tail",
                replacement + middle + b"tail",
                b"old\n" + middle + b"end",
            ]
            yield 354, args, sequence(*args)
            args[1], args[2] = args[2], args[1]
            yield 354, args, sequence(*args)
    args = [
        b"old\n" + b"same\n" * 201 + b"z",
        b"new\n" + b"same\n" * 201 + b"z",
        b"old\n" + b"same\n" * 201 + b"y",
    ]
    yield 354, args, b"new\n" + b"same\n" * 201 + b"y"


def repeated():
    base = b"a\nb\na\na\na\n"
    left = b"a\nb\na\na\n"
    right = b"a\nb\ny\na\na\n"
    result = b"a\nb\ny\na\n"
    for first, second in ((left, right), (right, left)):
        assert sequence(base, first, second) == result
        yield 354, [base, first, second], result
    for width in (63, 64, 65, 66, 79, 128, 172):
        # The two changed endpoints prevent stripping. Cross the 128-line
        # threshold on both sides, with and without usable unique anchors.
        for mode in range(3):
            values = [
                b"r\n" if mode == 0 or mode == 1 and i % 4 else f"line {i}\n".encode()
                for i in range(width)
            ]
            other = values.copy()
            other[0], other[-1] = b"first\n", b"last\n"
            other[11:29] = reversed(other[11:29])
            main = values.copy()
            main[39] = b"new\n"
            a, b, c = map(b"".join, (values, other, main))
            for first, second in ((b, c), (c, b)):
                yield 354, [a, first, second], sequence(a, first, second)
            yield alignment(a, b)
            yield alignment(b, a)
    # A rectangle with no common line and no patience anchor.
    yield alignment(b"a\n" * 128, b"b\n" * 128)
    small = [
        b"".join(xs) for n in range(5) for xs in product((b"a\n", b"b\n"), repeat=n)
    ]
    for x, y in product(small, repeat=2):
        yield alignment(x, y)
    # Longer ambiguous runs, a final non-LF line, and competing anchors.
    # This fixed recurrence is independent of changes to Python's RNG.
    seed = 1234567
    for case in range(144):
        files = []
        for _ in range(3):
            seq = []
            for _ in range(7 + case % 14):
                seed = 48271 * seed % 2147483647
                seq.append((b"a\n", b"b\n", b"c\n", b"\r\n", b"\xff\n")[seed % 5])
            files.append(b"".join(seq) + (b"tail" if case % 2 else b""))
        yield alignment(*files[:2])
        yield 354, files, sequence(*files)


def alignment(a, b):
    x, y = linebreaks(a), linebreaks(b)
    ps = list(matching(x, y))
    hs = list(canonical(x, y))
    assert all(x[i] == y[j] for i, j in ps)
    assert all(i < u and j < v for (i, j), (u, v) in zip(ps, ps[1:]))
    extended = []
    p = 0
    for i, j, s, t in hs:
        assert p <= i <= j <= len(x) and 0 <= s <= t <= len(y)
        extended.extend(x[p:i] + y[s:t])
        p = j
    assert extended + x[p:] == y
    return 364, [a, b], [[list(p) for p in ps], [list(h) for h in hs]]


STEMS = ("agents", "claude", "gemini", "skill", "copilot", "cursor")
WILDCARDS = {f"docs/{s.upper()}tips.md" for s in STEMS}


def policy_controls():
    for path in (".md", "docs/.MD", "agents.md/notes.md", "CLAUDE.md/sub/readme.md"):
        yield 353, [path.encode(), False, b"", b"x"], False
    for stem in STEMS:
        yield 353, [f"doc/{stem.upper()}-rules.Md/sub/ok.md".encode(), False, b"", b"x"], False
        # Only a folded segment matching the full exclusion is reserved.
        yield 353, [f"doc/{stem}.md.in/sub/ok.md".encode(), False, b"", b"x"], True
    for path in sorted(WILDCARDS):
        yield 353, [path.encode(), False, b"", b"x"], False
    for ext in (".md", "-tips.md", "_tips.MD", ".tips.md"):
        for stem in STEMS:
            yield 353, [(stem + ext).encode(), False, b"", b"x"], False
    for path in ("docs/all.md", "README.md", "docs/frontmatter.md"):
        yield 353, [path.encode(), False, b"", b"x"], True
    for marker in (b"\x60", b"~"):
        for size in (3, 4, 7):
            for end in (size - 1, size, size + 1):
                for tail in (b"", b" language", b"\t "):
                    body = (
                        b"   "
                        + marker * size
                        + b"txt\none\n\t"
                        + marker * end
                        + tail
                        + b"\ntwo\n"
                    )
                    yield 353, [body], list(blocks(body))
                    yield (
                        353,
                        [b"docs/a.md", False, body, body.replace(b"two", b"TWO")],
                        end >= size and not tail.strip(),
                    )


def metered(left, right):
    a, b = map(linebreaks, (left, right))
    spent = 0

    def counted(x, y):
        nonlocal spent
        pairs = myers(x, y)
        distance = len(x) + len(y) - 2 * len(pairs)
        prior = {1: 0}
        for d in range(distance + 1):
            level = {}
            for k in range(-d, d + 1, 2):
                i = max(prior.get(k - 1, -1) + 1, prior.get(k + 1, -1))
                j = i - k
                spent += 1
                while i < len(x) and j < len(y) and x[i] == y[j]:
                    spent += 1
                    i += 1
                    j += 1
                level[k] = i
            prior = level
        return pairs

    expected = [list(x) for x in matching(a, b, counted)]
    return spent, expected


def budgeted():
    """Charge the full final frontier, even after its first completed path.

    Use the original first-finish oracle for matched pairs. Compute work
    independently with only the furthest x per diagonal and the rectangle
    coordinates. Share the charges across recursive Patience partitions.
    """
    for op, args, _ in repeated():
        if op != 364:
            continue
        spent, expected = metered(*args)
        yield 374, [*args, spent], [0, expected]
        yield 374, [*args, spent + 9], [9, expected]
        if spent:
            yield 374, [*args, spent - 1], None
    # More than 33 million frontier positions before the final level.
    # A small deterministic bound should stop early, without a result.
    yield 374, [b"A\n" * 4096, b"B\n" * 4096, 65536], None

    # Spend one allowance across both sides. Conflict takes precedence
    # over returning bytes, including when spare work units remain.
    from itertools import chain

    for op, args, result in chain(merges(), repeated()):
        if op != 354:
            continue
        base, left, right = args
        if left == right or base in (left, right):
            spent = 0
        else:
            spent = metered(base, left)[0] + metered(base, right)[0]
        if result is None:
            yield 374, [*args, spent + 9], None
        else:
            yield 374, [*args, spent], [0, result]
            yield 374, [*args, spent + 9], [9, result]
            if spent:
                yield 374, [*args, spent - 1], None
    # Consensus is a fast path even with zero work units.
    base = b"A\n" * 4096
    other = b"B\n" * 4096
    yield 374, [base, other, other, 0], [0, other]
    yield 374, [base, other, b"C\n" * 4096, 65536], None


def nested(levels, mark, extra=0):
    """Only line k is unique at level k. Its removal exposes k+1."""
    parts = [mark + b"\n"] * extra
    for k in range(levels):
        parts.extend((mark + b"\n", f"{k+1}\n{k}\n".encode()))
    parts.append(f"{levels}\n".encode())
    parts.extend(mark + f"{k % 3}\n".encode() for k in range(130))
    return b"".join(parts) + b"keep 1\nkeep 2\n"


def nested_cost(levels, extra=0):
    """Exact (Myers, Patience) work for p against q with extra q lines."""
    # The left gap before each anchor strips the shared k+1 suffix.
    # Its edit distance is two, except in the first padded gap.
    # The final disjoint 130 by 130 gap has distance 260 and no anchors.
    def frontier(d):
        return (d + 1) * (d + 2) // 2

    myers = frontier(2 + extra) + (levels - 1) * frontier(2) + frontier(260)
    scans = sum(6 * k + 262 for k in range(1, levels + 1)) + extra + 260
    return myers, scans


MYERS = 262_144
PATIENCE = 1_048_576


def patience_cases():
    """Meter only stripped nonempty rectangles above the 128-line threshold."""
    for levels in (500, 1000):
        base, left = nested(levels, b"p"), nested(levels, b"q")
        args = [base, left, base + b"right\n"]
        work, scans = nested_cost(levels)
        assert work < MYERS and (scans <= PATIENCE) == (levels == 500)
        merged = left + b"right\n" if levels == 500 else None
        yield 354, args, merged
        yield 374, [*args, MYERS], [MYERS - work, merged] if merged else None
        # The three-argument alignment form uses the same fixed Patience cap.
        pairs = [[3*k + i, 3*k + i] for k in range(levels) for i in (1, 2)]
        pairs.extend([[i, i] for i in (3*levels, 3*levels + 131, 3*levels + 132)])
        yield 374, [base, left, MYERS], [MYERS - work, pairs] if merged else None

    # Disjoint edits. Each side fits independently. Padding only the
    # first left gap gives exactly cap-1, cap, cap+1 combined visits.
    a, b = nested(398, b"p"), nested(353, b"p")
    y = nested(353, b"q")
    for extra in (1, 2, 3):
        x = nested(398, b"q", extra)
        m1, p1 = nested_cost(398, extra)
        m2, p2 = nested_cost(353)
        assert p1 + p2 == PATIENCE + extra - 2
        work = m1 + m2
        args = [a + b, x + b, a + y]
        merged = x + y if extra <= 2 else None
        yield 354, args, merged
        yield 374, [*args, MYERS], [MYERS - work, merged] if merged else None
        if extra == 2:
            yield 374, [*args, work], [0, merged]
            yield 374, [*args, work - 1], None
        if extra == 3:
            yield 374, [args[0], args[2], args[1], MYERS * 2], None

    # One unique separator introduces sibling partitions. The parent
    # scan plus both subtrees overrun the cap within the first alignment.
    gap = b"separator\n"
    base = a + gap + b
    left = nested(398, b"q") + gap + y
    yield 354, [base, left, base + b"right\n"], None
    yield 374, [base, left, MYERS], None


def compare_patience(ns):
    """Distinguish a Patience rejection from an ordinary diff3 conflict."""
    from .wire import require

    require(ns["MAX_MYERS_WORK_UNITS"] == MYERS and
            ns["MAX_PATIENCE_WORK_UNITS"] == PATIENCE, "restack limits")
    align = ns["_patience_myers_matching_both_budgets"]
    for span in (128, 129):
        # No anchors. The larger scan must still be paid before Myers.
        a, b = [b"a\n"] * 64, [b"b\n"] * (span - 64)
        charge = span if span > 128 else 0
        result = align(a, b, MYERS, charge)
        require(result is not None and result[2] == 0, "Patience threshold")
        if charge:
            require(align(a, b, MYERS, charge - 1) is None, "Patience shortfall")
    for n in (500, 1000):
        base, left = nested(n, b"p"), nested(n, b"q")
        myers, scans = nested_cost(n)
        files = [base, left, base + b"right\n"]
        merge = ns["diff3_merge_budgeted"]
        require(merge(*files, myers, patience_budget=scans) == (left + b"right\n", 0),
                "exact nested allowance")
        require(merge(*files, MYERS, patience_budget=scans - 1) is None,
                "nested Patience shortfall")


def cases():
    yield from patience_cases()
    yield from budgeted()
    yield from markdown()
    yield from merges()
    yield from repeated()
    yield from policy_controls()


def compare_lock_graphs(ns):
    """Check the pinned replay helper independently of the policy oracle.

    The same four graph inputs are checked under operation 277. Operation
    365 requires every role in signed artifacts. Here the reference helper
    can see candidate bytes as it would during a full-store verification.
    """
    from .wire import encode, require

    check = ns["verify_tier2_lockfile_union"]
    for fmt, (manifest, lockfile, candidate) in enumerate(
        (
            (
                "Cargo.toml",
                "Cargo.lock",
                b'[[package]]\nname="workspace"\nversion="2"\n',
            ),
            (
                "package.json",
                "bun.lock",
                b'{"workspaces":{"":{"name":"workspace","version":"2"}}}',
            ),
        )
    ):
        blob = ns["digest_obj"](candidate, 1)
        empty = encode([1, fmt, None, [], [], []])
        pkg = [0, ["workspace", "2", manifest]]
        graph = encode([1, fmt, blob, [pkg], [], ["local:9:workspace:1:2:" + manifest]])
        introduced = [empty, empty, empty, graph]
        inherited = [empty, empty, graph, graph]

        ids = [None, None, blob, blob]

        def run(base, raw, witnesses, clean=True, expected=None):
            return check(
                fmt,
                None,
                None,
                base,
                raw,
                lock_path=lockfile,
                stable_manifest_paths={manifest} if clean else set(),
                cbor_witnesses=witnesses,
                expected_lockfile_blob_ids=ids if expected is None else expected,
            )

        require(run(candidate, candidate, inherited), "same local node not retained")
        require(not run(candidate, candidate, inherited, False), "manifest stability lost")
        require(
            not run(None, candidate, introduced, expected=[None, None, None, blob]),
            "unconfined LocalWorkspace introduction",
        )
        for index in range(4):
            wrong = ids.copy()
            wrong[index] = ns["digest_obj"](bytes([index]), 1)
            require(
                not run(candidate, candidate, inherited, expected=wrong),
                "lockfile Tree binding",
            )
        # A set comparison alone would accept the reversed witness.
        dep = [1, ["dependency", "1", "registry+repo", "checksum"]]
        local_id = "local:9:workspace:1:2:" + manifest
        ext_id = "ext:10:dependency:1:1:13:registry+repo:checksum"
        reach = [ext_id, local_id]
        rows = [1, fmt, blob, [pkg, dep], [[local_id, ext_id, 0]], reach]
        ordered = encode(rows)
        backwards = encode([*rows[:-1], reach[::-1]])
        require(run(candidate, candidate, [empty, empty, ordered, ordered]),
                "sorted reachable graph")
        require(not run(candidate, candidate, [empty, empty, ordered, backwards]),
                "unsorted root_reachable accepted")
        require(not run(candidate, candidate, None), "missing lock witnesses")
        for missing in range(4):
            require(
                not run(
                    candidate, candidate, inherited[:missing] + inherited[missing + 1 :]
                ),
                "partial lock witnesses",
            )
        require(
            run(candidate, None, inherited) and run(candidate, b"\xff", inherited),
            "cold replay depended on source parsing",
        )


def compare_script(script):
    """Call only after the standalone verifier's source digest has matched."""
    ns = run_path(str(script))
    compare_lock_graphs(ns)
    compare_patience(ns)
    from . import revert_vectors

    revert_vectors.compare(ns)
    extract = ns["extract_markdown_code_fences"]
    for op, args, expected in cases():
        if op == 374:
            if len(args) == 3:
                a, b = map(linebreaks, args[:2])
                answer = ns["patience_myers_matching_budgeted"](a, b, args[2])
                got = (
                    None
                    if answer is None
                    else [answer[1], [list(pair) for pair in answer[0]]]
                )
            else:
                answer = ns["diff3_merge_budgeted"](*args)
                got = None if answer is None else [answer[1], answer[0]]
        elif op == 364:
            a, b = map(linebreaks, args)
            got = [
                [list(p) for p in ns["_patience_myers_matching_pairs"](a, b)],
                [list(h) for h in ns["_canonical_edits"](a, b)],
            ]
        elif op == 354:
            got = ns["diff3_merge_nonoverlapping"](*args)
        elif len(args) == 1:
            got = extract(*args)
        else:
            name, driver, old, new = args
            path = name.decode()
            permitted = ns["_is_prose_guard_path"](path, {path} if driver else set())
            got = permitted and extract(old) == extract(new)
        if expected != got:
            raise RuntimeError(f"Restack disagreement on {op} for {args!r}")
    from .refinement_vectors import policy_edits

    decode = ns["cbor_decode"]
    tiny = ns["is_monotone_single_policy_tightening"]
    for i, (_, (old, new), expected) in enumerate(policy_edits()):
        if expected is not None:
            allowed = old == new or tiny(decode(old), decode(new))
            if allowed != expected[2]:
                raise RuntimeError(f"Single-policy change differs at example {i}")
