"""Cross-check the pinned generator with independent typed readers and Lean.

The main history is regenerated from independent bytes. Separate signed
branches cover delegation, a second redaction and Pack consolidation.
"""

import ast
import hashlib
from collections import Counter
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import tomllib

from . import PROTOCOL, VECTORS, openssl, core_wire as w
from .history_fold import check
from .log_bytes import declared_seeds, header_root, index, slots_for_history, ih
from .log_fixtures import history, pinned_env, xof
from .wire import encode, require, rejects


def reference_controls(source):
    """Count the pinned reason checks, including the two-case Release loop.

    Each call is unconditional in generate_and_verify_all's temporary
    directory. Five additional LockfileGraph checks use direct assertions.
    Compare the independent census to the generator's runtime count.
    """
    module = ast.parse(source)
    gen = next(
        n
        for n in module.body
        if isinstance(n, ast.FunctionDef) and n.name == "generate_and_verify_all"
    )
    body = next(n for n in gen.body if isinstance(n, ast.With))
    calls = [
        c
        for c in ast.walk(gen)
        if isinstance(c, ast.Call) and getattr(c.func, "id", "") == "must_reject"
    ]
    labels = []
    for call in calls:
        label, _, reason = call.args
        if isinstance(label, ast.Constant):
            require(
                any(isinstance(s, ast.Expr) and s.value is call for s in body.body),
                "conditional negative",
            )
            rows = [(label, reason)]
        else:
            loop = next(
                s
                for s in body.body
                if isinstance(s, ast.For)
                and any(isinstance(c, ast.Expr) and c.value is call for c in s.body)
            )
            require(
                [v.id for v in loop.target.elts] == [label.id, "bad_evs", reason.id],
                "reference loop fields",
            )
            rows = [(row.elts[0], row.elts[2]) for row in loop.iter.elts]
        for title, why in rows:
            require(
                isinstance(why, ast.Constant) and bool(why.value),
                "missing denial reason",
            )
            labels.append(title.value.partition(":")[0])
    expected = {f"N{i}" for i in range(1, 39) if i not in (5, 22, 24, 28)}
    expected.update(f"N{i}{k}" for i in (22, 24, 28) for k in "ab")
    expected.update({"N39", "N40", "N41a", "N41b", "N43", "N44a", "N44b", "N44c", "N45"})
    expected.update({"N46", "N47", "N48a", "N48b", "N49", "N50a"})
    expected.update(f"N51{k}" for k in "abcdef")
    expected.remove('N46')
    expected.update('N46a N46b N52 N53a N53b N55a N55b N56 N57a1 N57a2 N57b1 N57b2 N57c1 N57c2 N57d'.split())
    expected.update('N57e N58a N58b N58c N58d N58e N59 N60'.split())
    require(
        len(labels) == 83 and set(labels) == expected, "reference rejection coverage"
    )
    graphs = [
        ast.unparse(node.test)
        for node in body.body
        if isinstance(node, ast.Assert)
        and ast.unparse(node.test).startswith("not _decode_cbor_lockfile_graph")
    ]
    require(
        graphs == [
            "not _decode_cbor_lockfile_graph(n42_unclosed, 0)[5]",
            "not _decode_cbor_lockfile_graph(n42_5field, 0)[5]",
            "not _decode_cbor_lockfile_graph(n50_unsorted_roots, 0)[5]",
            "not _decode_cbor_lockfile_graph(bad_pin_cbor, 0)[5]",
        ],
        "reference graph controls",
    )
    union = [
        ast.unparse(node.test)
        for node in body.body
        if isinstance(node, ast.Assert)
        and ast.unparse(node.test).startswith("not verify_tier2_lockfile_union")
    ]
    require(
        len(union) == 1 and "cbor_witnesses=[g_b0, g_ap, g_tg, g_ev]" in union[0]
        and "digest_obj(cl_evil, 1)" in union[0],
        "reference candidate union control",
    )
    return len(labels) + len(graphs) + len(union)


def stage_reference(tool, temp):
    """Prepare a pinned bundle reader with the selected OpenSSL provider."""
    pin = tomllib.loads(Path(__file__).with_name("review.toml").read_text("utf-8"))[
        "vectors_sha256"
    ]
    source = VECTORS.read_bytes()
    require(hashlib.sha256(source).hexdigest() == pin, "unreviewed generator")
    script = temp / VECTORS.name
    script.write_bytes(source)
    bindir = temp / "bin"
    bindir.mkdir()
    # Keep a canonical, symlink-free tree when TMPDIR is under history/.
    # Launch the selected provider in place, preserving relative libraries.
    launcher = bindir / "openssl"
    shell = shutil.which("sh", path=os.defpath)
    require(shell is not None, "standard POSIX shell unavailable")
    launcher.write_text(
        f"#!{shell}\nexec " + shlex.quote(str(Path(tool).absolute())) + ' "$@"\n',
        encoding="utf-8",
    )
    launcher.chmod(0o700)
    return script


def published(tool, temp):
    """Run exactly the pinned bytes with assertions enabled in a clean temporary directory."""
    script = stage_reference(tool, temp)
    negative_count = reference_controls(script.read_bytes())
    from .restack_vectors import compare_script

    compare_script(script)
    unicode_check = subprocess.run(
        [
            os.environ.get("WVN_GENERATOR_PYTHON", sys.executable),
            "-I",
            "-B",
            str(Path(__file__).with_name("unicode_data.py")),
            "--check-vectors",
            str(script),
        ],
        text=True,
        capture_output=True,
        timeout=60,
    )
    require(
        unicode_check.returncode == 0
        and unicode_check.stdout.strip()
        == "PASS 1114112 simple folds and NFC decisions plus UCD 17.0.0 tables and composition probes",
        "Unicode 17.0.0 generator and verifier agreement "
        + unicode_check.stderr[-400:],
    )
    out = temp / "published.json"
    env = pinned_env(temp)
    answer = subprocess.run(
        [
            os.environ.get("WVN_GENERATOR_PYTHON", sys.executable),
            "-I",
            "-B",
            str(script),
            "--dump-json",
            str(out),
            "--export-sample",
            str(temp / "sample"),
        ],
        cwd=temp,
        env=env,
        stdout=subprocess.PIPE,
        text=True,
        # The complete signed generator can exceed six minutes while
        # Lean compiles and both TLC traversals run on the same host.
        timeout=20 * 60,
        check=True,
    )
    require(
        answer.stdout.startswith(
            "PASS: 16 SignedJournalFrames, 5 CLI store/WVNBNDL1 bundle verifications"
        )
        and "all 16 .widx kinds" in answer.stdout
        and "13 complex valid histories" in answer.stdout
        and f"and {negative_count} reason-checked adversarial negative controls" in answer.stdout,
        "generator evidence",
    )
    return json.loads(out.read_bytes())


def compare_export(fixture, directory):
    """Compare every exported file. Exact inventory excludes retired payloads."""
    expected = {f"store/journal/{i}.cbor": b for i, b in enumerate(fixture.frames)}
    active = w.canonical(fixture.pages[0][0])[2]
    packs = {m[0]: p for m, p in zip(fixture.catalog, fixture.packs, strict=True)}
    expected.update({"store/" + m[0]: packs[m[0]] for m in active})
    expected.update(
        {
            r + ".wvnbndl": fixture.bundle(i)
            for i, r in enumerate(("full", "acme", "payroll", "web"))
        }
    )
    actual = {
        p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()
    }
    require(actual == expected.keys(), "export inventory")
    for name, value in expected.items():
        require(value == (directory / name).read_bytes(), "export mismatch " + name)


def signature_cases(tests, commands, *, controls):
    """Feed exact observations from successful native verification to Lean."""

    def edit(items, index, value):
        return [*items[:index], value, *items[index + 1 :]]

    seen = set()
    for kind, request in tests:
        yield [237, [kind, request], True]
        if controls and kind not in seen:
            seen.add(kind)
            yield [237, [3 if kind != 3 else 4, request], False]
            yield [237, [kind, edit(request, 3, request[3] + b"\0")], False]
            yield [237, [kind, edit(request, 5, edit(request[5], 5, False))], False]

    for i, job in enumerate(commands):
        request, signer, epoch, now, tag = job
        yield [238, job, True]
        if tag == 4:
            # The operator signature and the newly enrolled key must both
            # verify in the same cut. Model the live subset needed here.
            root = commands[0][1]
            subject, (key, vk), old = w.canonical(request[3])[6][1]
            require(old is None and subject[1].encode() == signer[0], "rotation vector")
            principal = [[0, root[0]], [root[1]], False, True]
            member = [[subject[0], signer[0]], [signer[1]], False, False]
            issued = [root[1], signer[1]]
            observation = [key[0], b"wvn-pubkey-v1\0" + encode(vk), key[1]]

            def rotation(reg, ok=False, ops=None):
                return [
                    256,
                    [
                        reg,
                        request,
                        signer,
                        epoch,
                        now,
                        [observation] if ops is None else ops,
                    ],
                    ok,
                ]

            registry = [[principal, member], issued]
            yield rotation(registry, True)
            if controls:
                yield rotation(registry, ops=[])
                yield rotation([[principal, member], issued + [key]])
                yield rotation([[principal, edit(member, 2, True)], issued])
                yield rotation([[edit(principal, 3, False), member], issued])
                yield rotation([[principal, edit(member, 0, [1, signer[0]])], issued])
                yield rotation([[principal, edit(member, 1, [root[1]])], issued])
                yield rotation(
                    registry, ops=[edit(observation, 1, observation[1] + b"\0")]
                )
        if controls and i == 0:
            claim = w.canonical(request[3])
            for idx, value in ((2, epoch + 1), (3, claim[5]), (4, tag + 1)):
                yield [238, edit(job, idx, value), False]
            for idx, value in (
                (0, b"other"),
                (1, [1, bytes(32)]),
                (2, False),
                (3, False),
            ):
                yield [238, edit(job, 1, edit(signer, idx, value)), False]
            yield [237, [3, edit(request, 5, edit(request[5], 2, b"x"))], False]
            yield [237, [3, edit(request, 4, edit(request[4], 2, bytes(32)))], False]
            yield [237, [3, edit(request, 0, [1, bytes(32)])], False]
            yield [237, [3, edit(request, 2, encode([1, bytes(4627)]))], False]


def vector_lines():
    doc = PROTOCOL.read_text("utf-8").replace("`", "").splitlines()

    def hexes(n):
        return [
            bytes.fromhex(t)
            for t in re.findall(
                r"(?<![A-Za-z0-9])[0-9a-f]{10,}(?![a-zA-Z0-9])", doc[n - 1]
            )
        ]

    return doc, hexes


def check_literals(generated, fixture, tips):
    doc, values = vector_lines()
    require(
        values(123) == [w.canonical(fixture.frames[0])[0], tips[0][1]]
        and values(126) == [w.canonical(fixture.frames[-1])[0]],
        "endpoint headers",
    )
    require(values(125) == [d[1] for d in tips], "16 history hashes")
    counts = [int(n.replace(",", "")) for n in re.findall(r"([0-9,]+) B\)", doc[124])]
    require(counts == [len(f) for f in fixture.frames], "16 history lengths")
    require(
        generated["frames"]
        == [
            {
                "ordinal": n,
                "size_bytes": len(f),
                "hdr_len": len(w.canonical(f)[0]),
                "frame_digest": d[1].hex(),
            }
            for n, (f, d) in enumerate(zip(fixture.frames, tips, strict=True))
        ],
        "generator and independent frames",
    )
    for n in (0, 15):
        require(
            generated[f"frame{n}_hdr_cbor"] == w.canonical(fixture.frames[n])[0].hex()
            and generated[f"frame{n}_len"] == len(fixture.frames[n]),
            "generator endpoint",
        )
    require(generated["genesis_frame_0_digest"] == tips[0][1].hex(), "anchor")
    require(
        values(128) == [fixture.queue, ih("settlement", fixture.queue)]
        and generated["qt_settlement_cbor"] == fixture.queue.hex()
        and generated["qt_settlement_id"] == values(128)[1].hex()
        and generated["qt_settlement_len"] == len(fixture.queue) == 831,
        "queue payload",
    )
    from .restack_vectors import swap_blocks

    blocks = [xof(data) for data in swap_blocks()]
    labels = ("base_id", "left_id", "edit_a_id", "edit_b_id", "out_b_id")
    require(
        generated["patience_swap_vec"]
        == dict(zip(labels, (b.hex() for b in blocks), strict=True))
        and values(117) == [blocks[4], *blocks],
        "Patience tie-break",
    )
    inputs = generated["packs_and_trees"]
    for i, slug, n in [(105, "dp2", 303975), (111, "tp1", 3077)]:
        footer = values(i)[0]
        require(
            inputs[slug + "_footer"] == footer.hex()
            and inputs[slug + "_len"] == n
            and any(len(p) == n and p[-64:] == footer for p in fixture.packs),
            "footer vectors",
        )
    members = {k: v for p in fixture.packs for k, v in index(p)[1].items()}
    for line, kind, domain, slug in (
        (103, 2, "chunk-manifest", "manifest"),
        (106, 1, "tree", "empty_tree"),
        (107, 1, "tree", "tree1"),
        (108, 7, "intent", "intent1"),
        (109, 6, "rev", "rev1"),
        (110, 13, "policy", "policy"),
        (113, 1, "tree", "ct1"),
        (114, 1, "tree", "ct2"),
    ):
        raw, mid = values(line)
        obj = generated["fastcdc_300k"] if kind == 2 else inputs
        require(
            w.MEMBERS[kind](w.canonical(raw)) and ih(domain, raw) == mid,
            "member vectors",
        )
        advertised = int(re.search(r"(\d+) B\)", doc[line - 1]).group(1))
        require(
            obj[slug + "_cbor"] == raw.hex()
            and obj[slug + "_id"] == mid.hex()
            and obj[slug + "_len"] == len(raw) == advertised,
            "literal lengths",
        )
        if 106 <= line <= 110:
            require(members[(1, mid, kind)] == raw, "vector in pack")
    x, y = [w.canonical(values(i)[0])[3][0][1][1][1] for i in (113, 114)]
    require(
        [a[0] for a in x] == [b[0] for b in y]
        and [a[1] for a in x] == [b[1] for b in reversed(y)]
        and x != y,
        "origin swap",
    )


def cdc(generated):
    _, hexes = vector_lines()
    data = b"".join(
        xof(b"wvn-cdc-vec-8-" + i.to_bytes(4, "little"), 1024) for i in range(300)
    )[:300000]
    gear = [
        int.from_bytes(xof(b"wvn-fastcdc-gear-v1\0" + bytes([i]))[:8], "little")
        for i in range(256)
    ]
    from .fastcdc_vectors import split_chunks

    parts = split_chunks(data, gear)
    require(
        [len(p) for p in parts] == [294263, 5737]
        and hexes(101) == [xof(data)]
        and hexes(102) == [xof(p) for p in parts],
        "FastCDC split",
    )
    raw = encode([1, [1, xof(data)], len(data), [[[1, xof(p)], len(p)] for p in parts]])
    require(hexes(103) == [raw, ih("chunk-manifest", raw)], "manifest bytes")
    vector = generated["fastcdc_300k"]
    require(
        [vector[k] for k in ("whole_id", "c0_id", "c1_id")]
        == [xof(v).hex() for v in (data, *parts)],
        "generator CDC",
    )
    return parts


def pack_probes(fixture, parts):
    """Cover every (kind, algorithm), including roles absent from the log."""
    from .log_fixtures import pack, incarnation, digest
    from .content_fixtures import preimage, observation, query

    examples = {
        kind: data
        for raw in fixture.packs
        for (_, _, kind), data in index(raw)[1].items()
    }
    examples.update({2: vector_lines()[1](103)[0], 4: parts[1], 5: b"raw dictionary"})
    require(set(examples) == set(range(1, 17)), "complete Pack probes")
    for alg in range(1, 4):
        for kind, body in sorted(examples.items()):
            msg = preimage(kind, body)
            mid = digest(msg, alg)
            raw, meta = pack(
                "probe",
                incarnation(1, 16 * (alg - 1) + kind),
                [(mid, kind, body)],
                alg=alg,
            )
            check, members = index(raw)
            require(
                check == meta[2:] and members == {(alg, mid[1], kind): body},
                "width and role",
            )
            rejects(index, raw[:-1] + bytes([raw[-1] ^ 1]), "pack digest")
            rejects(index, raw[:-48] + bytes([255]) * 8 + raw[-40:], "widx bounds")
            args = ("probe", [(raw, meta)], [observation(alg, msg)], [], mid)
            yield query(*args, kind, len(body))
            yield [262, query(*args, kind, len(body))[1][:4], True]
            yield query(*args, 1 + kind % 16, None)


def hash_inputs(frames):
    slots = list(slots_for_history(frames))
    seeds = declared_seeds(slots, None)
    for n, (raw, (body, _, _, entries)) in enumerate(zip(frames, slots, strict=True)):
        samples = []

        def observe(label, data):
            preimage = b"wvn-" + label.encode() + b"-v1\0" + data
            d = xof(preimage)
            samples.append([1, preimage, d])
            return [1, d]

        header = w.canonical(body)
        require(
            header_root(entries, seeds, n, hash_value=observe) == header[-1],
            "Merkle observations",
        )
        frame = observe("jframe", body)
        inputs = [1, raw, [[k.encode(), v] for k, v in sorted(seeds.items())]]
        yield frame, inputs, samples


def mixed_case(frames):
    """All full preimages of the combined scope, body, leaf, parent and header checks."""
    ids, inputs, observations = zip(*hash_inputs(frames), strict=True)
    head = w.canonical(w.canonical(frames[-1])[0])
    args = [
        b"acme",
        b"release",
        ids[0],
        list(inputs),
        [s for rows in observations for s in rows],
    ]
    return [234, args, [len(frames), head[3], head[5], 0, 0, []]]


def disclosure_cases(fixture, *, controls):
    """Authenticate each frame using only the supplied view's public hash observations.

    Flip every slot independently with its exact opposite form. The hidden
    pair and the disclosed body lead to the same committed root, so a
    verifier that only checked the root would accept these substitutions.
    """
    from .log_bytes import read_stream
    from .log_fixtures import components

    source = list(slots_for_history(fixture.frames))
    all_seeds = declared_seeds(source, None)
    for repo, raw in zip(
        (None, "acme", "payroll", "web"), fixture.streams, strict=True
    ):
        stream = list(read_stream(raw, len(source)))
        seeds = declared_seeds(stream, repo)
        keys = [[k.encode(), v] for k, v in sorted(seeds.items())]
        for n, packet in enumerate(stream):
            samples = {}

            def observe(domain, data):
                msg = b"wvn-" + domain.encode() + b"-v1\0" + data
                samples[msg] = xof(msg)
                return [1, samples[msg]]

            slots = packet[3]
            want = w.canonical(packet[0])[-1]
            require(header_root(slots, seeds, n, repo, observe) == want, "stream root")
            original = [e for _, e in source[n][3]]
            pairs = components(all_seeds, n, original)
            if repo is not None:
                for i in range(len(slots)):
                    address = struct.pack(">QH", n, i)
                    observe("jscope-global", address)
                    observe("jscope-repo", seeds[repo] + address + encode(repo))
            obs = [[1, m, d] for m, d in samples.items()]

            def case(row, valid=False, *, keyset=keys, facts=obs):
                return [257, [encode(row), (repo or "").encode(), keyset, facts], valid]

            yield case(packet, True)
            if controls and repo is not None:
                yield [286, case(packet)[1], True]
            if controls:
                for i, (tag, _) in enumerate(slots):
                    swap = [1, pairs[i]] if tag == 0 else [0, original[i]]
                    yield case([*packet[:3], slots[:i] + [swap] + slots[i + 1 :]])
                yield case(packet, facts=obs[1:])
                if repo and n == 0:
                    yield case(packet, keyset=[])
                    yield case(packet, keyset=keys * 2)
                if len(slots) > 1:
                    yield case([*packet[:3], slots[::-1]])
                if n == 0:
                    yield case([*packet[:3], slots + slots])
                    yield case([*packet[:3], []])
                    yield case([*packet[:3], [[2, pairs[0]]]])
                    yield case(packet, facts=obs + [[1, obs[0][1], bytes(32)]])


def submission_cases(fixture):
    """Compare online SubmitReq with the cold preimage, three roots and auth.
    The transport session is not signed. Its lifetime and ownership are
    checked independently at admission.
    """
    from .content_fixtures import preimage, observation
    from .history_fold import logged_preimage
    from .log_fixtures import incarnation, named

    media = {m[0]: raw for m, raw in zip(fixture.catalog, fixture.packs, strict=True)}
    slots = w.canonical(fixture.frames[4])[3]
    require(len(slots) == 2, "submission count")
    for pos, entry in enumerate(slots):
        repo, tag, b = entry
        members = {k: v for m in b[7] for k, v in index(media[m[0]])[1].items()}
        inputs = [
            (d, t, members[(*d, t)]) for d, t in zip(b[1:4], (6, 1, 7), strict=True)
        ]
        facts = [observation(d[0], preimage(t, v)) for d, t, v in inputs]
        raws = [v for _, _, v in inputs]
        req = logged_preimage(entry)
        request = [1, incarnation(1, pos + 3001), req, b[-1]]
        short = [1, repo]
        require(
            tag == 10
            and w.submit(request)
            and not w.submit(short)
            and encode(req) == fixture.requests[b[-3]]
            and named("req", encode(req)) == b[-2],
            "published request",
        )

        def example(value, subject, want):
            raw = encode(logged_preimage(subject))
            uses = [*facts, observation(1, b"wvn-req-v1\0" + raw)]
            return 254, [encode(value), encode(subject), *raws, uses], want

        yield 247, [10, encode(short)], False
        yield 247, [10, encode(request)], True
        yield example(short, entry, False)
        yield example(request, entry, True)
        yield example([1, incarnation(1, 310 + pos), req, b[-1]], entry, True)
        yield example([*request[:3], slots[1 - pos][2][-1]], entry, False)
        yield example(
            request, [repo, tag, [*b[:-2], named("req", encode(request)), b[-1]]], False
        )
        for i, v in enumerate(
            [
                1,
                "elsewhere",
                "other",
                b[2],
                b[1],
                b[1],
                [b[1]],
                [b[2]],
                2 if b[6] != 2 else 1,
                "different",
            ]
        ):
            if i == 0:
                continue
            altered = [*req[:i], v, *req[i + 1 :]]
            transport = [*request[:2], altered, b[-1]]
            require(req[i] != v and w.submit(transport), "request field mutation")
            yield example(transport, entry, False)


def request_cases(fixture, extra):
    """Every logged request family at each supported Repository digest width.
    Synthetic entries test typed hash binding only, independently of authorization.
    """
    from .content_fixtures import observation
    from .history_fold import logged_preimage
    from .log_fixtures import incarnation, named
    from copy import deepcopy

    rows = [
        e
        for buf in fixture.frames
        for e in w.canonical(buf)[3]
        if e[1] in (10, 11, 12, 15, 16, 17, 19) or e[1] == 18 and e[2][0] == 0
    ]
    for e in rows:
        q = logged_preimage(e)
        require(fixture.requests[q[-1]] == encode(q), "request from caller")
    if extra:
        repo, _, b = rows[0]
        tail = b[-5:]
        d = b[1]
        rows.extend(
            [
                [repo, 11, [b[0], 0, *tail]],
                [repo, 16, [[0, [1, "main", b[0], d, None, None]], *tail]],
                [repo, 16, [[1, ["main", b[0]]], *tail]],
                [repo, 16, [[2, ["main", b[0], 1, [0, [d]]]], *tail]],
                [repo, 19, [0, ["test/sequence", 1, *tail]]],
                [
                    repo,
                    19,
                    [
                        1,
                        [
                            [repo, "target", 1, "apply"],
                            d,
                            incarnation(1, 77),
                            None,
                            *tail,
                        ],
                    ],
                ],
            ]
        )
    for src in rows:
        require(w.entry(src), "request carrier")
        _, t, body = src
        expected = encode(logged_preimage(src))
        for alg in range(1, 4) if extra else (1,):
            e = deepcopy(src)
            dest = e[2][1] if t in (18, 19) else e[2]
            field = -1 if t == 12 else -2
            val = named("req", expected, alg)
            if alg == 1 and (t in (10, 12, 15, 17, 18) or not extra):
                require(dest[field] == val, "on-wire digest")
            dest[field] = val
            obs = observation(alg, b"wvn-req-v1\0" + expected)
            raw = encode(e)
            yield 338, [alg, raw, [obs]], expected
            yield 338, [alg, raw, []], None
            yield 338, [alg % 3 + 1, raw, [obs]], None
            dest[field] = named("req", b"unrelated", alg)
            yield 338, [alg, encode(e), [obs]], None
            if t == 19 and body[0] == 0 or t == 16 and body[0][0] == 0:
                dest[field] = val
                if t == 19:
                    dest[1] += 1
                else:
                    dest[0][1][0] += 1
                yield 338, [alg, encode(e), [obs]], expected
        if extra:
            for i in range(1, len(w.canonical(expected))):
                altered = w.canonical(expected)
                altered[i] = None
                if encode(altered) == expected:
                    altered[i] = 0
                obs = observation(1, b"wvn-req-v1\0" + encode(altered))
                yield 338, [1, encode(src), [obs]], None


def oracle_inputs(fixture, extension):
    from . import content_fixtures

    yield from request_cases(fixture, not extension)
    yield from content_fixtures.published(fixture)
    yield from content_fixtures.complete_packs(fixture, not extension)
    if not extension:
        yield from submission_cases(fixture)
        yield from content_fixtures.cases()
    yield mixed_case(fixture.frames)
    yield from disclosure_cases(fixture, controls=not extension)
    for raw in fixture.frames:
        head, _, _, entries = w.canonical(raw)
        yield [205, [raw], [e[1] for e in entries]]
        for e in entries:
            yield [204, [encode(e)], e[1]]
        yield [203, [18, head], True]
    for raw in fixture.packs:
        meta, items = index(raw)
        category, alg, size, count, offset, ilen = meta[2:]
        width = w.DIGEST_SIZES[alg]
        rows = [
            list(
                struct.unpack_from("<QIIB", raw, offset + 1024 + count * width + i * 17)
            )
            for i in range(count)
        ]
        yield [
            210,
            [raw, raw[-32:], xof(raw[:-64])],
            [category, alg, count, offset, ilen, rows],
        ]
        for (a, mid, k), payload in items.items():
            if k in (8, 9):
                signed = w.canonical(payload)
                yield [203, [11 if k == 8 else 9, payload], True]
                yield [203, [10 if k == 8 else 8, signed[0]], True]
                yield [
                    203,
                    [11 if k == 8 else 9, encode([signed[0], [1, signed[1][1][:-1]]])],
                    False,
                ]
            if k == 7:
                yield [203, [13, payload], True]
            if k in (1, 6, 10, 13, 14, 15):
                yield [
                    227,
                    [{1: 0, 6: 2, 10: 22, 13: 13, 14: 5, 15: 26}[k], payload],
                    True,
                ]
            if k in (11, 12):
                yield [203, [k + 3, payload], True]
    for pages in fixture.pages:
        for page in pages:
            yield [227, [21, page], True]
    for outer in fixture.manifests:
        yield [227, [18, outer], True]
        yield [227, [17, w.canonical(outer)[0]], True]
    if not extension:
        for line in (106, 107, 113, 114):
            yield [227, [0, vector_lines()[1](line)[0]], True]
        yield [227, [2, vector_lines()[1](109)[0]], True]
    yield [203, [10, fixture.queue], True]
    yield [203, [14, fixture.check], True]
    yield [203, [15, fixture.env], True]
    for spec, env in (
        (fixture.build_check, fixture.build_env),
        (fixture.smoke_check, fixture.smoke_env),
    ):
        yield [203, [14, spec], True]
        yield [203, [15, env], True]
    if not extension:
        from .fastcdc_vectors import GEAR

        gear = b"".join(
            xof(b"wvn-fastcdc-gear-v1\0" + bytes([i]))[:8] for i in range(256)
        )
        require(gear == GEAR, "pinned gear table")
        sample = b"".join(
            xof(b"wvn-cdc-vec-8-" + i.to_bytes(4, "little"), 1024) for i in range(300)
        )[:300000]
        state = 0
        for b in sample[294263:]:
            w64 = int.from_bytes(gear[b * 8 : b * 8 + 8], "little")
            state = (2 * state + w64) & ((1 << 64) - 1)
        yield [212, [gear, 0, 0, sample], [5737, state, [294263], [294263, 5737]]]
        yield [213, [vector_lines()[1](103)[0]], True]


def all_cases(name, fixture, auth, parts, tool, temp, images, bundles, seals):
    from . import (
        access_vectors,
        clock_vectors,
        queue_vectors,
        group_vectors,
        queue_exit_vectors,
        merge_conflict_vectors,
        retract_histories,
        permission_vectors,
        restack_history,
        environment_vectors,
        residual_vectors,
        receipt_vectors,
        boundary_vectors,
        runner_prefix,
        submit_vectors,
        branch_vectors,
        archive_vectors,
        caller_vectors,
        scenario_vectors,
        durability_vectors,
        consumer_vectors,
        policy_vectors,
        upstream_vectors,
        diagnostic_vectors,
        release_cuts,
        access_matrix,
        identity_vectors,
        disclosure_vectors,
        seal_vectors,
        product,
    )

    primary = name == "published"
    observed = auth.crypto.observed
    yield from clock_vectors.published(fixture, observed)
    yield from clock_vectors.projected(fixture, controls=primary)
    yield from access_matrix.signed(fixture, name)
    yield from identity_vectors.signed(fixture, name)
    yield from disclosure_vectors.views(fixture, controls=primary)
    yield from seal_vectors.signed(fixture, auth)
    for row in seals:
        args = seal_vectors.seal(*row)
        yield 320, args, seal_vectors.expected(args)
    yield from scenario_vectors.first_landings(fixture, auth)
    if primary:
        yield from clock_vectors.signed(fixture, tool, temp, probe=True)
        yield from group_vectors.cases(tool, temp, fixture)
        yield from permission_vectors.cases(tool, temp, fixture)
        yield from restack_history.cases(tool, temp, fixture)
        yield from branch_vectors.parent_paths()
        yield from branch_vectors.protections(fixture)
        yield from environment_vectors.cases()
        yield from access_matrix.synthetic()
        yield from identity_vectors.synthetic()
        yield from disclosure_vectors.members(fixture)
        yield from seal_vectors.mutations(tool, temp, fixture)
        yield from policy_vectors.declarations()
        yield from policy_vectors.documents(tool, temp, fixture)
        yield from policy_vectors.enqueue(tool, temp, fixture)
        yield from consumer_vectors.trials(tool, temp, fixture, disclosure_cases)
        yield from upstream_vectors.cases(tool, temp, fixture)
        yield from diagnostic_vectors.cases(tool, temp, fixture)
        yield from release_cuts.cases(tool, temp, fixture, auth)
        yield from release_cuts.lineage_cases(fixture)
        yield from scenario_vectors.byte_limits()
        yield from scenario_vectors.column_measures(fixture)
        yield from scenario_vectors.edit_pages(fixture)
        yield from scenario_vectors.change_limit()
        yield from scenario_vectors.projected_lengths(fixture)
        yield from scenario_vectors.inventory_cases()
        yield from scenario_vectors.symbol_slices()
        yield from durability_vectors.records()
        yield from durability_vectors.execution_cases()
        yield from durability_vectors.delete_traces()
        yield from durability_vectors.purge_cycles()
        yield from durability_vectors.seed_meter(fixture)
        yield from durability_vectors.orphans()
        yield from durability_vectors.admissions()
        yield from durability_vectors.retractions()
        yield from durability_vectors.read_decisions()
        yield from durability_vectors.landing_group(fixture)
        yield from durability_vectors.recovery(tool, temp, fixture)
        yield from submit_vectors.at_cut(tool, temp, fixture)
        yield from submit_vectors.policy_history(fixture)
        yield from branch_vectors.cases(tool, temp, fixture)
        yield from archive_vectors.cases(fixture)
        yield from archive_vectors.large_index(tool, temp)
        yield from pack_probes(fixture, parts)
        yield from runner_prefix.cases(fixture)
        yield from access_vectors.delegation_cases(tool, temp)
        yield from access_vectors.reference_cases(fixture)
        yield from boundary_vectors.boundaries(fixture)
        yield from boundary_vectors.effect_cases(fixture, tool, temp)
        yield from boundary_vectors.frame_retries(fixture)
        yield from access_vectors.direct_approvals(fixture, observed)
        yield from caller_vectors.paired_reviews(fixture, auth, delegated=False)
        yield from queue_vectors.cases(tool, temp, fixture)
        yield from queue_vectors.receipt_index(fixture, observed)
        yield from queue_vectors.full_prefix(fixture, observed)
        yield from queue_vectors.allocation(tool, temp, fixture)
        yield from residual_vectors.irreversible(fixture)
        yield from residual_vectors.residuals()
        yield from residual_vectors.carry_cases()
        yield from residual_vectors.outputs(tool, temp, fixture, observed)
        yield from receipt_vectors.cases(fixture, observed, tool, temp)
    elif name == "delegated":
        yield from caller_vectors.delegated_history(fixture, auth)
        yield from caller_vectors.paired_reviews(fixture, auth, delegated=True)
        yield from caller_vectors.delegation_order(fixture)
    yield from signature_cases(observed, auth.commands, controls=primary)
    yield from oracle_inputs(fixture, not primary)
    yield from boundary_vectors.frame_cases(fixture, observed, controls=primary)
    joined = yield from product.inventory_cases(
        fixture, observed, images, bundles, seals, controls=primary, tool=tool, temp=temp
    )
    if primary:
        yield from queue_exit_vectors.cases(tool, temp, fixture, authority=joined)
        yield from permission_vectors.signed_constraints(tool, temp, fixture, joined)
        yield from retract_histories.joined(tool, temp, fixture, joined)
        yield from merge_conflict_vectors.cases(tool, temp, fixture, joined)
    yield from product.cases(fixture.frames, images, bundles, controls=primary)


def main(argv):
    from blake3 import __version__
    import zstandard
    from .interop import RESULT, TIPS, HISTORY, check_counts
    from .prefix_bundle import PrefixBundles
    from .sqlite_core import replay_cuts

    require(argv in ([], ["--oracle-inputs"], ["--hashes"]), "arguments")
    tool = openssl()
    version = subprocess.check_output([tool, "version"], text=True, timeout=10).split()
    require(version[0] == "OpenSSL", "OpenSSL required")
    print(
        f"Tool OpenSSL {version[1]}, blake3 {__version__}, zstandard {zstandard.__version__}",
        flush=True,
    )
    export = argv == ["--oracle-inputs"]
    with tempfile.TemporaryDirectory(prefix="wvn-vectors-") as directory:
        temp = Path(directory)
        generated = published(tool, temp)
        parts = cdc(generated)
        primary = history(tool, temp)
        compare_export(primary, temp / "sample")
        corpus = {"published": primary, **primary.extensions}
        require(corpus.keys() == TIPS.keys(), "unexpected history")
        explorer = PrefixBundles(tool, temp)
        uses = cuts = streams = 0
        counts = Counter()
        for name, fixture in corpus.items():
            auth = check(fixture, tool, temp)
            require(
                auth.tips[-1][1].hex() == TIPS[name], f"unreviewed {name} journal tip"
            )
            require(
                len(fixture.frames)
                == {
                    "published": 16,
                    "delegated": 9,
                    "erasure": 17,
                    "consolidated": 17,
                    "retry": 19,
                }[name],
                "journal length",
            )
            if name == "published":
                check_literals(generated, fixture, auth.tips)
            else:
                start = 5 if name == "delegated" else 16
                require(fixture.frames[:start] == primary.frames[:start], "fork prefix")
            uses += sum(auth.crypto.count.values())
            streams += len(fixture.streams)
            images = replay_cuts(
                fixture.frames,
                w.canonical(fixture.pages[0][0]),
                auth.dispatch_required,
                auth.idem,
            )
            cuts += len(images)
            matrix = explorer.project(fixture, auth, images)
            for case in all_cases(
                name, fixture, auth, parts, tool, temp, images, matrix, explorer.seals
            ):
                counts[case[0]] += 1
                raw = encode(case)
                require(len(raw) < 4 << 20, "transport limit, opcode " + str(case[0]))
                if export:
                    sys.stdout.buffer.write(struct.pack(">I", len(raw)))
                    sys.stdout.buffer.write(raw)
            if argv == ["--hashes"]:
                print(name)
                for i, (frame, tip) in enumerate(
                    zip(fixture.frames, auth.tips, strict=True)
                ):
                    print(i, len(frame), tip[1].hex())
        check_counts(HISTORY, counts, "signed history")
        require((uses, cuts, streams) == (260, 83, 20), "history evidence count")
        require(
            (explorer.filters, len(explorer.observed)) == (297, 97), "prefix coverage"
        )
    if export:
        sys.stdout.buffer.write(bytes(4))
    for line in RESULT:
        print(line)


if __name__ == "__main__":
    main(sys.argv[1:])
