"""PS-MUT-LAND-01. Residual Trees, parsed manifests and signed outputs."""

from . import core_wire as w
from .wire import encode, require
from .receipt_vectors import swap


def residuals():
    def item(j, mode=False):
        d = [1, bytes([j]) * 32]
        return [0, [d, d, False, mode, 12]]

    old, new, manifest = item(1), item(2), item(3)
    link = [1, [b"target"]]

    def case(
        want, left, right, *, enabled=True, prose=(), blocked=(), protected=(), jobs=()
    ):
        def names(s):
            return [x.encode() for x in s]

        plan = [enabled, names(prose), names(blocked), names(protected), list(jobs)]
        return 332, [encode(left), encode(right), plan], want

    for p in ("README.md", "small/guide.md", "project/help/日本語.md", "another.md"):
        left, right = {p: old}, {p: new}
        yield case(True, left, right, prose=[p])
        yield case(False, left, right)
        yield case(False, left, right, prose=[p], enabled=False)
        yield case(False, left, right, prose=[p], blocked=[p])
        yield case(False, left, right, prose=[p], protected=[p])
        yield case(False, left, {p: link}, prose=[p])
        yield case(False, left, {p: item(2, True)}, prose=[p])
        yield case(False, {p: link}, right, prose=[p])
        yield case(False, left, {p: new, "src/main.rs": old}, prose=[p])
        yield case(False, {p: old, "src/main.rs": old}, right, prose=[p])
    for p in (
        "AGENTS.md",
        "CLAUDE.md",
        "GEMINI.md",
        "SKILL.md",
        "a/SKILL.md",
        "doc/sKiLl.md",
        ".claude/x.md",
        ".codex/notes.md",
        ".agents/d.md",
        ".github/notes.md",
        ".wvn/hello.md",
        "dir/.github/hello.md",
        "a/tests/guide.md",
        "a/__tests__/b/guide.md",
        "test.test.md",
        "deep/folder/notes.test.md",
        "deep/also.TEST.md",
        "tests/help.md",
        "src/file.rs",
        "README.md.sh",
    ):
        yield case(False, {p: old}, {p: new}, prose=[p])
    for p in ("guide.md", "one/.agents/guide.md", "other.bin"):
        yield case(True, {p: old}, {p: old})

    for fmt, p, manifest_path in (
        (0, "Cargo.lock", "Cargo.toml"),
        (1, "bun.lock", "package.json"),
    ):
        pkg = [0, ["workspace", "2", manifest_path]]
        graph = encode([1, fmt, new[1][0], [pkg], [], ["local:9:workspace:1:2:" + manifest_path]])
        ws = [encode(pkg), manifest_path.encode(), encode(manifest)]
        lock = [p.encode(), encode(old), encode(new), [ws], [graph] * 4]
        gen = [
            encode([2, "regen:lock", [p], fmt]),
            [[p.encode(), encode(new)]],
            [lock],
            True,
            [],
        ]
        left = {p: old, manifest_path: manifest}
        right = {p: new, manifest_path: manifest}

        def test(want, job=gen, pair=None, **options):
            return case(want, *(pair or (left, right)), jobs=[job], **options)

        yield test(True)
        yield test(False, protected=[p])
        yield test(False, pair=(left, {p: new, manifest_path: new}))
        yield test(False, pair=(left, {**right, "file": new}))
        yield test(False, pair=({**left, p: link}, right))
        yield test(False, pair=(left, {**right, p: item(2, True)}))
        yield test(
            True,
            pair=({**left, "doc.md": old}, {**right, "doc.md": new}),
            prose=["doc.md"],
        )
        yield test(
            False,
            pair=({**left, "doc.md": old}, {**right, "doc.md": new}),
            prose=["doc.md"],
            blocked=["doc.md"],
        )
        for bad in (
            [2, "regen:lock", [p], 1 - fmt],
            [2, "regen:lock", ["*", "!" + p], fmt],
            [1, "regen:lock", [p], None],
            [2, "regen:lock", [p], None],
        ):
            yield test(False, swap(gen, 0, encode(bad)))
        yield test(False, swap(gen, 1, []))
        yield test(False, swap(gen, 1, [[b"other.lock", encode(new)]]))
        yield test(False, swap(gen, 2, []))
        yield test(False, swap(gen, 3, False))
        for i, v in (
            (0, b"misc"),
            (1, encode(new)),
            (2, encode(old)),
            (3, []),
            (3, [swap(ws, 2, encode(new))]),
            (3, [swap(ws, 1, p.encode())]),
            (4, [graph] * 3),
            (4, [graph] * 5),
            (4, [graph, graph, graph, b"x"]),
        ):
            yield test(False, swap(gen, 2, [swap(lock, i, v)]))

    p = ".sqlx/query-abc.json"
    job = [
        encode([1, "regen:sqlx", [".sqlx/**"], None]),
        [[p.encode(), encode(new)]],
        [],
        True,
        [p.encode()],
    ]
    yield case(True, {p: old}, {p: new}, jobs=[job])
    yield case(False, {p: old}, {p: new}, jobs=[swap(job, 4, [])])
    yield case(False, {p: old}, {p: new}, jobs=[swap(job, 3, False)])
    yield case(False, {p: old}, {p: new}, jobs=[swap(job, 1, [])])
    yield case(
        False, {p: old}, {p: new}, jobs=[swap(job, 1, [[b".sqlx/other", encode(new)]])]
    )
    q = "src/source.rs"
    yield case(
        False,
        {q: old},
        {q: new},
        jobs=[
            swap(swap(job, 0, encode([1, "regen:sqlx", ["**"], None])), 4, [q.encode()])
        ],
    )


def outputs(tool, temp, fixture, observed):
    """Sign a fresh generator job against the projected Tree. The earlier
    dispatch is a separate CheckSettlementMachine premise of this probe."""
    from .content_fixtures import observation, preimage, witnesses
    from .log_fixtures import FixtureKey, named, pack, incarnation
    from .log_bytes import Signatures, index
    from .receipt_vectors import augmented, observations, request_sample
    from .release_cuts import sequence

    start, _, reader = sequence(fixture, observed)
    cut, old = start[6], start[7][2]
    _, members, _, _ = observations(fixture)
    wire, vk, prior, [old_pack], epoch, now = old
    repo, tag, (old_sid, original, _, old_rid, _, _) = w.canonical(wire)
    _, rows = index(old_pack)
    payload = w.canonical(w.canonical(rows[(*old_rid, 9)])[0])
    lease = w.canonical(w.canonical(rows[(*old_sid, 8)])[0])[2]
    initial = w.canonical(rows[(*lease[4], 11)])
    name = "regen:sqlx"
    gen = "gen:catalog"
    p = ".sqlx/query-abc.json"
    app = payload[18].items[0][1][1]
    result = swap(app, 4, "metadata")
    output = encode([0, [*result[:3], False, result[3]]])
    spec = encode(swap(initial, 1, name))
    spec_id = named("check-spec", spec)
    lease = swap(lease, 4, spec_id)
    body = encode(swap(swap(swap(payload, 3, name), 4, spec_id), 18, {p: [0, result]}))
    rid = named("receipt", body)
    who = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
    verified = Signatures(tool, temp)
    verified.enroll(who.kid, who.vk)
    require(encode(who.vk) == vk and original[5] == who.kid, "generator signer")
    signed = [body, who.sign("receipt", body)]
    verified.verify("receipt", body, who.kid, signed[1])
    cfg = w.canonical(members[(*cut[2], 13)])
    checks = dict(cfg[5].items)
    checks[name] = swap(checks[original[2]], 0, spec_id)
    branch = dict(cfg[7].items)["main"]
    current = swap(
        swap(swap(cfg, 5, checks), 6, {gen: [1, name, [".sqlx/**"], None]}),
        7,
        {"main": swap(branch, 10, [gen])},
    )
    for k in (1, 0, 2):
        origin = [repo, k, name, 100 + k, *original[4:]]
        origin[6] = named("job-req", encode([1, *origin[:3], *lease]))
        msg = encode([1, origin, lease, [0, signed]])
        sig = who.sign("settlement", msg)
        verified.verify("settlement", msg, who.kid, sig)
        sid = named("settlement", msg)
        values = [
            (payload[9], 10, rows[(*payload[9], 10)]),
            (payload[13], 12, rows[(*payload[13], 12)]),
            (sid, 8, encode([msg, sig])),
            (rid, 9, encode(signed)),
            (spec_id, 11, spec),
        ]
        data, meta = pack(repo, incarnation(1, 930 + k), values)
        index(data)
        entry = encode([repo, tag, [sid, origin, 0, rid, None, [meta]]])
        evt = [entry, vk, prior, [data], epoch, now]
        samples = [
            *reader[2],
            *witnesses(data),
            request_sample(origin, lease),
        ]
        samples.extend(observation(1, preimage(kind, raw)) for _, kind, raw in values)
        ready = [
            prior + [[encode(meta), data]],
            reader[1],
            samples,
            *reader[3:5],
            [verified.observed[0][1][5], verified.observed[-1][1][5]],
        ]

        def probe(
            want,
            policy=current,
            generator=gen,
            target=p,
            file=output,
            branch_name="main",
            e=evt,
            source=ready,
        ):
            d, src = augmented(source, 13, policy, 950)
            c = swap(swap(cut, 1, name.encode()), 2, d)
            return (
                333,
                [
                    branch_name.encode(),
                    generator.encode(),
                    c,
                    e,
                    target.encode(),
                    file,
                    src,
                ],
                want,
            )

        yield probe(k == 1)
        if k != 1:
            continue
        yield probe(False, generator="gen:other")
        yield probe(False, branch_name="other")
        yield probe(False, target="outside/query-abc.json")
        yield probe(False, target=".sqlx/other.json")
        yield probe(False, file=encode([0, [*result[:3], True, result[3]]]))
        yield probe(False, file=encode([0, [*result[:3], False, result[3] + 1]]))
        yield probe(False, file=encode([1, [b"target"]]))
        yield probe(False, policy=swap(current, 6, {}))
        yield probe(False, policy=swap(current, 7, {"main": branch}))
        yield probe(
            False, policy=swap(current, 6, {gen: [1, original[2], [".sqlx/**"], None]})
        )
        yield probe(
            False, policy=swap(current, 6, {gen: [1, name, ["**", "!.sqlx/**"], None]})
        )
        yield probe(False, e=swap(evt, 3, []))
        yield probe(False, source=swap(ready, 5, ready[5][1:]))
        yield probe(False, source=swap(ready, 5, ready[5][:1]))
        yield probe(False, source=swap(ready, 1, [result[0]]))

    # Pin all four graph roles to actual protected receipt outputs. A
    # fixture supplies the parsed file pair as in the direct residual probe.
    for fmt, path, manifest in (
        (0, "Cargo.lock", "Cargo.toml"),
        (1, "bun.lock", "package.json"),
    ):
        policy = swap(current, 6, {gen: [2, name, [path], fmt]})
        cfg_id, _ = augmented(reader, 13, policy, 970 + fmt)
        ctx = swap(swap(cut, 1, name.encode()), 2, cfg_id)
        workspace = [0, ["workspace", "2", manifest]]
        local = "local:9:workspace:1:2:" + manifest
        lib = [1, ["dep", "1", "sparse+example", "sum"]]
        pin = "ext:3:dep:1:1:14:sparse+example:sum"
        prior_graph = encode([1, fmt, [1, bytes(32)], [workspace], [], [local]])
        final_graph = encode(
            [1, fmt, result[0], [workspace, lib], [[local, pin, 0]], sorted([local, pin])]
        )
        raws = [prior_graph, final_graph]
        content = [observation(1, bs) for bs in raws]
        blobs = [([1, obs[2]], 3, bs) for obs, bs in zip(content, raws, strict=True)]
        dp, dm = pack(repo, incarnation(1, 980 + fmt), blobs)

        def output_artifact(i):
            d = blobs[i][0]
            return [0, [d, d, False, len(raws[i]), "graph", {}]]

        roles = ("prior", "approved", "base", "cand")
        keys = [f"__wvn_lockgraph/{path}/{role}" for role in roles]
        artifacts = {
            path: [0, result],
            **{key: output_artifact(i % 2) for i, key in enumerate(keys)},
        }
        empty = [1, bytes(32)]
        before_entry = [0, [empty, empty, False, False, 0]]
        before = {manifest: before_entry, path: before_entry}
        after = {manifest: before_entry, path: w.canonical(output)}
        space = [encode(workspace), manifest.encode(), encode(before_entry)]
        for trial, drop in enumerate([None, *keys, "swap", "extra"]):
            arts = artifacts.copy()
            if drop == "swap":
                arts[keys[0]], arts[keys[1]] = arts[keys[1]], arts[keys[0]]
            elif drop == "extra":
                arts[keys[1]] = output_artifact(0)
            elif drop:
                del arts[drop]
            rec = encode(swap(w.canonical(body), 18, arts))
            signed_rec = [rec, who.sign("receipt", rec)]
            verified.verify("receipt", rec, who.kid, signed_rec[1])
            job = [repo, 1, name, 400 + 10 * fmt + trial, *original[4:]]
            job[6] = named("job-req", encode([1, *job[:3], *lease]))
            attempt = encode([1, job, lease, [0, signed_rec]])
            stamp = who.sign("settlement", attempt)
            verified.verify("settlement", attempt, who.kid, stamp)
            ack = named("settlement", attempt)
            rid2 = named("receipt", rec)
            items = [
                *values[:2],
                (ack, 8, encode([attempt, stamp])),
                (rid2, 9, encode(signed_rec)),
                values[4],
            ]
            data2, meta2 = pack(repo, incarnation(1, 1000 + 10 * fmt + trial), items)
            index(data2)
            evt2 = [
                encode([repo, tag, [ack, job, 0, rid2, None, [meta2, dm]]]),
                vk,
                prior,
                [data2, dp],
                epoch,
                now,
            ]
            new_samples = [
                *reader[2],
                *witnesses(dp),
                *witnesses(data2),
                *content,
                request_sample(job, lease),
            ]
            new_samples.extend(observation(1, preimage(z, raw)) for _, z, raw in items)
            view = [
                [*prior, [encode(meta2), data2], [encode(dm), dp]],
                reader[1],
                new_samples,
                *reader[3:5],
                [i[1][5] for i in verified.observed[-2:]],
            ]
            cfg2, sources = augmented(view, 13, policy, 970 + fmt)
            require(cfg_id == cfg2, "generator policy")

            def verify(
                want, *, packs=sources, trees=after, nodes=(space,), slot=evt2, p=path,
                cuts=(before, after, before)
            ):
                return (
                    365,
                    [
                        b"main",
                        gen.encode(),
                        ctx,
                        slot,
                        encode(before),
                        encode(trees),
                        [encode(rows) for rows in cuts],
                        p.encode(),
                        list(nodes),
                        packs,
                    ],
                    want,
                )

            yield verify(drop is None)
            if drop is None:
                yield verify(False, nodes=())
                yield verify(False, cuts=(before, after))
                for i in range(3):
                    roles = [before, after, before]
                    yield verify(False, cuts=swap(roles, i, after if i != 1 else before))
                    yield verify(False, cuts=swap(roles, i, {}))
                yield verify(False, p="other/" + path)
                yield verify(False, trees={**after, manifest: after[path]})
                yield verify(False, trees=before)
                yield verify(
                    False, packs=swap(sources, 0, [p for p in sources[0] if p[1] != dp])
                )
                yield verify(False, slot=swap(evt2, 3, [data2]))
                yield verify(False, packs=swap(sources, 5, sources[5][:-1]))
                for d, _, _ in blobs:
                    yield verify(False, packs=swap(sources, 1, [d]))


def irreversible(fixture):
    """0 excludes a path, 1 lacks a binding, 2 has no known Tier 3 overlap."""
    from .core_vectors import effect

    retry = fixture.extensions["retry"]
    entry = w.canonical(retry.frames[16])[3][0]
    op = entry[2][1][8]
    never = w.canonical(retry.frames[17])[3][0]
    replacement = w.canonical(retry.frames[18])[3][0]
    path = "docs/history.md"

    def key(ref=op, repo="acme", target=path):
        state = effect(repo)
        state[2][1][0][3] = target
        state[2][1][3] = ref
        require(w.entry(state), "effect key")
        return state

    def trial(want, p=path, *es):
        return 366, [b"acme", [encode(e) for e in es], p.encode()], want

    for p in (
        ".wvn/x.md",
        "deep/.wvn/policy.cbor",
        "migrations/readme.md",
        "m/migrations/new.md",
        "schema.sql",
        "deep/table.Sql",
    ):
        yield trial(0, p)
        yield trial(0, p, entry)
    for p in (
        "migrations_notes.md",
        "query.sqlx",
        ".sqlx/query.sql",
        "deep/.sqlx/query.SQL",
        path,
    ):
        yield trial(2, p)
        yield trial(1, p, entry)
    # No residual diff must not turn a universal path check into a
    # vacuous approval when an operation still lacks its state key.
    for rows, ok in [
        ([], True),
        ([entry], False),
        ([key()], True),
        ([entry, key()], True),
        ([entry, key(None)], False),
        ([entry, key(repo="other")], False),
        ([entry, key([1, bytes(32)])], False),
        ([entry, key(), entry], True),
        ([entry, never], True),
        ([entry, never, replacement], False),
        ([entry, never, replacement, key()], True),
        ([replacement, never], False),
    ]:
        yield 386, [b"acme", [encode(e) for e in rows]], ok
    yield trial(2, path, entry, never)
    yield trial(1, path, entry, never, replacement)
    for k in (0, 1, 2):
        changed = swap(never, 2, swap(never[2], 2, k))
        if k == 0:
            changed[2][3] = [1, bytes(32)]
        yield trial(1, path, entry, changed)
    for i, val in enumerate((
        "payroll", 2, "other", 12000, "other", [1, bytes(32)], [1, bytes(32)], 12345,
    )):
        changed = swap(never, 2, swap(never[2], 1, swap(never[2][1], i, val)))
        yield trial(None if i == 0 else 1, path, entry, changed)
    yield trial(0, path, key())
    yield trial(0, path, key(None))
    yield trial(0, path, entry, key())
    yield trial(0, path, key(), entry)
    yield trial(2, path, key(repo="other"))
    yield trial(1, path, entry, key(repo="other"))
    yield trial(2, path, entry, key(target="docs/other.md"))
    yield trial(1, path, entry, key(None, target="docs/other.md"))
    yield trial(1, path, entry, key([1, bytes(32)], target="docs/other.md"))
    yield trial(
        1,
        path,
        entry,
        w.canonical(retry.frames[17])[3][0],
        w.canonical(retry.frames[18])[3][0],
    )
    invalid = key()
    invalid[2][1][0][0] = "other"
    yield trial(None, path, invalid)
    yield trial(None, path, swap(entry, 0, "other"))


def carry_cases():
    """Each input carries physical Packs. Derive and index the compiled
    policy separately from the Tree file and recheck all three merge
    inputs before comparing the projected Tree to the candidate.
    """
    from .log_fixtures import pack, incarnation
    from .content_fixtures import GEAR, observation, preimage, witnesses

    raw = b"start\nbody\nlast\n"
    left = b"mine\nbody\nlast\n"
    right = b"start\nbody\ntheirs\n"
    merged = b"mine\nbody\ntheirs\n"
    better = b"improved\nbody\ntheirs\n"

    def example(
        expected,
        *,
        name="guide.md",
        approved=left,
        old=raw,
        onto=right,
        projected=merged,
        candidate=better,
        driver=False,
        extra=False,
        enabled=True,
        mode=None,
        missing=None,
        erased=None,
        foreign=False,
        wrong=False,
        path=None,
        alg=1,
    ):
        facts = {}
        frames = {}

        def add(kind, payload):
            obs = observation(alg, preimage(kind, payload))
            facts[obs[1]] = obs
            key = [alg, obs[2]]
            frames[tuple(key)] = (key, kind, payload)
            return key

        def tree(items):
            return add(1, encode([1, False, False, sorted(items)]))

        def file(data, exe=False):
            blob = add(3, data)
            return [0, [blob, blob, False, exe, len(data)]]

        def subnode(x):
            return [2, [x, False, False]]

        allow = ["ast:markdown_docs_only"] if enabled else []
        check = "smoke:guide"
        known = add(3, b"driver input")
        spec = add(
            11,
            encode(
                [
                    1,
                    check,
                    ["true"],
                    False,
                    False,
                    False,
                    False,
                    {name if driver else "run": [known, False]},
                    [],
                    None,
                    0,
                ]
            ),
        )
        cfg = [
            1,
            [0],
            1,
            [],
            [],
            {check: [spec, "linux", 1, ["native"], [known], None, None]},
            {},
            {"main": [False, False, 8, 4, 0, [0, 1, 2], False, False, [], [], allow]},
            {},
            [],
            [],
        ]
        policy = encode(cfg)
        pid = add(13, policy)
        subtree = tree([["policy.cbor", file(policy)]])
        roots = []
        blobs = []
        for i, value in enumerate((old, approved, onto, projected, candidate)):
            leaves = [[".wvn", subnode(subtree)]]
            if value is not None:
                leaf = file(value, mode == i)
                blobs.append(leaf[1][0])
                if path is not None:
                    leaf = subnode(tree([[name, leaf]]))
                leaves.append([path or name, leaf])
            else:
                blobs.append(None)
            if extra and i == 4:
                leaves.append(["src.rs", file(b"new code")])
            roots.append(tree(leaves))
        ids = [d for d, k, _ in frames.values() if k == 1]
        sources = []
        for p, is_data in enumerate((True, False)):
            items = [
                row
                for row in frames.values()
                if (row[1] == 3) == is_data and row[1] != missing
            ]
            if not items:
                continue
            data, meta = pack("acme", incarnation(1, 770 + p), items, alg=alg)
            sources.append([encode(meta), data])
            for obs in witnesses(data):
                facts[obs[1]] = obs
        live = [
            sources,
            [] if erased is None else [blobs[erased]],
            list(facts.values()),
            [],
            GEAR,
            [],
        ]
        return (
            355,
            [
                b"acme",
                b"main",
                known if wrong else pid,
                roots,
                ids,
                [name.encode()] if foreign else [],
                live,
            ],
            expected,
        )

    for alg in (1, 2, 3):
        yield example(True, alg=alg)
        yield example(True, candidate=merged, enabled=False, alg=alg)
        yield example(True, old=None, approved=None, projected=right, alg=alg)
        yield example(True, approved=raw, projected=right, alg=alg)
        yield example(True, onto=raw, projected=left, alg=alg)
        yield example(True, onto=left, projected=left, alg=alg)
        yield example(False, projected=left, alg=alg)
        yield example(False, onto=better, alg=alg)
        yield example(False, projected=b"forged\n", alg=alg)
        yield example(False, candidate=None, alg=alg)
        yield example(False, approved=None, alg=alg)
        yield example(False, old=None, alg=alg)
        yield example(False, projected=None, alg=alg)
        yield example(False, driver=True, alg=alg)
        yield example(False, foreign=True, alg=alg)
        yield example(False, extra=True, alg=alg)
        yield example(False, wrong=True, alg=alg)
        yield example(False, enabled=False, alg=alg)
        for k in (3, 11, 13):
            yield example(False, missing=k, alg=alg)
        for i in range(5):
            yield example(False, mode=i, alg=alg)
            yield example(False, erased=i, alg=alg)

    for name in ("notes.test.md", "AGENTS.md", "CLAUDE.md", "file.rs"):
        yield example(False, name=name)
    for path in ("tests", "__tests__", ".claude", ".github", ".codex", ".agents"):
        yield example(False, path=path)
    yield example(True, path="help")
    for path in (".cursor", "migrations"):
        yield example(False, path=path)
    for name in ("AGENTStips.md", "SKILLvariant.md", "copilothelp.md"):
        yield example(False, name=name)
    # PS-WIRE-VEC-01. The deletion moves below the conflicting edit.
    yield example(
        True,
        old=b"a\nb\na\na\na\n",
        approved=b"a\nb\na\na\n",
        onto=b"a\nb\ny\na\na\n",
        projected=b"a\nb\ny\na\n",
    )
    for fence in (
        b"~~~\ncode\n~~~\n",
        b"```\ncode\n",
        b"include_bytes!(x)\n",
        b"include_str!(x)\n",
    ):
        yield example(
            True,
            approved=left + fence,
            onto=raw,
            projected=left + fence,
            candidate=better + fence,
        )
        yield example(
            False,
            approved=left + fence,
            onto=raw,
            projected=left + fence,
            candidate=better,
        )
        yield example(False, candidate=better + fence)
    yield example(
        False, old=b"x\n", approved=b"y\nx\n", onto=b"y\n", projected=b"y\ny\n"
    )
    yield example(
        False, old=b"x\n", approved=b"y\n", onto=b"y\nx\n", projected=b"y\ny\n"
    )
