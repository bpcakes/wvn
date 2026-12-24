"""Submit at the authenticated proposal cut, including the first two actual slots."""

from copy import deepcopy

from . import core_wire as w, caller_vectors
from .receipt_vectors import tree_nodes
from .content_fixtures import GEAR, observation, preimage, witnesses
from .log_fixtures import incarnation, named, pack
from .wire import encode, require


def cases(signed, view, seeds, pairs, holder, verifier, rules):
    # Leave room for epoch 2 after the epoch 1 base Revision.
    view = [20000, *view[1:]]

    def witness(n, *changes, depth=0, alg=1):
        edits = [
            (1, n.to_bytes(16, "big")),
            (5, "user"),
            (11, 15),
            (12, [None]),
            (13, []),
            (14, 19900 + depth),
            (15, 21000 - depth),
        ]
        if depth:
            edits.extend([(2, [one]), (12, ["dst", "src", "z"])])
        return signed(depth, edits=edits + list(changes), alg=alg)

    a, b = witness(101), witness(102)
    one, two = [n.to_bytes(16, "big") for n in (101, 102)]
    child_id = (115).to_bytes(16, "big")
    chain = [a, witness(115, depth=1)]
    allowed = [witness(103, (12, ["dst", "src", "z"]))]
    denied = [witness(104, (13, ["dst"]))]
    deny_other = [witness(105, (13, ["untouched"]))]
    restricted = [
        witness(106, (5, "other")),
        witness(107, (6, 1)),
        witness(108, (7, "other")),
        witness(109, (8, "other")),
        witness(110, (9, "another")),
        witness(111, (10, ["payroll"])),
        witness(112, (11, 1)),
        witness(113, (12, ["dst"])),
        witness(114, (15, view[0])),
    ]
    repo = "acme"
    author = ["user", 0, "root", None, None, "thread", None, None]
    session = incarnation(2, 456)
    old_link = [1, [b"original"]]

    def example(
        *,
        alg=1,
        copy_path="src/a",
        with_data=True,
        mutate_sibling=False,
        no_origin=False,
        missing_reference=None,
        copy_dir=False,
        remove="",
        grant=(a,),
        expected=(one,),
        epoch=2,
        alias=False,
        conflict=False,
        occurrences=None,
        detached=False,
        pages=None,
        oversized=False,
        bad_heads=False,
        unmerged=False,
        pointer_len=16,
        wrong_prose=False,
        wrong_status=False,
        created=20000,
        reconcile=False,
        ancestors=0,
        divergent=False,
        tasks=False,
        unsalted=False,
    ):
        facts = {}

        def sample(n, msg):
            obs = observation(n, msg)
            facts[n, msg] = obs
            return [n, obs[-1]]

        def item(k, value, group):
            raw = value if k == 3 else encode(value)
            d = sample(alg, preimage(k, raw))
            if group is not None:
                group.append((d, k, raw))
            return d

        def emit(suffix, items):
            raw, meta = pack(repo, suffix, items, alg=alg)
            for a, x, y in witnesses(raw):
                facts[a, x] = [a, x, y]
            return raw, meta

        prior = []
        old_blobs = []
        first = item(3, encode([1, b"f" * 32, "first rev", [], [], []]), old_blobs)
        earlier, earlier_meta = emit(incarnation(1, 2), old_blobs)
        prior_intent = item(7, [1, first, [], None], prior)
        child = item(1, [1, False, False, [["a", old_link]]], prior)
        subtree = ["src", [2, [child, False, False]]]
        untouched = ["untouched", old_link]
        old_root = item(1, [1, False, False, [subtree, untouched]], prior)
        before = {
            "src/a": [1, [b"original", None]],
            "untouched": [1, [b"original", None]],
        }
        base = item(
            6,
            [
                1,
                repo,
                "c",
                None,
                [],
                [0, before],
                old_root,
                prior_intent,
                False,
                1,
                None,
                author,
                15,
            ],
            prior,
        )
        # A distinct base plus 64 parent_revisions can produce 65
        # unique DAG neighbors. Build all earlier kind-6 records.
        previous_ids = []
        for j in range(ancestors):
            previous_ids.append(
                item(
                    6,
                    [
                        1,
                        repo,
                        "c",
                        base,
                        previous_ids[-1:],
                        [0, {}],
                        old_root,
                        prior_intent,
                        False,
                        1,
                        None,
                        author,
                        16 + j,
                    ],
                    prior,
                )
            )
        known = [base, *previous_ids]
        old, meta = emit(incarnation(1, 1), prior)
        new, files = [], []
        file = b"linked content"
        blob = item(3, file, files)
        pointer = item(3, b"p" * pointer_len, files)
        trace = item(
            3, encode([1, b"t" * 32, b"trace"]) if not unsalted else b"trace", files
        )
        prose = item(
            3,
            encode([1, b"p" * 32, "" if wrong_prose else "add copy", [], [], []]),
            files,
        )
        intent = [1, prose, [["tracker", "a-1"]] if tasks else [], trace]
        descr = item(
            3, encode([1, b"d" * 32, "e" * (65537 if oversized else 65536)]), files
        )
        why = item(7, intent, new)
        source = base if not no_origin else why
        dest = [1, [b"original", [source, "src" if copy_dir else copy_path]]]
        fields = [blob, blob, False, False, len(file)]
        edits = {"dst": dest, "z": [0, [*fields, None, pointer]]}
        target = [["dst", old_link], subtree, untouched, ["z", [0, fields]]]
        if conflict:
            # The positive File and the optional base use separate BlobIds.
            second = b"old conflict"
            previous = item(3, second, files)
            prev_term = [0, [previous, previous, False, False, len(second)]]
            left = [[0, fields], ["c", base, 1, "slot"]]
            right = [old_link, ["c", base, 1, "slot"]]
            sides = [left, right]
            # One term can carry several origins. Also retain equal
            # (term, origin) pairs at different indices.
            if occurrences:
                second_origin = [left[0], ["c", base, 2, "other"]]
                sides = [left, left, second_origin]
                if occurrences in (16, 17):
                    sides += [second_origin] * (occurrences - 3)
            c = [prev_term, sorted(sides, key=encode)]
            edits["z"] = [3, c]
            actual = deepcopy(c)
            if occurrences == "dedup":
                actual[1].remove(left)
            elif occurrences == "rewrite":
                actual[1].remove(left)
                actual[1].append(second_origin)
                actual[1].sort(key=encode)
            elif occurrences == "unordered":
                actual[1].reverse()
            target[-1] = ["z", [4, actual]]
        if mutate_sibling:
            target[2] = ["untouched", [1, [b"changed"]]]
        root = item(1, [1, conflict, False, target], new)
        heads = [base]
        parents = [] if unmerged else heads
        if ancestors:
            heads = sorted(
                previous_ids[-2:] if divergent else previous_ids[-1:], key=encode
            )
            parents = previous_ids
        origin = 4 if reconcile else 1
        if pages is None:
            delta = [0, edits]
        else:
            left = {"z": edits["z"]}
            right = {"dst": edits["dst"]}
            if pages == "raw_order":
                left, right = right, left
            if pages == "conflict":
                right["DST"] = edits["dst"]
            if pages == "dupe":
                right.update(left)
            if pages == "ancestor":
                right["dst/a"] = edits["dst"]
            if pages == "missing":
                left = {}
            pages0 = [
                item(15, [1, 0, left], new),
                item(15, [1, 0 if pages == "index" else 1, right], new),
            ]
            if pages == "ok":
                new.pop()
                new.pop()
                pages0 = [item(15, [1, 0, edits], new)]
            if pages == "detached":
                new.pop()
            if pages == "reversed":
                pages0.reverse()
            delta = [1, pages0]
        rev = [
            1,
            repo,
            "c",
            base,
            parents,
            delta,
            root,
            why,
            False,
            origin,
            descr,
            author,
            created,
        ]
        result = item(6, rev, new)
        tree_pack, tree_meta = emit(incarnation(epoch, 2), new)
        if missing_reference is not None:
            del files[missing_reference]
        data_pack, data_meta = emit(incarnation(epoch, 2 if alias else 3), files)
        divergent = unmerged and not bad_heads
        post = sorted([base, result], key=encode) if divergent else [result]
        status = 2 if divergent != wrong_status else 1
        preimage_req = [1, repo, "c", result, root, why, heads, post, status, "call"]
        req = sample(alg, b"wvn-req-v1\0" + encode(preimage_req))
        added = [tree_meta]
        raws = [tree_pack]
        if detached:
            raws.append(data_pack)
        elif with_data:
            added.append(data_meta)
            raws.append(data_pack)
        msg = encode([1, repo, 10, "user", "root", "call", req])
        sig = holder.sign("caller-auth", msg)
        verifier.verify("caller-auth", msg, holder.kid, sig)
        chain = [[item[3], w.canonical(item[2])] for item in grant]
        uses = [item[-1] for item in grant] + [verifier.observed[-1][1][-1]]
        openings = [rules[t[3]] for t in grant]
        proof = [1, [chain, openings, sig]]
        request = encode([1, session, preimage_req, proof])
        slot = [
            repo,
            10,
            [*preimage_req[2:-1], added, "user", "root", "call", req, proof],
        ]
        require(
            (
                not grant
                or (
                    w.submit(w.canonical(request))
                    and w.entry(w.canonical(encode(slot)))
                )
            )
            and req == named("req", encode(preimage_req), alg),
            "publication binding",
        )
        refs = {
            "old": base,
            "subtree": child,
            "before": old_root,
            "file": blob,
            "ptr": pointer,
            "trace": trace,
            "intent": why,
            "prose": prose,
            "description": descr,
            "rev": result,
            "tree": root,
        }
        tombstones = [refs[remove]] if remove else []
        sources = [
            2,
            [[encode(earlier_meta), earlier], [encode(meta), old]],
            raws,
            tombstones,
            list(facts.values()),
            [],
            GEAR,
        ]
        custody = [
            session.encode(),
            2,
            19970,
            20010,
            20005,
            [m[0].encode() for m in added],
            heads,
        ]
        roots = [w.canonical(item[3])[1] for item in grant]
        live = caller_vectors.snapshot(view, seeds, roots, pairs, openings, alg)
        ctx = caller_vectors.cut(live, [], pairs[:1], [[pairs[0][0], b"issuer"]])
        context = [custody, ctx, known, known, [child, old_root], [child, root], []]
        args = [request, encode(slot), sources, context, uses]
        require(len(encode([1, 290, *args])) < 4 << 20, "publication probe")
        return [290, args, None if expected is None else list(expected)]

    original = example()
    alternate = example(grant=[b], expected=[two])
    require(
        w.canonical(original[1][0])[2] == w.canonical(alternate[1][0])[2]
        and original[1][1] != alternate[1][1]
        and original[1][2] == alternate[1][2],
        "caller chain is part of the slot",
    )
    yield original
    yield example(pointer_len=1024)
    for count in (17, 64, 65):
        yield example(ancestors=count, expected=(one,) if count <= 64 else None)
    yield example(ancestors=4, divergent=True, reconcile=True)
    yield example(ancestors=4, divergent=True, expected=None)
    yield example(unmerged=True, wrong_status=True)
    yield example(unmerged=True)
    yield example(pages="ok")
    for name in (
        "conflict",
        "dupe",
        "ancestor",
        "missing",
        "index",
        "reversed",
        "underfilled",
        "raw_order",
        "detached",
    ):
        yield example(pages=name, expected=None)
    for opts in (
        dict(created=20001),
        dict(created=0),
        dict(pointer_len=1025),
        dict(oversized=True),
        dict(wrong_prose=True),
        dict(unmerged=True, bad_heads=True),
        dict(wrong_status=True),
        dict(reconcile=True),
    ):
        yield example(**opts, expected=None)
    yield alternate
    yield example(grant=chain, expected=[one, child_id])
    yield example(alg=2, grant=[witness(101, alg=2)])
    yield example(alg=3, grant=[witness(101, alg=3)])
    yield example(alg=2, expected=None)
    yield example(unsalted=True, expected=None)
    yield example(tasks=True, expected=None)
    yield example(tasks=True, grant=[witness(101, (11, 143))])
    yield example(alg=3, expected=None)
    yield example(grant=allowed, expected=[(103).to_bytes(16, "big")])
    yield example(grant=deny_other, expected=[(105).to_bytes(16, "big")])
    # CopyInfo reads src/a in this Repository. Only dst and z change.
    for n, rule in ((116, (13, ["src/a"])), (117, (12, ["dst", "z"]))):
        yield example(grant=[witness(n, rule)], expected=[n.to_bytes(16, "big")])
    for grant in (
        [],
        denied,
        [chain[-1]],
        list(reversed(chain)),
        [a, a],
        *([g] for g in restricted),
    ):
        yield example(grant=grant, expected=None)

    for grant, token, expected in (
        ([a], one, None),
        ([b], one, [two]),
        (chain, one, None),
        (chain, child_id, None),
    ):
        case = example(grant=grant, expected=expected)
        case[1][3][1][0][0][3] = [token]
        yield case
    for changes in (
        dict(mutate_sibling=True),
        dict(copy_path="src/b"),
        dict(copy_dir=True),
        dict(no_origin=True),
        dict(with_data=False),
        dict(alias=True),
        dict(epoch=1),
        *(dict(missing_reference=i) for i in range(5)),
    ):
        yield example(**changes, expected=None)
    yield example(conflict=True)
    yield example(conflict=True, occurrences="same")
    yield example(conflict=True, occurrences=16, pages="ok")
    for mode in ("dedup", "rewrite", "unordered", 17):
        yield example(conflict=True, occurrences=mode, expected=None)
    for k in (0, 2, 3, 5):
        yield example(conflict=True, missing_reference=k, expected=None)
    yield example(detached=True, expected=None)
    # Include corrupt cuts that attempt to tombstone structural roles.
    for reason in (
        "old",
        "subtree",
        "before",
        "file",
        "ptr",
        "trace",
        "intent",
        "prose",
        "description",
        "rev",
        "tree",
    ):
        yield example(remove=reason, expected=None)

    def change(path, value):
        case = deepcopy(original)
        case[2] = None
        field = case[1]
        for k in path[:-1]:
            field = field[k]
        field[path[-1]] = value
        return case

    yield change([4], [])
    for row in original[1][4]:
        yield change([4], [row])
    yield change([3, 1, 4], [])
    yield change([0], encode([1, "pub_a"]))
    yield change([1], original[1][1][:-1])
    for key in (1, 2, 4):
        yield change([2, key], [])
    yield change([2, 0], 3)
    for key in (2, 3, 4, 5):
        yield change([3, key], [])
    for key, value in (
        (0, b"missing"),
        (1, 1),
        (2, 20001),
        (3, 20000),
        (4, 20010),
        (5, []),
        (6, []),
    ):
        yield change([3, 0, key], value)
    for field in (1, 2):
        case = change([3, 1, 0, 0, field], [])
        yield case
    # Keep the host inside its lease when checking only journal expiry.
    case = change([3, 1, 0, 0, 0], 20010)
    yield case
    case = deepcopy(original)
    case[1][3][1][0][0][0] = 20009
    yield case
    case = deepcopy(original)
    case[1][3][0][-2].pop()
    case[2] = None
    yield case


def at_cut(tool, temp, fixture):
    """First submissions by both the rotated Lead and the genesis principal."""
    from .log_bytes import Signatures, index

    check = Signatures(tool, temp)
    first = w.canonical(fixture.frames[0])[3][0][2]
    lead = w.canonical(w.canonical(fixture.frames[3])[3][0][2][0][0])[-1][1]
    require(lead[0] == [0, "usr_bob"], "rotated Lead key")
    roster = {"usr_bob": (0, *lead[1], 2), first[0]: (*first[1:4], 0)}
    media = {m[0]: raw for m, raw in zip(fixture.catalog, fixture.packs, strict=True)}
    slots = w.canonical(fixture.frames[4])[3]
    for j, entry in enumerate(slots):
        repo, tag, fields = entry
        who = fields[8]
        kind, kid, key, role = roster[who]
        check.enroll(kid, key)
        require(
            tag == 10 and fields[4] == [] and fields[8:10] == [who, who],
            "first publication",
        )
        data = [media[m[0]] for m in fields[7]]
        samples = []
        members = {
            k: raw for p in data for k, raw in index(p, codec=samples)[1].items()
        }
        cold = fixture.requests[fields[-3]]
        session = incarnation(1, 3001 + j)
        req = encode([1, session, w.canonical(cold), fields[-1]])
        require(
            fields[-2] == named("req", cold) and w.submit(w.canonical(req)),
            "canonical request",
        )
        facts = [obs for p in data for obs in witnesses(p)]
        for (alg, _, k), raw in members.items():
            facts.append(observation(alg, preimage(k, raw)))
            if k == 2:
                _, d, _, chunks = w.canonical(raw)
                facts.append(
                    observation(d[0], b"".join(members[(*p, 4)] for p, _ in chunks))
                )
        facts.append(observation(1, b"wvn-req-v1\0" + cold))
        sources = [1, [], data, [], facts, samples, GEAR]
        custody = [
            session.encode(),
            1,
            1100,
            1500,
            1200,
            [m[0].encode() for m in fields[7]],
            [],
        ]
        live = caller_vectors.snapshot(
            [1210, [], [[who.encode(), kind]], [], []], {}, [], [[kid, key]]
        )
        ctx = caller_vectors.cut(
            live, [[who.encode(), kid]], [[kid, key]], [], roles=[[who.encode(), role]]
        )
        state = [custody, ctx, [], [], [], tree_nodes(members, fields[2]), []]
        which, (pk, sig) = fields[-1]
        require(which == 0 and pk == kid, "direct caller link")
        check.verify("caller-auth", encode([1, repo, tag, *fields[-5:-1]]), pk, sig)
        uses = [check.observed[-1][1][-1]]
        args = [req, encode(entry), sources, state, uses]
        require(len(encode([1, 290, *args])) < 4 << 20, "real slot transport")
        yield 290, args, []
        for keys, value in [
            ([4], []),
            ([3, 1, 0, 3], []),
            ([3, 1, 0, 0, 2], []),
            ([3, 0, 3], 1210),
            ([3, 0, 1], 2),
            ([2, 4], facts[:-1]),
            ([2, 2], [media[m[0]] for m in slots[1 - j][2][7]]),
            ([0], encode([1, fields[-3]])),
            ([1], encode(slots[1 - j])),
        ]:
            changed = deepcopy(args)
            at = changed
            for k in keys[:-1]:
                at = at[k]
            at[keys[-1]] = value
            yield 290, changed, None
        if repo == "acme":
            from .log_fixtures import digest

            # Repack the authenticated members under a fresh physical key.
            # The caller still signs the same request and Tree. Omitting
            # just kind 13 must prevent admission even with kind 3 intact.
            changed = deepcopy(args)
            new_entry = deepcopy(entry)
            indexed = next((k, b) for k, b in members.items() if k[2] == 13)
            (alg, mid, _), policy = indexed
            k = [alg, mid]
            blob = digest(policy, alg)
            require(members[(*blob, 3)] == policy, "compiled policy file")
            for n, raw in enumerate(data):
                directory = index(raw)[1]
                if (*k, 13) not in directory:
                    continue
                replacement, fresh = pack(
                    repo,
                    incarnation(1, 930),
                    [
                        ([a, d], kind, value)
                        for (a, d, kind), value in directory.items()
                        if kind != 13
                    ],
                )
                changed[2][2][n] = replacement
                changed[2][4].extend(witnesses(replacement))
                changed[3][0][5][n] = fresh[0].encode()
                new_entry[-1][7][n] = fresh
            changed[1] = encode(new_entry)
            require(changed[1] != args[1], "dropped only the policy index")
            yield 290, changed, None
            # Same boundary with actual members and explicit before/after
            # paths. A missing compiled policy selects the bootstrap.
            ps = [
                [[encode(m), p] for m, p in zip(fields[7], data, strict=True)],
                [],
                facts,
                samples,
                GEAR,
                [],
            ]
            source, compiled = ".wvn/policy.toml", ".wvn/policy.cbor"

            def regular(d, n):
                return [0, [d, d, False, False, n]]

            current = {compiled: regular(blob, len(policy))}
            text = {source: regular(digest(b"v = 1"), 5)}
            prior = {compiled: regular(digest(b"prior"), 5)}
            executable = deepcopy(current)
            executable[compiled][1][3] = True
            too_long = deepcopy(current)
            too_long[compiled][1][4] += 1
            for before, after, want in (
                ({}, {}, []),
                ({}, current, [k]),
                (prior, {}, []),
                ({}, text, None),
                ({}, text | current, [k]),
                (current, current | text, [k]),
                (current | text, current, [k]),
                (
                    current | {source: regular(digest(b"v = 1 # f"), 9)},
                    current | text,
                    [k],
                ),
                (current, current | {source: [0, [blob, blob, True, False, 8]]}, None),
                (current, current | {source: [0, [blob, blob, False, True, 8]]}, None),
                (current | text, {}, []),
                (prior | text, current, [k]),
                (current | text, current | text, [k]),
                (prior | text, current | text, None),
                (prior | {source: regular(digest(b"v = 0"), 5)}, current | text, [k]),
                (prior | {source: regular(digest(b"v = 0"), 5)}, current, [k]),
                ({}, executable, None),
                ({}, too_long, None),
                ({}, {compiled: [1, [b"redirect"]]}, None),
                ({}, {compiled + "/child": current[compiled]}, None),
                ({}, {".wvn": [1, [b"other"]]}, []),
            ):
                yield 346, [repo.encode(), alg, ps, encode(before), encode(after)], want
            for bad_alg, removed in ((alg, [blob]), (alg, [k]), (2, [])):
                altered = [ps[0], removed, *ps[2:]]
                yield (
                    346,
                    [repo.encode(), bad_alg, altered, encode({}), encode(current)],
                    None,
                )
        for a, d, k in members:
            if k not in (1, 2, 3, 4, 5, 6, 7, 15):
                continue
            if k == 3 and d not in b"".join(
                members[key] for key in members if key[2] in (1, 6, 7, 15)
            ):
                continue
            changed = deepcopy(args)
            changed[2][3] = [[a, d]]
            yield 290, changed, None


def policy_history(fixture):
    """Cover both actual tag 17 items, then vary the earlier Change graph."""
    from .receipt_vectors import observations
    from .log_fixtures import digest

    prefix = list(fixture.frames[:8])
    after = prefix + [fixture.frames[8]]
    for entry in w.canonical(fixture.frames[8])[3]:
        repo, _, body = entry
        item = body[1][5][0]
        vote = item[1][0]
        signed = w.canonical(vote)
        approved, actor, sponsor, thread = (
            signed[4],
            signed[7].encode(),
            signed[8].encode(),
            signed[10].encode(),
        )
        raw = encode(entry)
        packs, members, samples, codec = observations(fixture, repo)
        reader = [
            list(map(list, packs.items())),
            [],
            list(samples.values()),
            codec,
            GEAR,
            [],
        ]
        nodes = tree_nodes(members, item[4])
        # Sources are real signed cuts. Vary only the supplied position,
        # record, or availability of a required authenticated header.
        for history, ordinal, n, expect in (
            (prefix, 5, 0, True),
            (prefix[:6], 5, 0, True),
            (prefix, 4, 0, None),
            (prefix, 6, 0, None),
            (prefix, 5, 1, None),
            (after, 5, 0, None),
            (prefix[1:], 5, 0, None),
        ):
            yield 369, [history, ordinal, raw, n, reader], expect
        yield 369, [prefix, 5, raw, 0, [[], *reader[1:]]], None
        yield 369, [prefix, 5, raw, 0, [reader[0], [approved], *reader[2:]]], None

        # The role guard sees the pre-rewrite prefix. General Pack
        # admission still checks the requested members and their roles.
        def protected(history, targets, verdict, trees=nodes):
            return 370, [history, repo.encode(), trees, targets, reader], verdict

        other = digest(b"unrelated")
        yield protected(after, [other], True)
        yield protected(after, [], True)
        yield protected(after, [other], False, [])
        if repo == "acme":
            (desc,) = [
                p
                for name, p in w.canonical(members[(*item[4], 1)])[3]
                if name == ".wvn"
            ]
            directory = desc[1][0]
            key = dict(w.canonical(members[(*directory, 1)])[3])["policy.cbor"][1][0]
            require(
                members[(*key, 3)] == members[(*body[1][4], 13)],
                "duplicate policy roles",
            )
            yield protected(prefix, [key], True)
            yield protected(after, [key], False)
            yield protected(after, [other, key], False)
            yield protected(list(fixture.frames), [key], False)
            yield protected(list(fixture.frames), [other], True)
            yield protected(after, [], False, nodes[-1:])

        # Projected facts for the same Change, in prefix order. A sibling
        # or a disconnected author still contributes to the exclusion.
        person = [b"author", b"owner", b"thread"]
        d0, d1, d2, d3 = (digest(bytes([i])) for i in range(4))
        first = [approved, [], person]
        sibling = [d0, [], person]
        links = [first, sibling, [d1, [approved], None], [d2, [d0, d1], None]]

        def review(xs, expected, n=1, head=d2):
            return 369, [vote, n, xs, head], expected

        yield review(links, True)
        yield review(links, None, 0)
        yield review(links, None, len(links) + 1)
        yield review(links, None, head=d0)
        yield review(links, None, head=d3)
        yield review(links[:2] + links[3:] + links[2:3], None)
        yield review(links + [[approved]], None)
        yield review(links + [[d2]], None)
        yield review(links + [[d3]], True)
        yield review(links + [[d3, [d2], None]], True, head=d3)
        yield review(links + [[d3, [d0], None]], None, head=d3)
        for pos in range(4):
            for field, value in enumerate((actor, sponsor, thread)):
                changed = deepcopy(links)
                who = person.copy()
                who[field] = value
                changed[pos][2] = who
                yield review(changed, False if field == 1 else None)
