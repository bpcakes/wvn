"""PS-WIRE-TOK-01 and PS-WIRE-POL-01. Every supplied claim uses its own
test signature. An authentic signature alone does not grant the request.
"""

from . import core_wire as w, caller_vectors
from .log_bytes import Signatures
from .log_fixtures import FixtureKey, named, xof
from .wire import encode, require


def waiver_cases(verifier, keys):
    from .content_fixtures import observation
    from .receipt_vectors import swap

    d = [1, bytes(32)]
    base = [
        1,
        [4],
        2,
        [],
        [],
        {"check": [d, "linux", 1, ["main"], [d], 30, 1]},
        {},
        {"main": [False, False, 4, 2, 1, [2], True, True, ["check"], ["check"], []]},
        {},
        [],
        [],
    ]
    policy = [encode(base), encode(swap(base, 2, 3))]
    observations = [observation(1, b"wvn-policy-v1\0" + raw) for raw in policy]
    first, last = [[op[0], op[2]] for op in observations]
    tip = [1, b"t" * 32]
    names = ["one", "two", "three"]
    owners = [
        [name.encode(), k < 2, [4], [[key.kid, encode(key.vk)]]]
        for k, (name, key) in enumerate(zip(names, keys, strict=True))
    ]
    ctx = [4, 1400, b"acme", b"main", tip, first, last, d, owners]
    ids = ["check"]
    reason = "base inputs unavailable"
    fields = ["acme", "main", tip, first, last, d, ids, [], reason]

    def make(i, who=None, payload=fields):
        key = keys[i]
        sig = key.signed(
            "op-sign", [1, 4, who or names[i], "w" + str(i), 1400, 1500, [17, payload]]
        )
        verifier.verify("op-sign", *sig)
        verified = verifier.observed[-1][1]
        return sig, verified[4], verified[5]

    votes = [make(i) for i in range(3)]

    def test(
        want, choices=votes[:2], view=ctx, waived=ids, why=reason, skip=None, raw=policy, targets=()
    ):
        literal = encode([waived, list(targets), [s for s, _, _ in choices], why])
        return (
            275,
            [
                view,
                *raw,
                literal,
                observations + [obs for _, obs, _ in choices],
                [call for i, (_, _, call) in enumerate(choices) if i != skip],
            ],
            want,
        )

    yield test(True)
    yield test(False, votes[:1])
    yield test(False, votes)
    yield test(False, [votes[0]] * 2)
    yield test(False, [votes[1], votes[2]])
    robots = [swap(o, 1, False) for o in owners]
    yield test(True, votes[1:], swap(ctx, 8, robots))
    yield test(
        True, [votes[1], votes[2]], swap(ctx, 8, [swap(owners[0], 2, [0]), *robots[1:]])
    )
    yield test(
        False,
        choices=[votes[0], make(1, "one")],
        view=swap(ctx, 8, [swap(owners[0], 3, owners[0][3] + owners[1][3])]),
    )
    yield test(False, why="another reason")
    yield test(False, waived=["other"])
    yield test(False, skip=0)
    yield test(False, skip=1)
    yield test(False, raw=policy[::-1])
    for i, val in enumerate(
        [5, 1500, b"other", b"next", None, last, first, tip, owners[:1]]
    ):
        yield test(False, view=swap(ctx, i, val))
    for i, val in enumerate(
        ["payroll", "other", None, last, first, tip, ["unavailable"], [["other", "main", "check"]], "different"]
    ):
        yield test(False, choices=[votes[0], make(1, payload=swap(fields, i, val))])
    for now in [1399, 1400, 1401, 1499, 1500]:
        yield test(1400 <= now < 1500, view=swap(ctx, 1, now))

    # Use the same CheckId for two targets. Changing any one component
    # requires a fresh vote. A base waiver cannot discharge a consumer.
    target = ["payroll", "main", "consumer:test"]
    second = ["web", "main", "consumer:test"]
    for mode in (0, 1, None):
        trigger = [
            ["payroll", "main", ["consumer:test"], mode],
            ["web", "main", ["consumer:test"], mode],
        ] if mode is not None else []
        config = swap(base, 9, trigger)
        config[5] = {**base[5], "candidate": base[5]["check"]}
        config[7] = {"main": swap(base[7]["main"], 9, ["candidate"])}
        after = encode(config)
        pt = observation(1, b"wvn-policy-v1\0" + after)
        final = [pt[0], pt[2]]
        observations.append(pt)
        for waived, targets, possible in [
            (["check"], [], True),
            (["consumer:test"], [], False),
            (["check", "consumer:test"], [], False),
            (["candidate"], [], False),
            ([], [], False),
            ([], [target], mode == 0),
            ([], [target, second], mode == 0),
            (["check"], [target], mode == 0),
            ([], [target, target], False),
            ([], [["other", *target[1:]]], False),
            ([], [["payroll", "new", target[2]]], False),
            ([], [[*target[:2], "check"]], False),
        ]:
            vote_fields = swap(swap(swap(fields, 4, final), 6, waived), 7, targets)
            choices = [make(i, payload=vote_fields) for i in range(2)]
            cut = swap(ctx, 6, final)
            yield test(possible, choices, cut, waived, raw=[policy[0], after], targets=targets)
            if targets == [target] and mode == 0:
                for other in (second, ["payroll", "staging", target[2]], [*target[:2], "other"]):
                    yield test(False, choices, cut, waived, raw=[policy[0], after], targets=[other])
        observations.pop()
    # Ready and landing checks remain mandatory under the candidate.
    for level in range(2):
        config = swap(
            base, 7, {"main": swap(swap(base[7]["main"], 4, level), 8, ["prepare"])}
        )
        for requested in [b"main", b"new"]:
            for batch in (1, 4, 5):
                for assurance in range(3):
                    yield (
                        385,
                        [encode(config), requested, batch, assurance],
                        (
                            [
                                [b"check"],
                                [b"prepare", b"check"],
                                level <= assurance <= 1,
                            ]
                            if requested == b"main" and batch <= 4
                            else None
                        ),
                    )


def delegation_cases(tool, temp):
    issuer = FixtureKey(tool, temp, 1, "chain_issuer")
    alt = FixtureKey(tool, temp, 1, "chain_alternate")
    holder = FixtureKey(tool, temp, 1, "chain_holder")
    verifier = Signatures(tool, temp)
    for k in (issuer, alt, holder):
        verifier.enroll(k.kid, k.vk)
    yield from waiver_cases(verifier, (issuer, alt, holder))
    ids = [i.to_bytes(16, "big") for i in range(1, 11)]

    seeds = {
        name: xof(b"wvn-repo-seed-vec-v1\0" + name.encode())
        for name in ("acme", "payroll", "other", "r")
    }

    rules = {}

    def signed(i, *, key=issuer, edits=(), alg=1):
        claims = [
            1,
            ids[i],
            ids[:i],
            key.kid,
            [holder.kid, holder.vk],
            "actor",
            0,
            "root",
            None,
            "thread",
            ["acme"] if i else ["acme", "payroll"],
            11,
            ["src"],
            ["src/private"],
            10 + i,
            1000 - i,
        ]
        for j, value in edits:
            claims[j] = value
        root = claims[2][0] if claims[2] else claims[1]
        if claims[4] in (alt.kid, holder.kid):
            claims[4] = [claims[4], alt.vk if claims[4] == alt.kid else holder.vk]
        opening = claims[12:14]
        claims[10] = caller_vectors.scopes(claims[10], root, seeds, opening, alg)
        raw = encode(claims[:12] + claims[14:])
        rules[raw] = opening
        verifier.verify("cap-token", raw, key.kid, key.sign("cap-token", raw))
        return verifier.observed[-1][1]

    links = [signed(i) for i in range(10)]
    chain = links[:9]
    ctx = [50, [issuer.kid], [[b"root", 0]], [], [holder.kid]]
    from . import submit_vectors

    pairs = [[k.kid, k.vk] for k in (issuer, alt, holder)]
    yield from caller_vectors.cases(verifier, issuer, holder, signed, seeds)
    yield from caller_vectors.consent_cases()
    yield from submit_vectors.cases(signed, ctx, seeds, pairs, holder, verifier, rules)
    submit = [b"actor", b"root", 0, 1, b"acme", [b"src/a"]]

    def case(want=False, *, rows=chain, view=ctx, action=submit):
        roots = [ids[0], *(n.to_bytes(16, "big") for n in (101, 102))]
        openings = [rules[x[3]] for x in rows]
        state = caller_vectors.snapshot(view, seeds, roots, pairs, openings)
        return [239, [state, action, rows, encode(openings)], want]

    # Give every link a distinct actor. Revocation of any one subject
    # affects the leaf request even if no registry entry exists for it.
    actors = [f"delegate_{i}" for i in range(9)]
    unique = [signed(i, edits=[(5, name)]) for i, name in enumerate(actors)]
    for depth in (1, 2, 5, 9):
        query = [actors[depth-1].encode(), *submit[1:]]
        for j in range(depth + 1):
            for enrolled in (False, True):
                expected = j == depth
                op, args, _ = case(rows=unique[:depth], action=query)
                name = (actors[j] if j < depth else "unrelated").encode()
                if enrolled:
                    args[0][7].append([name, 2, b"root"])
                args[0][8] = [name]
                yield op, args, expected

    # The authenticated publication can have multiple callers. Only the
    # logged preimage enters req_hash. Each grant still requires its own
    # token ID in the access footprint.
    from .refinement_vectors import bonsai

    request, publication, header, _, _, observations = next(
        data for op, data, ok in bonsai() if op == 254 and ok
    )
    submit_value = w.canonical(request)
    entry_value = w.canonical(publication)
    req = named("req", encode(submit_value[2]), entry_value[2][-2][0])
    require(
        w.entry(entry_value)
        and req == entry_value[2][-2]
        and any(req[1] == p[-1] for p in observations),
        "SubmitReq bytes",
    )
    action = [
        b"user",
        b"root",
        0,
        1,
        submit_value[2][1].encode(),
        [p.encode() for p, _ in w.canonical(header)[5][1].items],
    ]
    revoke = (101).to_bytes(16, "big")
    for number in (101, 102):
        identifier = number.to_bytes(16, "big")
        witness = [
            signed(
                0,
                edits=[
                    (1, identifier),
                    (5, "user"),
                    (10, ["r"]),
                    (12, ["a"]),
                    (13, []),
                ],
            )
        ]
        yield case(True, rows=witness, action=action)
        yield case(
            number != 101,
            rows=witness,
            action=action,
            view=[*ctx[:3], [revoke], ctx[4]],
        )

    for depth in range(1, 10):
        yield case(True, rows=chain[:depth])
    for n in (18, 991):
        yield case(True, view=[n, *ctx[1:]])
    yield case(True, action=[*submit[:3], 0, b"acme", []])
    yield case(True, action=[*submit[:-1], [b"src/private2/a", b"src/b"]])
    for tid in ids[:9]:
        yield case(view=[*ctx[:3], [tid], ctx[4]])
    for n in (9, 17, 992, 1000):
        yield case(view=[n, *ctx[1:]])
    yield case(view=[50, [], *ctx[2:]])
    yield case(view=[50, ctx[1], [], [], ctx[4]])
    yield case(view=[50, ctx[1], [[b"root", 1]], [], ctx[4]])
    for rows in (
        [],
        chain[1:],
        chain[:4] + chain[5:],
        chain[8:],
        links,
        chain[::-1],
        [chain[0], *chain],
    ):
        yield case(rows=rows)
    for i, value in (
        (0, b"other"),
        (1, b"other"),
        (2, 1),
        (3, 0),
        (3, 2),
        (4, b"other"),
        (5, [b"src/private"]),
        (5, [b"src/private/a"]),
        (5, [b"src/a", b"src/private/b"]),
        (5, [b"src2/a"]),
    ):
        yield case(action=[*submit[:i], value, *submit[i + 1 :]])
    # Widening is rejected even if the request itself is inside every ancestor's bounds.
    for i, value in (
        (1, ids[0]),
        (2, ids[1:8]),
        (2, ids[7::-1]),
        (2, [*ids[:7], ids[6]]),
        (6, 1),
        (7, "other"),
        (10, ["other"]),
        (11, 1),
        (11, 15),
        (12, [None]),
        (13, []),
        (13, ["src/private/more"]),
        (14, 10),
        (15, 1000),
    ):
        yield case(rows=[*chain[:-1], signed(8, edits=[(i, value)])])
    rotated = [*chain[:-1], signed(8, key=alt)]
    yield case(rows=rotated)
    yield case(True, rows=rotated, view=[50, [issuer.kid, alt.kid], *ctx[2:]])
    delegated = [chain[0], signed(1, key=holder)]
    yield case(True, rows=delegated)
    yield case(rows=delegated, view=[*ctx[:4], []])
    yield case(rows=[signed(0, key=holder)])
    yield case(rows=[signed(0, edits=[(4, alt.kid)]), delegated[1]])
    for i in (0, 4, 8):
        changed = [*chain[i][:3], chain[(i + 1) % 9][3], *chain[i][4:]]
        yield case(rows=[*chain[:i], changed, *chain[i + 1 :]])
    yield case(rows=[[*chain[0][:-1], [*chain[0][-1][:-1], False]], *chain[1:]])

    # A two-Repository ancestor and a single-Repository leaf both travel
    # in the approval. Only commitments identify the other scopes.
    approval = [
        1,
        "acme",
        "change",
        "main",
        named("rev", b"published"),
        named("tree", b"candidate"),
        None,
        "actor",
        "root",
        0,
        "thread",
        50,
    ]
    raw = encode(approval)
    sig = holder.sign("approval", raw)
    verifier.verify("approval", raw, holder.kid, sig)
    tokens = [[r[3], w.canonical(r[2])] for r in delegated]
    signed_approval = [raw, [1, [tokens, [caller_vectors.RULES] * 2]], sig]
    entry = [
        "acme",
        12,
        [signed_approval, "approve", named("req", encode(signed_approval))],
    ]
    require(
        w.entry(entry)
        and w.canonical(tokens[1][0])[10]
        == caller_vectors.scopes(["acme"], ids[0], seeds)
        and w.canonical(tokens[0][0])[10]
        == caller_vectors.scopes(["acme", "payroll"], ids[0], seeds)
        and b"payroll" not in encode(entry),
        "foreign name in approval metadata",
    )
    yield case(True, rows=delegated, action=[*submit[:3], 3, b"acme", []])
    yield [237, [4, verifier.observed[-1][1]], True]
    yield [203, [7, encode(signed_approval)], True]
    yield [204, [encode(entry)], 12]
    for token in tokens:
        yield [203, [5, encode(token)], True]

    from .receipt_vectors import swap

    # Bind the actual composite approval. The actor is enrolled under the
    # Sponsor, which holds a current policy role. No direct key is available.
    grant = [
        caller_vectors.snapshot(ctx, seeds, [ids[0]], pairs),
        [[b"actor", b"root"]],
        [[b"root", 4]],
        [],
        [[issuer.kid, encode(issuer.vk)]],
        [4],
        True,
        True,
    ]
    target = [
        b"acme",
        b"change",
        *approval[4:7],
        b"writer",
        b"other",
        b"writer_thread",
        50,
    ]
    requests = [*delegated, verifier.observed[-1][1]]

    def trial(
        want=False, snapshot=grant, approved=signed_approval, for_rev=target, skip=None
    ):
        uses = [req[5] for i, req in enumerate(requests) if i != skip]
        return (
            276,
            [snapshot, for_rev, encode(approved), [req[4] for req in requests], uses],
            want,
        )

    yield trial(True)
    yield trial(for_rev=swap(target, 8, 51))
    for i in range(len(requests)):
        yield trial(skip=i)
    for v in [
        swap(ctx, 3, [ids[0]]),
        swap(ctx, 3, [ids[1]]),
        swap(ctx, 4, []),
        swap(ctx, 0, 999),
        swap(ctx, 0, 49),
    ]:
        yield trial(
            snapshot=swap(grant, 0, caller_vectors.snapshot(v, seeds, [ids[0]], pairs))
        )
    for k in (1, 2, 4, 5):
        yield trial(snapshot=swap(grant, k, []))
    for k, v in enumerate(
        [
            b"payroll",
            b"other",
            target[3],
            target[2],
            target[2],
            b"actor",
            b"root",
            b"thread",
        ]
    ):
        yield trial(for_rev=swap(target, k, v))
    for rows in [tokens[:1], tokens[1:], tokens[::-1]]:
        # Root-only authorizes this actor on both repos at the same time.
        yield trial(
            rows == tokens[:1],
            approved=swap(
                signed_approval, 1, [1, [rows, [caller_vectors.RULES] * len(rows)]]
            ),
        )
    yield trial(approved=swap(signed_approval, 1, [1, [tokens, alt.vk]]))

    # Re-issue the root with a single Repository and keep the same leaf.
    # This is a separate issue history. The first signed chain remains
    # untouched. Both chains pass the same approval rule.
    limited = signed(0, edits=[(10, ["acme"])])
    limited_tokens = [[limited[3], w.canonical(limited[2])], tokens[1]]
    limited_approval = swap(
        signed_approval, 1, [1, [limited_tokens, [caller_vectors.RULES] * 2]]
    )
    second = [limited, *requests[1:]]
    yield (
        276,
        [
            grant,
            target,
            encode(limited_approval),
            [v[4] for v in second],
            [v[5] for v in second],
        ],
        True,
    )
    writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
    verifier.enroll(writer.kid, writer.vk)
    yield from filtered_approvals(verifier, writer, signed_approval)
    yield from filtered_approvals(verifier, writer, limited_approval)


def filtered_approvals(verifier, writer, approval):
    """Signed frame fragments. Compare scope proofs with structural privacy.

    The grant and approval have separate authorization checks. This test
    does not assume that a client grant can authorize a module change.
    """
    from .log_fixtures import components, merkle, xof
    from .log_bytes import header_root
    from .core_vectors import UID, DIRECT

    seeds = {
        s: xof(b"wvn-repo-seed-vec-v1\0" + s.encode()) for s in ("acme", "payroll")
    }
    repo = "acme"
    ref = named("req", encode(approval))
    other = [
        "payroll",
        11,
        ["unrelated", 0, "human", "human", "different", ref, DIRECT],
    ]
    row = w.canonical(approval[0])
    member = [
        row[2],
        approval,
        row[4],
        row[6],
        row[5],
        None,
        named("intent", b"fixture"),
        50,
        True,
    ]
    key = ["test", "acme", ref, ref, 1, 1, 1200, 1, 63, 1073]
    tokens, rules = approval[1][1]
    caller = ["actor", "root", "example", ref, [1, [tokens, rules, approval[2]]]]
    approval_entry = [repo, 12, [approval, "approve", ref]]
    window = [repo, "main", None, None, ref, [member], [], [], [], [key], None, None]
    landing = [repo, 17, [UID, window, *caller]]
    module = [
        repo,
        21,
        [
            "sys.task",
            1,
            "item",
            encode([]),
            [],
            [],
            "module-id",
            [tokens, rules, approval[2]],
        ],
    ]
    for entry in (approval_entry, landing, module):
        require(w.entry(entry) and w.entry(other), "structured local slot")
        pairs = components(seeds, 5, [entry, other])
        # Include the opaque commitment only. No bytes from the other
        # entry or its seed reach the filtered view.
        slots = [[0, entry], [1, pairs[1]]]
        header = [
            1,
            5,
            named("jframe", b"prior"),
            1,
            "node_primary",
            50,
            2,
            merkle(pairs),
        ]
        signed = writer.signed("jframe-sig", header)
        verifier.verify("jframe-sig", signed[0], signed[1], signed[2])
        yield 237, list(verifier.observed[-1]), True
        observations = {}

        def observe(domain, data):
            msg = b"wvn-" + domain.encode() + b"-v1\0" + data
            observations[msg] = xof(msg)
            return [1, observations[msg]]

        visible = {repo: seeds[repo]}
        require(
            header_root(slots, visible, 5, repo, observe) == header[-1], "filtered root"
        )
        for i in range(2):
            pos = (5).to_bytes(8, "big") + i.to_bytes(2, "big")
            observe("jscope-global", pos)
            observe("jscope-repo", seeds[repo] + pos + encode(repo))
        points = [[1, k, v] for k, v in observations.items()]
        raw = encode([*signed, slots])
        require(
            b"payroll" not in raw and seeds["payroll"] not in raw,
            "Repository name in ancestor",
        )
        params = [repo.encode(), [[repo.encode(), seeds[repo]]], points]
        yield 257, [raw, *params], True
        yield 286, [raw, *params], True
        # Hiding this local slot would omit a required entry.
        hidden = encode([*signed, [[1, pairs[0]], slots[1]]])
        yield 286, [hidden, *params], None


def reference_cases(fixture):
    """TaskRef has no Repository field. Only a declared consumer may name one."""
    from .log_bytes import index
    from .receipt_vectors import swap

    for meta, raw in zip(fixture.catalog, fixture.packs, strict=True):
        owner = meta[1]
        for (_, _, kind), body in index(raw)[1].items():
            if kind not in (7, 13):
                continue

            def trial(record, answer):
                return 287, [owner.encode(), kind, encode(record)], answer

            record = w.canonical(body)
            yield trial(record, True)
            foreign = "web"
            if kind == 7:
                yield trial(swap(record, 2, [["wvn", "item"]]), True)
                for ref in (None, owner, foreign):
                    yield trial(swap(record, 2, [["wvn", ref, "item"]]), False)
            else:
                for ref in (owner, foreign):
                    yield trial(
                        swap(record, 9, [[ref, "main", ["rust:compile"], 0]]),
                        True,
                    )
            yield trial(record[:-1], False)


def direct_approvals(fixture, observed):
    from .receipt_vectors import swap

    for i in range(2):
        data = w.canonical(fixture.frames[5])[3][i][2][0]
        record = w.canonical(data[0])
        probe = next(
            request for kind, request in observed if kind == 4 and request[3] == data[0]
        )
        bob = record[8].encode()
        role = 0 if i == 0 else 2
        author = b"usr_bob" if i == 0 else b"usr_alice"
        context = [
            [1290, [], [[bob, 0]], [], [], [], [], [[bob, 0, bob]], []],
            [[bob, bob]],
            [[bob, role]],
            [[bob, probe[0]]],
            [[probe[0], probe[1]]],
            [0, 1, 2],
            True,
            True,
        ]
        q = [
            record[1].encode(),
            record[2].encode(),
            *record[4:7],
            author,
            author,
            b"thr_bob_1" if i == 0 else b"thr_pay_1",
            w.canonical(w.canonical(fixture.frames[4])[0])[5],
        ]

        def test(want=False, ctx=context, target=q):
            return 276, [ctx, target, encode(data), [probe[4]], [probe[5]]], want

        yield test(True)
        for k in [1, 2, 3, 4, 5]:
            yield test(ctx=swap(context, k, []))
        yield test(target=swap(q, 8, record[-1] + 1))
        yield test(target=swap(q, 7, record[10].encode()))
        yield test(target=swap(q, 5, bob))
        yield test(target=swap(q, 6, bob))
        yield test(True, ctx=swap(context, 7, False), target=swap(q, 6, bob))
