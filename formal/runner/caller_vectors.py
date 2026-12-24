"""PS-WIRE-TOK-01, PS-MUT-00, PS-WIRE-LOG-05..06.

The primitive tables contain exact inputs to the external provider. Lean
reconstructs the caller message, key IDs and token scope from the entry.
The pre-frame cut names enrolled issuers only. Parent-holder keys come
from the actual signed claims inside each chain.
"""

from copy import deepcopy

from . import core_wire as w
from .core_vectors import entries
from .log_fixtures import commitment, named
from .wire import encode, require


RULES = [["src"], ["src/private"]]


def scopes(names, root, seeds, opening=RULES, alg=1):
    return sorted(
        [commitment(seeds, r, root, *opening, alg) for r in names], key=encode
    )


def snapshot(base, seeds, roots, pairs, rules=None, alg=1):
    observations = []
    for r, seed in seeds.items():
        for root in roots:
            for a, d in rules if rules is not None else [RULES]:
                sample = [
                    alg,
                    b"wvn-tok-repo-v1\0" + seed + root + encode([r, a, d]),
                    commitment(seeds, r, root, a, d, alg)[1],
                ]
                if sample not in observations:
                    observations.append(sample)
    for kid, vk in pairs:
        observations.append([kid[0], b"wvn-pubkey-v1\0" + encode(vk), kid[1]])
    registry = [[p, k, p] for p, k in base[2]]
    return [
        *base,
        [[r.encode(), s, alg] for r, s in seeds.items()],
        observations,
        registry,
        [],  # permanent subject denials, including unenrolled handles
    ]


def cut(live, principal, known, issuer, writer=b"writer", auto=False, *, roles=None):
    keys = [[d, encode(k)] for d, k in known]
    if roles is None:
        roles = [[p, 0] for p, _ in live[2]]
    return [
        [live, [], roles, principal, keys, [], False, False],
        writer,
        auto,
        False,
        issuer,
    ]


def fields(e):
    _, tag, body = e
    return body[1] if tag in (18, 19) else body


def cases(verifier, issuer, holder, token, seed):
    """Probe the independent signature domains on all activated variants."""
    root = (601).to_bytes(16, "big")
    pairs = [[k.kid, k.vk] for k in (issuer, holder)]
    base = [50, [issuer.kid], [[b"root", 0]], [], [holder.kid]]
    view = snapshot(base, seed, [root], pairs)
    s = cut(view, [[b"root", issuer.kid]], [pairs[0]], [[issuer.kid, b"issuer"]])

    def check(e, result=None, ctx=s, uses=(), op=296):
        return op, [ctx, encode(e), list(uses)], result

    def sign(key, what, body):
        raw = encode(body)
        sig = key.sign(what, raw)
        verifier.verify(what, raw, key.kid, sig)
        return sig, verifier.observed[-1][1][-1]

    # Use a single principal at this cut. The actor and Sponsor both name root.
    for src in entries():
        repo, t, b = src
        if t not in (10, 11, 15, 16, 17, 18, 19) or t == 18 and b[0] != 0:
            continue
        row = fields(src)
        row[-5:-3] = ["root", "root"]
        verb = {
            10: 1,
            11: 3 if t == 11 and b[1] == 2 else 1,
            15: 5,
            16: 4,
            17: 5,
            18: 9,
            19: 8 if b[0] == 0 else 9,
        }[t]
        sig, seen = sign(issuer, "caller-auth", [1, repo, t, *row[-5:-1]])
        row[-1] = [0, [issuer.kid, sig]]
        require(w.entry(w.canonical(encode(src))), f"CallerAuth slot {t}")
        required = {
            10: (0, 1, 2),
            11: tuple(range(5)) if t == 11 and b[1] == 2 else (0, 1, 2),
            15: (0, 1, 2, 4),
            16: (0, 1, 2),
            17: (0, 1, 2),
            18: (0, 1, 2, 5),
            19: (0, 1, 2, 5),
        }[t]
        out = [0, verb, [], 4 + len(required)]
        for x in range(7):
            state = deepcopy(s)
            state[0][2] = [[b"root", x]]
            yield check(src, out if x in required else None, ctx=state, uses=[seen])
        yield check(src, out, uses=[seen])
        yield check(src)
        for i, replacement in enumerate(
            ["other", "other", "new", named("req", b"new")], -5
        ):
            e = deepcopy(src)
            fields(e)[i] = replacement
            yield check(e, uses=[seen])
        s2 = deepcopy(s)
        s2[0][3] = []
        yield check(src, ctx=s2, uses=[seen])
        # Domain separation is checked even when actor and payload agree.
        yield check(
            src,
            uses=[
                [
                    *seen[:3],
                    b"wvn-mod-auth-v1\0" + seen[3].split(b"\0", 1)[1],
                    *seen[4:],
                ]
            ],
        )
        e = deepcopy(src)
        fields(e)[-1] = [2, []]
        allowed = (t == 16 and b[0][0] == 2) or t == 17
        for auto in (False, True):
            winner = allowed and (t != 17 or auto)
            yield check(
                e, [2, verb, [], 0] if winner else None, [s[0], b"root", auto, *s[3:]]
            )
        yield check(e, ctx=[s[0], b"other", True, *s[3:]])
        if t == 10:
            head = named("req", b"old")
            e[2][4] = [head]
            for origin in range(7):
                for prior in (None, *range(8)):
                    active = [False, origin, prior, [head]]
                    valid = origin in (3, 5) and prior not in (None, 5, 7)
                    ctx = [s[0], b"root", False, origin == 4, s[4], active]
                    yield check(e, [2, verb, [], 0] if valid else None, ctx)
            for stale in ([], [row[1]], [head, row[1]]):
                yield check(
                    e, ctx=[s[0], b"root", False, False, s[4], [False, 3, 1, stale]]
                )
            rejected = deepcopy(e)
            fields(rejected)[-4] = "other"
            yield check(
                rejected, ctx=[s[0], b"root", True, False, s[4], [True, 5, 1, [head]]]
            )
        if t == 16:
            for auto_queue in (False, True):
                active = [auto_queue, 0, None, []]
                valid = b[0][0] == 2 or (auto_queue and b[0][0] == 0 and b[0][1][-2:] == [None, None])
                yield check(
                    e,
                    [2, verb, [], 0] if valid else None,
                    [s[0], b"root", True, False, s[4], active],
                )
        if t == 17:
            e[2][1][-1] = [row[-2], [row[-2]], [], False]
            yield check(e, ctx=[s[0], b"root", True, *s[3:]])
        if t == 11:
            yield check(["acme", t, b], uses=[seen])
            yield check([repo, 16, [[1, ["main", "c"]], *row[-5:]]], uses=[seen])

    # A withdrawal uses tag 11 with the approval role set and accepts
    # either Approve or Submit. Check all four combinations of verbs.
    action = ["change", 2]
    replay = "withdraw"
    encoded = encode([1, "acme", *action, replay])
    rh = named("req", encoded)
    for mask in (0, 2, 8, 10):
        grant = token(0, edits=[(1, root), (10, ["acme"]), (11, mask)])
        authchain = [[grant[3], w.canonical(grant[2])]]
        call = ["actor", "root", replay, rh]
        sig, seen = sign(holder, "caller-auth", [1, "acme", 11, *call])
        entry = ["acme", 11, [*action, *call, [1, [authchain, [RULES], sig]]]]
        require(w.entry(entry), "withdrawal slot")
        for role in range(6):
            state = deepcopy(s)
            state[0][2] = [[b"root", role]]
            result = [1, 3, [root], 14] if mask and role < 5 else None
            yield check(entry, result, ctx=state, uses=[grant[-1], seen])
    for role in range(6):
        state = deepcopy(s)
        state[0][2] = [[b"root", role]]
        call = ["root", "root", replay, rh]
        sig, seen = sign(issuer, "caller-auth", [1, "acme", 11, *call])
        entry = ["acme", 11, [*action, *call, [0, [issuer.kid, sig]]]]
        yield check(entry, [0, 3, [], 9] if role < 5 else None, ctx=state, uses=[seen])

    req = named("req", b"token-call")
    issued = token(0, edits=[(1, root), (10, ["acme"]), (11, 2047)])
    chain = [[issued[3], w.canonical(issued[2])]]
    call = ["actor", "root", "id", req]
    sig, seen = sign(holder, "caller-auth", [1, "acme", 19, *call])
    issue = ["acme", 19, [0, ["next", 1, *call, [1, [chain, [RULES], sig]]]]]
    uses = [issued[-1], seen]
    require(w.entry(issue), "delegated sequence")
    yield check(issue, [1, 8, [root], 13], uses=uses)
    for kind, owner, allowed in (
        (0, b"actor", False),
        (1, b"actor", False),
        (2, b"other", False),
        (2, b"root", True),
    ):
        state = deepcopy(s)
        state[0][0][7].append([b"actor", kind, owner])
        yield check(
            issue, [1, 8, [root], 13] if allowed else None, ctx=state, uses=uses
        )
    yield check(issue, ctx=[*s[:4], []], uses=uses)
    for skip in range(2):
        yield check(issue, uses=[uses[skip]])
    for i, bad in ((1, []), (2, []), (3, [root]), (4, []), (5, []), (6, view[6][:-1])):
        x = deepcopy(s)
        x[0][0][i] = bad
        yield check(issue, ctx=x, uses=uses)
    # Re-sign each LoggedRequestPreimage so that only Release provenance varies.
    from .history_fold import logged_preimage

    for via_token in (False, True):
        for index, value in (
            (None, None),
            (0, "other"),
            (1, 1),
            (2, "other"),
            (5, "new-thread"),
        ):
            release = deepcopy(
                next(e for e in entries() if e[1] == 18 and e[2][0] == 0)
            )
            release[0] = "acme"
            announced = fields(release)
            author = "actor" if via_token else "root"
            announced[-5:-3] = [author, "root"]
            announced[0][1] = "acme"
            announced[0][10] = [author, 0, "root", None, None, "thread", None, None]
            if index is not None:
                announced[0][10][index] = value
            announced[1][0][1] = "acme"
            announced[-2] = named("req", encode(logged_preimage(release)))
            signed, seen_release = sign(
                holder if via_token else issuer,
                "caller-auth",
                [1, "acme", 18, *announced[-5:-1]],
            )
            announced[-1] = (
                [1, [chain, [RULES], signed]]
                if via_token
                else [0, [issuer.kid, signed]]
            )
            seen_rows = [issued[-1], seen_release] if via_token else [seen_release]
            require(w.entry(w.canonical(encode(release))), "Release caller record")
            yield check(
                release,
                index is None or index == 5 and not via_token,
                uses=seen_rows,
                op=384,
            )
            yield check(release, False, uses=[], op=384)

    module = ["sys.task", 1, "work/q", encode([]), [], [], "module-id"]
    module_sig, receipt = sign(holder, "mod-auth", [1, "acme", *module])
    attached = ["acme", 21, [*module, [chain, [RULES], module_sig]]]
    require(w.entry(attached), "scoped module")
    yield check(attached, [root], uses=[issued[-1], receipt], op=297)
    # A perfectly signed token still cannot authorize internal packing.
    system = ["sys.packs", 1, "work/q", b"", [], [], "module-id"]
    sys_sig, sys_receipt = sign(holder, "mod-auth", [1, "acme", *system])
    yield check(
        ["acme", 21, [*system, [chain, [RULES], sys_sig]]],
        uses=[issued[-1], sys_receipt],
        op=297,
    )
    for wrong in (seen, issued[-1]):
        yield check(attached, uses=[issued[-1], wrong], op=297)
    for i, bad in enumerate(("sys.vault", 2, "work/z", encode([1]))):
        x = deepcopy(attached)
        x[2][i] = bad
        yield check(x, uses=[issued[-1], receipt], op=297)
    x = deepcopy(attached)
    x[2][6] = "changed-id"
    yield check(x, uses=[issued[-1], receipt], op=297)
    x = deepcopy(attached)
    x[2][-1] = None
    yield check(x, uses=[issued[-1], receipt], op=297)
    for slot in (issued,):
        yield (
            203,
            [22, encode([1, [[[slot[3], w.canonical(slot[2])]], [RULES], sig]])],
            True,
        )
    for old in ([1, [chain, holder.vk, sig]], [1, [[], sig]], [2, [1]]):
        yield 203, [22, encode(old)], False


def consent_cases():
    d = [1, b"d" * 32]
    base = [1, [0], 1, [], [], {}, {}, {}, {}, [], []]
    downstream = ["other", "main", ["cc:test"], 0]
    approved = deepcopy(base)
    approved[9] = [downstream]
    event = next(e for e in entries() if e[1] == 17)
    for rows in (
        [],
        [["other", "main", d, bytes(32)]],
        [["other", "next", d, bytes(32)]],
        [["other", "main", d, bytes(32)], ["r", "main", d, bytes(32)]],
        [["unlisted", "main", d, bytes(32)]],
    ):
        event[2][1][7] = rows
        for b in (None, base, approved):
            for c in (base, approved):
                wanted = not rows or (
                    (b == approved or c == approved) and rows == [["other", "main", d, bytes(32)]]
                )
                yield 298, [encode(b) if b else None, encode(c), encode(event)], wanted


def delegated_history(fixture, authority):
    """Tie both the Approval and the Landing to the two-link chain from the log."""
    observed = authority.crypto.observed
    entry = w.canonical(fixture.frames[8])[3][0]
    vote = w.canonical(fixture.frames[5])[3][0][2][0]
    record = w.canonical(vote[0])
    chain, rules = vote[1][1]
    require(entry[2][-1][1][0] == chain, "cold delegated chain")
    grants = [w.canonical(raw) for raw, _ in chain]
    ids = [g[1] for g in grants]

    def use(domain, raw):
        return next(
            request for tag, request in observed if tag == domain and request[3] == raw
        )

    requests = [use(1, raw) for raw, _ in chain]
    admin = [requests[0][0], w.canonical(requests[0][1])]
    holders = [g[4] for g in grants]
    live = [1290, [admin[0]], [[b"usr_alice", 0]], [], [k for k, _ in holders]]
    # The filtered verifier only needs the seed for its own Repository.
    view = snapshot(
        live, {"acme": authority.seeds["acme"]}, [ids[0]], [admin, *holders], rules
    )
    auth = cut(view, [], [admin], [[admin[0], b"issuer_main"]])
    s = use(5, encode([1, "acme", 17, *entry[2][-5:-1]]))
    approval = use(4, vote[0])
    decision = [
        b"acme",
        b"chg_1",
        *record[4:7],
        b"usr_bob",
        b"usr_bob",
        b"thr_bob_1",
        w.canonical(w.canonical(fixture.frames[4])[0])[5],
    ]

    def probes(state, ok):
        reads = [1, 5, ids, 14 + len(ids)] if ok else None
        ctx = [
            *state[0][:1],
            [[b"agt_sub", b"usr_alice"]],
            [[b"usr_alice", 0]],
            [],
            state[0][4],
            [0, 1, 2],
            True,
            True,
        ]
        yield 296, [state, encode(entry), [r[-1] for r in [*requests, s]]], reads
        uses = [*requests, approval]
        yield (
            276,
            [ctx, decision, encode(vote), [r[4] for r in uses], [r[5] for r in uses]],
            ok,
        )

    yield from probes(auth, True)
    for denied, ok in ((b"other", True), *( (g[5].encode(), False) for g in grants)):
        state = deepcopy(auth)
        state[0][0][8] = [denied]
        yield from probes(state, ok)
    for i, bad in (
        (0, 90000),
        (1, []),
        (2, []),
        (3, [ids[0]]),
        (3, [ids[1]]),
        (4, [holders[1][0]]),
        (4, [holders[0][0]]),
        (5, []),
    ):
        state = deepcopy(auth)
        state[0][0][i] = bad
        yield from probes(state, False)


def delegation_order(fixture):
    """Distinguish non-widening from proper restriction without a path scan of the current Tree."""
    from itertools import product

    call = w.canonical(fixture.frames[8])[3][0][2][-1]
    require(call[0] == 1 and len(call[1][0]) == 2, "two signed claims")
    first, last = [w.canonical(s[0]) for s in call[1][0]]
    require([len(t[10]) for t in (first, last)] == [2, 1], "visible scope counts")

    # Attach the actual Repository openings separately from signed claims.
    first[12:12], last[12:12] = call[1][1]
    # Generate every prefix of the finite test alphabet up to a depth
    # beyond all rule lengths. GrantOrder.pathIff removes the depth bound
    # in the universal proof.
    tree = [(), ("new",), ("p",), ("d",), ("p", "x"), ("p", "z"), ("p", "x", "file")]

    def allows(rules, x):
        return any(
            p is None or list(x[: len(p.split("/"))]) == p.split("/") for p in rules
        )

    def rights(t):
        return {p for p in tree if allows(t[12], p) and not allows(t[13], p)}

    def below(narrow, broad):
        return all(
            allows(broad, () if p is None else tuple(p.split("/"))) for p in narrow
        )

    def observe(p, g, *, paths=None):
        pc = p[:12] + p[14:]
        gc = g[:12] + g[14:]
        require(w.claims(pc) and w.claims(gc), "structural grant")
        guard = (
            p[6:8] == g[6:8]
            and p[14] <= g[14]
            and p[15] >= g[15]
            and not (g[11] & ~p[11])
            and below(g[12], p[12])
            and below(p[13], g[13])
        )
        lane = bool(rights(p) - rights(g)) if paths is None else paths
        verb = bool(p[11] & ~g[11])
        fewer = len(p[10]) > len(g[10])
        strict = guard and (lane or verb or p[14:16] != g[14:16])
        return (
            321,
            [encode(pc), encode(gc), encode(p[12:14]), encode(g[12:14])],
            [guard, strict, lane, verb, fewer, len(p[10]), len(g[10])],
        )

    yield observe(first, last, paths=True)
    p = deepcopy(first)
    p[12:14] = [[None], []]
    c = deepcopy(last)
    c[10:] = deepcopy(p[10:])
    same = observe(p, c)
    require(same[2][:2] == [True, False], "proper restriction distinguisher")
    yield same
    for i, x in (
        (6, 1),
        (7, "other"),
        (10, p[10][:1]),
        (14, p[14] + 1),
        (15, p[15] - 1),
        (14, p[14] - 1),
        (15, p[15] + 1),
    ):
        child = c.copy()
        child[i] = x
        yield observe(p, child)
    for i in range(11):
        old = p.copy()
        old[11] = 2047
        child = c.copy()
        child[11] = 2047 - (1 << i)
        yield observe(old, child)
        yield observe(child, old)
    rules = ([], [None], ["p"], ["d"], ["p/x"], ["d", "p/x"])
    for a, b, u, v in product(rules, repeat=4):
        old = p.copy()
        child = c.copy()
        old[12:14] = [a, b]
        child[12:14] = [u, v]
        yield observe(old, child)


def review_history(fixture, slot, signed, ordinal, before):
    """Op 378 consumes the recorded vote, authenticated Tree and all earlier events."""
    from .receipt_vectors import observations, tree_nodes, GEAR

    repo = slot[0]
    envelope = w.canonical(signed)
    rec = w.canonical(envelope[0])
    _, _, change, branch, rev, root, *_ = rec
    require(branch == slot[2][1][1], "historical branch")
    packs, members, samples, codec = observations(fixture, repo)
    nodes = tree_nodes(members, root)
    sources = [
        list(map(list, packs.items())),
        [],
        list(samples.values()),
        codec,
        GEAR,
        [],
    ]
    entry = encode(slot)
    prefix = list(fixture.frames[:ordinal])
    for h, pos, trees, ok in (
        (prefix, before, nodes, True),
        (prefix, before + 1, nodes, False),
        (prefix[:before], before, nodes, False),
        (prefix, before, [], False),
        (prefix + [fixture.frames[ordinal]], before, nodes, False),
    ):
        yield 378, [h, pos, entry, 0, trees, sources], ok

    # These are selector tests on decoded tag bodies. The independently
    # signed cases above check admission on real frame boundaries.
    pub = next(e for e in w.canonical(fixture.frames[4])[3] if e[0] == repo)
    change_evt = [repo, 11, [change, 2, *pub[2][-5:]]]
    for index in (before - 1, before, before + 1):
        for clock in (rec[-1] - 1, rec[-1], rec[-1] + 1):
            for site in ("same", "other", "wrong-repo"):
                event = deepcopy(change_evt)
                if site == "other":
                    event[2][0] = "other"
                if site == "wrong-repo":
                    event[0] = "unrelated"
                yield (
                    378,
                    [signed, before, index, clock, encode(event)],
                    site != "same" or index < before and clock < rec[-1],
                )
    yield 378, [signed, before, before - 1, rec[-1], encode(pub)], True
    for same in (True, False):
        changed = deepcopy(pub)
        if not same:
            changed[2][0] = "another"
        if envelope[1][0] == 0:
            changed[2][-1][1][0] = envelope[1][1]
            yield 378, [signed, before, 1, 1, encode(changed)], not same
        else:
            chain, rules = envelope[1][1]
            for i, link in enumerate(chain):
                prev = w.canonical(link[0])
                for shared in ("id", "holder", "both", "neither"):
                    isolated = deepcopy(prev)
                    if shared not in ("id", "both"):
                        isolated[1] = bytes([40 + i]) * 16
                    if shared not in ("holder", "both"):
                        isolated[4] = None
                    changed[2][-1] = [
                        1,
                        [[[encode(isolated), link[1]]], [rules[i]], envelope[2]],
                    ]
                    yield (
                        378,
                        [signed, before, 1, 1, encode(changed)],
                        not same or shared == "neither",
                    )
    for after in (rec[-1] - 1, rec[-1], rec[-1] + 1):
        yield 378, [signed, before, 1, after, entry], False


def paired_reviews(fixture, authority, *, delegated):
    """Use the original tag 12, both authenticated cuts and both headers.

    These are the per-item approver and revision guards. Checks, policy
    ownership, caller authority and content projection have separate cases.
    """
    from .access_vectors import direct_approvals
    from .content_fixtures import observation, preimage
    from .log_bytes import index

    members = {
        (meta[1], key): raw
        for meta, pack in zip(fixture.catalog, fixture.packs, strict=True)
        for key, raw in index(pack)[1].items()
        if key[2] == 6
    }
    early, late = (w.canonical(fixture.frames[i]) for i in (5, 8))
    _, before, _, _, _, then, *_ = w.canonical(early[0])
    _, ordinal, _, _, _, now, *_ = w.canonical(late[0])
    trials = (
        delegated_history(fixture, authority)
        if delegated
        else direct_approvals(fixture, authority.crypto.observed)
    )
    # Reuse the exact historical role, key, and primitive samples for the
    # standalone approval inputs. Reconstruct the revision from its header.
    cuts = {}
    for op, args, ok in trials:
        if op == 276 and ok:
            ctx, _, signed, points, calls = args
            cuts.setdefault(signed, (ctx, points, calls))
    require(len(cuts) == (1 if delegated else 2), "paired vote cuts")
    for signed, (ctx, points, calls) in cuts.items():
        prior = next(e for e in early[3] if e[1] == 12 and encode(e[2][0]) == signed)
        repo = prior[0]
        slot = next(e for e in late[3] if e[0] == repo and e[1] == 17)
        row = slot[2][1][5][0]
        require(encode(row[1]) == signed, "repeated approval")
        rev = row[2]
        hdr = members[repo, (*rev, 6)]
        sample = observation(rev[0], preimage(6, hdr))
        require([sample[0], sample[-1]] == rev, "approved and landed header")
        current = deepcopy(ctx)
        current[0][0] = now
        earlier = deepcopy(ctx)
        earlier[0][0] = then
        args = [
            ordinal,
            now,
            before,
            encode(prior),
            earlier,
            current,
            hdr,
            None,
            hdr,
            None,
            encode(slot),
            0,
            [*points, sample],
            calls,
        ]
        yield 323, args, True
        live_only = deepcopy(args)
        live_only[2:4] = [ordinal, encode(None)]
        yield 323, live_only, True
        forged = deepcopy(live_only)
        forged[2] = before
        yield 323, forged, False
        yield from review_history(fixture, slot, signed, ordinal, before)
        branch = deepcopy(slot)
        branch[2][1][1] = "other"
        yield 323, [*args[:10], encode(branch), *args[11:]], False
        if delegated:
            expiry = min(w.canonical(g[0])[13] for g in prior[2][0][1][1][0])
            require(now < expiry, "initial live approval")
            # An earlier logged approval survives expiry alone. Denials
            # and loss of roles, membership or keys still apply at landing.
            for tick in (expiry - 1, expiry, expiry + 1):
                late_vote = deepcopy(args)
                late_vote[1] = late_vote[5][0][0] = tick
                yield 323, late_vote, True
                at_landing = deepcopy(late_vote)
                at_landing[2:4] = [ordinal, encode(None)]
                yield 323, at_landing, tick < expiry
                stale = deepcopy(late_vote)
                stale[4][0][0] = tick
                yield 323, stale, tick < expiry
                for pos in (1, 2, 4, 5):
                    lost = deepcopy(late_vote)
                    lost[5][pos] = []
                    yield 323, lost, False
                for token in prior[2][0][1][1][0]:
                    lost = deepcopy(late_vote)
                    lost[5][0][3] = [w.canonical(token[0])[1]]
                    yield 323, lost, False
        for j, changed in (
            (0, before),
            (1, now + 1),
            (2, ordinal),
            (3, encode(slot)),
            (6, b"\x80"),
            (7, hdr),
            (8, b"\x80"),
            (9, hdr),
            (11, 1),
            (12, points),
            (13, []),
        ):
            bad = args.copy()
            bad[j] = changed
            yield 323, bad, False
        for j in (4, 5):
            for k in (1, 2, 4, 5):
                bad = deepcopy(args)
                bad[j][k] = []
                yield 323, bad, False
            bad = deepcopy(args)
            bad[j][0][2] = []
            yield 323, bad, False
            if delegated:
                for raw, _ in prior[2][0][1][1][0]:
                    bad = deepcopy(args)
                    bad[j][0][3] = [w.canonical(raw)[1]]
                    yield 323, bad, False
            else:
                bad = deepcopy(args)
                bad[j][3] = []
                yield 323, bad, False

        for pos, x in ((6, named("req", b"other-intent")), (8, False)):
            bad = deepcopy(slot)
            bad[2][1][5][0][pos] = x
            yield 323, [*args[:10], encode(bad), *args[11:]], False

        # A later Revision may point at the same Tree. Its own header
        # and its base's header must be authenticated independently.
        projection = deepcopy(slot)
        projection[2][1][2:4] = [rev, projection[2][1][4]]
        item = projection[2][1][5][0]
        value = w.canonical(hdr)
        value[3] = rev
        value[9] = 3
        value[12] = now
        newer = encode(value)
        new_sample = observation(rev[0], preimage(6, newer))
        item[2] = [new_sample[0], new_sample[-1]]
        item[3] = rev
        item[5] = item[4]
        rebound = [
            *args[:8],
            newer,
            hdr,
            encode(projection),
            0,
            [*args[12], new_sample],
            calls,
        ]
        yield 323, rebound, True
        for j, x in ((8, hdr), (9, None), (9, newer), (12, args[12])):
            bad = rebound.copy()
            bad[j] = x
            yield 323, bad, False
