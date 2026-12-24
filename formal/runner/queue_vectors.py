"""Apply a signed envelope to a QueueTarget with complete evidence.

The surrounding catalog, epoch, signer grant, order and veto are inputs
for this local example. These rows are separate from the 16-frame chain.
"""

from .protocol_vectors import DOMAINS
from . import core_wire as w
from .content_fixtures import GEAR, observation, witnesses
from .log_fixtures import FixtureKey, pack, named, incarnation
from .receipt_vectors import tree_nodes, swap, request_sample
from .wire import encode, require


def cases(tool, temp, fixture):
    from .log_bytes import Signatures, index
    from copy import deepcopy

    authority = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
    verifier = Signatures(tool, temp)
    verifier.enroll(authority.kid, authority.vk)
    _, origin, original_inputs, (_, failure) = w.canonical(fixture.queue)
    target = failure[5]
    check, spec, _, base = target[6:10]
    require(origin[5] == authority.kid, "test signer")
    runner = [b"acme", b"run_1", authority.kid, b"linux", 1]
    pool = {k: v for raw in fixture.packs for k, v in index(raw)[1].items()}
    # The isolated queue vector contains a placeholder candidate and ScopeDigest.
    # Instantiate both with the authenticated narrow inputs of attempt 1.
    receipt = next(
        p
        for (_, _, kind), raw in pool.items()
        if kind == 9
        for p in [w.canonical(w.canonical(raw)[0])]
        if p[4] == spec and p[11]
    )
    tree, scope = receipt[8:10]
    target = swap(swap(target, 5, tree), 8, scope)
    failure = swap(swap(swap(failure, 1, tree), 4, scope), 5, target)
    lease_fields = swap(swap(original_inputs, 0, tree), 3, scope)
    head = pool[(*scope, 10)]
    page_id = w.canonical(head)[2][0]
    page = pool[(*page_id, 14)]
    scope_pack, scope_meta = pack(
        "acme",
        incarnation(1, 200),
        [(scope, 10, head), (page_id, 14, page), (spec, 11, fixture.check)],
    )
    prior = [[encode(scope_meta), scope_pack]]
    inputs = [
        *witnesses(scope_pack),
        observation(1, b"wvn-scope-v1\0" + head),
        observation(1, b"wvn-scope-page-v1\0" + page),
        observation(1, b"wvn-check-spec-v1\0" + fixture.check),
    ]

    def signed(i, *, edit=None, attempt=None, admission=target[3]):
        a = origin[3] + i if attempt is None else attempt
        binding = swap(swap(target, 10, a), 3, admission)
        issued = swap(lease_fields, 7, binding)
        obs = request_sample(origin, issued)
        job = swap(swap(origin, 3, a), 6, [obs[0], obs[2]])
        report = swap(failure, 5, binding)
        if edit is not None:
            report = swap(report, *edit)
        msg = encode([1, job, issued, [1, report]])
        sid = named("settlement", msg)
        sig = authority.sign("settlement", msg)
        verifier.verify("settlement", msg, authority.kid, sig)
        key = verifier.observed[-1][1]
        raw, m = pack("acme", incarnation(1, 201 + i), [(sid, 8, encode([msg, sig]))])
        record = ["acme", 14, [sid, job, 1, None, binding, [m]]]
        event = [encode(record), key[1], prior, [raw], 1, 1500 + i]
        samples = [
            obs,
            key[4],
            *witnesses(raw),
            observation(1, b"wvn-settlement-v1\0" + msg),
        ]
        return sid, [200 + i, runner, event], [encode(m), raw], samples, key[5]

    def example(rows, result=True, *, live=target, floor=200, decision=250, veto=False):
        reason = [1, [check, spec, scope, base, [r[0] for r in rows]]]
        op = [2, [target[1], target[2], target[3], reason]]
        event = [
            "acme",
            16,
            [op, "node_primary", "node_primary", "idem_evict", spec, [2, []]],
        ]
        period = [
            encode(live),
            floor,
            decision,
            len(rows) - 1,
            veto,
            [runner],
            encode(event),
        ]
        args = [
            period,
            [r[1] for r in rows],
            prior + [r[2] for r in rows],
            [],
            inputs + [obs for r in rows for obs in r[3]],
            [],
            [r[4] for r in rows],
        ]
        require(len(encode([1, 243, *args])) < 4 << 20, "queue probe transport")
        return [243, args, result]

    signed_rows = [signed(i) for i in range(9)]
    for n in range(1, 10):
        yield example(signed_rows[:n])
    row = signed_rows[:1]
    yield example(row, False, floor=201)
    yield example(row, False, decision=200)
    yield example(row, False, veto=True)
    other = [1, b"\x77" * 32]
    alternatives = [
        "other",
        "release",
        "different",
        2,
        other,
        other,
        "alt",
        other,
        other,
        other,
        101,
    ]
    for i, alt in enumerate(alternatives):
        # The live candidate and attempt may change. The original signed
        # slot remains bound to all eleven fields, including those two.
        changed = swap(target, i, alt)
        yield example(row, i in (5, 10), live=changed)
        case = deepcopy(example(row, False))
        entry = case[1][1][0][2]
        record = w.canonical(entry[0])
        record[2][4] = changed
        entry[0] = encode(record)
        yield case
    for i, value in (
        (1, other),
        (3, other),
        (4, other),
        (7, False),
        (8, False),
        (9, 1),
    ):
        yield example([signed(1, edit=(i, value))], False)
    yield example(
        [signed_rows[0], signed(2, attempt=origin[3], edit=(11, other))], False
    )
    for position in range(6):
        case = deepcopy(example(row, False))
        p, rs, _, _, _, _, _ = case[1]
        record = w.canonical(p[6])
        action = record[2][0][1]
        if position < 3:
            action[position] = ["alt", "other", 2][position]
        elif position == 3:
            action[3][1][2] = other
        elif position == 4:
            action[3][1][4] = [other]
        else:
            p[5] = []
        p[6] = encode(record)
        yield case
    for hidden in (row[0][0], scope, spec, page_id):
        case = deepcopy(example(row, False))
        case[1][3] = [hidden]
        yield case
    case = deepcopy(example(row, False))
    case[1][-1] = []
    yield case
    case = deepcopy(example(row, False))
    case[1][1][0][2][2] = []
    yield case

    # A signed queue report may satisfy the slot and period constraints
    # while describing a different base from the issued Runner lease.
    def with_leases(rows, want=True, **period):
        _, (p, rs, active, redacted, hashes, codec, uses), _ = example(rows, **period)
        attempts = []
        for r in rs:
            rec = w.canonical(r[2][0])[2]
            job = rec[1]
            lease = [
                1,
                job,
                None,
                swap(lease_fields, 7, rec[4]),
                w.canonical(fixture.check),
                5000,
                None,  # upstream_candidate
                None,  # regen_context
            ]
            attempts.append([r, encode(lease), []])
        args = [p, attempts, [active, redacted, hashes, codec, GEAR, uses]]
        require(len(encode([1, 289, *args])) < 4 << 20, "issued lease probe transport")
        return [289, args, want]

    for n in range(1, 10):
        yield with_leases(signed_rows[:n])
    # One initial InfraError followed by up to eight more attempts. Each
    # row has a fresh signed failure, lease and request hash. Duplicate
    # observations replay the same record without adding a pack.
    errors = [signed(10 + i, edit=(9, 1)) for i in range(9)]
    incomplete = signed(20, edit=(8, False))

    def retry(rows, verdict, failures, transient, *, again=False, retries=0, **kwargs):
        _, (p, records, sources), _ = with_leases(rows, **kwargs)
        state = swap(p, 3, retries)
        if again:
            records = [x for r in records for x in (r, r)]

        def nums(ids):
            return [origin[3] + j for j in ids]

        return (
            330,
            [state, records, sources],
            (None if verdict is None else [verdict, nums(failures), nums(transient)]),
        )

    for n in range(1, 10):
        ids = list(range(10, 10 + n))
        yield retry(errors[:n], 3 if n == 9 else 0, [], ids)
        yield retry(signed_rows[:n], 2, list(range(n)), [], retries=n - 1, again=True)
        if n < 9:
            yield retry(signed_rows[:n], 0, list(range(n)), [], retries=n)
    yield retry(errors, 3, [], range(10, 19), again=True)
    yield retry(errors, 1, [], range(10, 19), veto=True)
    yield retry([*errors, *row], 2, [0], range(10, 19))
    yield retry([*errors, *row], 3, [0], range(10, 19), retries=1)
    yield retry([incomplete], 0, [], [])
    yield retry([*row, errors[0]], 0, [], [10], floor=201)
    yield retry([*row, errors[0]], 2, [0], [], decision=210)
    yield retry([*row, errors[0]], 0, [], [], live=swap(target, 3, target[3] + 1))
    yield retry([*row, errors[0]], 1, [0], [10], veto=True)
    yield retry(row, None, [], [], retries=9)

    changed = [signed(3, edit=(2, other))]
    yield example(changed, False)
    yield with_leases(changed, False)
    yield with_leases(row + changed, False)
    yield with_leases(row, False, veto=True)
    yield with_leases(row, False, floor=201)
    yield with_leases(row, False, decision=200)
    yield with_leases(row, live=swap(target, 5, other))
    for k, arg in ((2, 190), (3, other), (4, None), (5, (1 << 63) - 1)):
        case = with_leases(row, False)
        x = case[1][1][0]
        x[1] = encode(swap(w.canonical(x[1]), k, arg))
        yield case
    for k, arg in enumerate(
        [other, None, other, other, other, False, 1, None, "op_other"]
    ):
        case = with_leases(row, False)
        x = case[1][1][0]
        lease = w.canonical(x[1])
        lease[3][k] = arg
        x[1] = encode(lease)
        yield case
    case = with_leases(signed_rows[:2], False)
    a, b = case[1][1]
    a[1], b[1] = b[1], a[1]
    yield case
    for i in (2, 5):
        case = with_leases(row, False)
        case[1][2][i].pop()
        yield case

    # A branch with a live admission, two dependents and an independent
    # Change. Feed the original pass at slot 0 of ordinal 6 to the same
    # decision as the failure, with an explicit proposed PolicyConfig.
    from .content_fixtures import preimage
    from .receipt_vectors import policies, augmented

    media = {m[0]: raw for m, raw in zip(fixture.catalog, fixture.packs, strict=True)}
    pub = w.canonical(fixture.frames[4])[3][0]
    hdr, _, _, slots = w.canonical(fixture.frames[6])
    earlier = [[encode(m), media[m[0]]] for m in pub[2][7]]
    item = slots[0]
    sid, job, kind, rid, _, added = item[2]
    require(job[3] == 1 and kind == 0 and job[5] == authority.kid, "active pass")
    extra = [[encode(m), media[m[0]]] for m in added]
    uses, checks = [], []
    for mid, k, label in ((sid, 8, "settlement"), (rid, 9, "receipt")):
        msg, sig = w.canonical(pool[(*mid, k)])
        verifier.verify(label, msg, authority.kid, sig)
        key = verifier.observed[-1][1]
        uses.append(key[5])
        checks.append(key[4])
        if k == 9:
            require(w.canonical(msg) == receipt, "reused Check")
    header = w.canonical(hdr)
    passed = [
        encode(item),
        key[1],
        earlier,
        [raw for _, raw in extra],
        header[3],
        header[5],
    ]
    calls = []
    settlement = w.canonical(w.canonical(pool[(*sid, 8)])[0])
    checks.append(request_sample(job, settlement[2]))
    for _, raw in earlier + extra:
        checks.extend(witnesses(raw))
        for (alg, _, k), m in index(raw, codec=calls)[1].items():
            if k == 2:
                _, d, _, chunks = w.canonical(m)
                checks.append(
                    observation(d[0], b"".join(pool[(*p, 4)] for p, _ in chunks))
                )
            checks.append(observation(alg, preimage(k, m)))
    now = 1600
    original, _, cfg = policies(pool)
    cfg[5][check][5] = now - receipt[21]
    expected, branch, change = target[4], target[1], target[2]

    signer = FixtureKey(tool, temp, 1, "bob_rotated_mldsa")

    def command(k, fields, nonce):
        actor = "usr_bob"
        idem = f"idem_{nonce}"
        d = named(
            "req", encode([1, "acme", [k, fields[1:] if k == 0 else fields], idem])
        )
        msg = encode([1, "acme", 16, actor, actor, idem, d])
        sig = signer.sign("caller-auth", msg)
        return encode(
            ["acme", 16, [[k, fields], actor, actor, idem, d, [0, [signer.kid, sig]]]]
        )

    def enqueue(i, name, parent=None, rev=expected):
        return command(0, [i, branch, name, rev, parent, None], i)

    seq = [
        enqueue(1, change),
        enqueue(2, "child", change),
        enqueue(3, "other"),
        enqueue(4, "grandchild", "child"),
    ]
    withdraw = command(1, [branch, change], "exit")
    obsolete = ["child", "grandchild"]
    post = [4, [b"child", b"other", b"grandchild"], [], [change.encode()]]

    def outcome(
        result=None,
        *,
        rows=row,
        at=now,
        scope_gen=0,
        policy=cfg,
        history=seq,
        names=None,
        live=target,
        seen=True,
        floor=200,
        cut=250,
    ):
        _, (p, xs, source), _ = with_leases(rows, live=live, floor=floor, decision=cut)
        ev = w.canonical(p[6])
        ev[2][0][1][2] = live[3]
        if names is not None:
            ev[2][0][1].append(names)
        source[0] += earlier + extra
        source[2] += checks
        source[3] += calls
        source[5] += uses
        key, src = augmented(source, 13, policy, 501)
        snap = [at, tree, scope, tree, scope, 0, scope_gen, [runner], []]
        d = [b"acme", check.encode(), key, snap, tree_nodes(pool, tree), None]
        args = [
            d,
            p[0],
            p[1],
            p[2],
            history,
            encode(ev),
            [passed] if seen else [],
            xs,
            src,
        ]
        require(len(encode([1, 294, *args])) < 4 << 20, "eviction probe transport")
        return [294, args, [result, result]]

    # Inclusive max_age veto, expiration, and a distinct taint generation.
    case = outcome()
    case[2][1] = post
    yield case
    yield outcome(post, at=now + 1)
    yield outcome(post, seen=False)
    yield outcome(post, scope_gen=1)
    yield outcome(scope_gen=1, names=obsolete[::-1])
    yield outcome(at=1499, seen=False)
    yield outcome(history=[], seen=False)
    yield outcome(history=[enqueue(1, change, rev=other), *seq[1:]], seen=False)
    yield outcome(history=[*seq, withdraw], seen=False)
    yield outcome(history=[*seq, withdraw, enqueue(5, change)], seen=False)
    yield outcome(live=swap(target, 3, 2), seen=False)
    yield outcome(live=swap(target, 5, other), seen=False)
    for names in (
        ["child"],
        ["grandchild"],
        ["other", "child"],
        ["child", "child"],
        [*obsolete, "other"],
        [],
        obsolete,
    ):
        yield outcome(names=names, seen=False)
    yield outcome(rows=changed, seen=False)
    yield outcome(rows=signed_rows[:2], seen=False)
    yield outcome(floor=201, seen=False)
    yield outcome(cut=200, seen=False)
    branches = dict(cfg[7].items)
    branches[branch] = swap(branches[branch], 9, [])
    yield outcome(policy=swap(cfg, 7, branches), seen=False)
    case = outcome(post, seen=False)
    case[1][0][2] = original
    yield case
    for i, val in ((1, b"smoke:boot"), (2, other), (4, [])):
        case = outcome(seen=False)
        case[1][0][i] = val
        yield case
    for i, val in ((1, other), (2, other), (7, [])):
        case = outcome(seen=False)
        case[1][0][3][i] = val
        yield case
    case = outcome(at=now + 1)
    case[1][-1][-1].pop()
    yield case
    case = outcome(at=now + 1)
    case[1][6] = [swap(passed, 3, [])]
    yield case

    # Slot-only amendments must never reassign the signed lease.
    bound = swap(target, 10, job[3])
    require(item[2][4] is None, "pass without queue_target")
    for route in [bound, *(swap(bound, i, val) for i, val in enumerate(alternatives))]:
        case = outcome()
        slot = swap(item, 2, swap(item[2], 4, route))
        case[1][6] = [swap(passed, 0, encode(slot))]
        case[2][1] = None
        yield case
    # Expiry cannot make a malformed attribution a witness of absence.
    case = outcome(at=now + 1)
    slot = swap(item, 2, swap(item[2], 4, swap(bound, 10, 5)))
    case[1][6] = [swap(passed, 0, encode(slot))]
    case[2][1] = None
    yield case

    # Re-sign the complete JobLeaseInputs, including the target. Both passing settlements veto the admission.
    # Filtering by original admission is a negative control.
    for i, route in enumerate((bound, swap(bound, 3, 5))):
        fields = swap(settlement[2], 7, route)
        req = request_sample(job, fields)
        amended = swap(job, 6, [req[0], req[2]])
        msg = encode([1, amended, fields, settlement[3]])
        sid2 = named("settlement", msg)
        sig = authority.sign("settlement", msg)
        verifier.verify("settlement", msg, authority.kid, sig)
        key = verifier.observed[-1][1]
        replacement = []
        for (alg, d, k), raw in index(extra[0][1])[1].items():
            if k == 8:
                require([alg, d] == sid, "single original settlement")
                replacement.append((sid2, k, encode([msg, sig])))
            else:
                replacement.append(([alg, d], k, raw))
        data, meta = pack("acme", incarnation(1, 600 + i), replacement)
        pp = ["acme", 14, [sid2, amended, 0, rid, route, [meta]]]
        for expire in (False, True):
            case = outcome(post if expire else None, at=now + int(expire))
            passed2 = [encode(pp), key[1], earlier, [data], header[3], header[5]]
            case[1][6] = [passed2]
            src = case[1][8]
            src[0] = [x for x in src[0] if x[0] != extra[0][0]] + [[encode(meta), data]]
            src[2] += [
                req,
                key[4],
                *witnesses(data),
                observation(1, b"wvn-settlement-v1\0" + msg),
            ]
            src[5] = [*src[5][:-2], key[5], uses[-1]]
            if i:
                case[2][1] = post
            yield case

    # Re-admission assigns a distinct QueueTarget, request hash and signed lease.
    retry = [*seq, withdraw, enqueue(5, change)]
    admitted_again = swap(target, 3, 5)
    new_row = [signed(0, admission=5)]
    old = outcome(post, seen=False)
    new = outcome(
        swap(post, 0, 5),
        rows=new_row,
        history=retry,
        live=admitted_again,
        seen=False,
    )
    require(
        old[1][7][0][1] != new[1][7][0][1],
        "new admission must change the issued Runner lease",
    )
    require(old[1][7][0][0][2][0] != new[1][7][0][0][2][0], "distinct signed targets")
    yield new
    yield outcome(history=retry, live=admitted_again, seen=False)
    yield outcome(rows=new_row, seen=False)


def receipt_index(fixture, observed):
    """Scan every passing slot from the real frames through 10 and 12."""
    from .receipt_vectors import observations
    from .release_cuts import sequence

    packs, members, _, _ = observations(fixture)
    start, finish, sources = sequence(fixture, observed)
    build, check = start[6], finish[3][0][0]
    verified = {(kind, req[3]): req for kind, req in observed}
    history = fixture.frames[:13]
    additions = sources[0]
    actions = []
    for n, raw in enumerate(history):
        body, _, _, entries = w.canonical(raw)
        header = w.canonical(body)
        for e in entries:
            repo, tag, b = e
            if tag != 14 or repo != "acme" or b[2] != 0:
                continue
            sid, _, _, rid, _, added = b
            settlement, _ = w.canonical(members[(*sid, 8)])
            payload, _ = w.canonical(members[(*rid, 9)])
            a = verified[DOMAINS.index("settlement"), settlement]
            if n == 6:
                sources[2].append(a[4])
                sources[5].extend(
                    [a[5], verified[DOMAINS.index("receipt"), payload][5]]
                )
            prior = (
                additions[:2]
                if n == 6
                else start[7][2][2]
                if n == 10
                else finish[3][0][1][2]
            )
            actions.append(
                [
                    encode(e),
                    a[1],
                    prior,
                    [packs[encode(m)] for m in added],
                    header[3],
                    header[5],
                ]
            )
    require(
        len(actions) == 4 and actions[2:] == [start[7][2], finish[3][0][1]],
        "all four passing slots at the original clocks",
    )

    def probe(want, cfg=check, log=history, rows=actions, read=sources):
        return 328, [cfg, log, rows, read], want

    yield probe(True)
    yield probe(
        True, build, history[:11], actions[:3], swap(sources, 0, additions[: start[9]])
    )
    yield probe(
        False, check, history[:11], actions[:3], swap(sources, 0, additions[: start[9]])
    )
    yield probe(False, swap(check, 3, swap(check[3], 5, 1)))
    yield probe(False, swap(check, 3, swap(check[3], 7, [])))
    yield probe(None, log=history[:12])
    yield probe(None, rows=list(reversed(actions)))
    for i, action in enumerate(actions):
        # Drop a real row, substitute a sibling, change its recording time,
        # lose one opening or erase just the signature observation.
        yield probe(None, rows=actions[:i] + actions[i + 1 :])
        yield probe(None, rows=swap(actions, i, actions[i - 1]))
        yield probe(None, rows=swap(actions, i, swap(action, 5, action[5] + 1)))
        yield probe(None, rows=swap(actions, i, swap(action, 3, [])))
        sid = w.canonical(action[0])[2][0]
        bad = verified[DOMAINS.index("settlement"), w.canonical(members[(*sid, 8)])[0]][
            5
        ]
        yield probe(None, read=swap(sources, 5, [x for x in sources[5] if x != bad]))


def allocation(tool, temp, fixture):
    """Candidate per-Repository serial. The queue fold consumes admitted slots."""
    signer = FixtureKey(tool, temp, 1, "bob_rotated_mldsa")
    owner = "usr_bob"
    main, other = "main", "side"
    seed = w.canonical(fixture.frames[4])[3][0][2][1]
    landing = [encode(e) for e in w.canonical(fixture.frames[8])[3]]
    name = "chg_1"
    end = (1 << 63) - 1

    def slot(k, values, repo="acme"):
        op = [k, values]
        idem = named("req", encode([1, repo, op]))[1].hex()
        req = named(
            "req", encode([1, repo, [k, values[1:] if k == 0 else values], idem])
        )
        auth = signer.sign(
            "caller-auth", encode([1, repo, 16, owner, owner, idem, req])
        )
        return encode(
            [repo, 16, [op, owner, owner, idem, req, [0, [signer.kid, auth]]]]
        )

    def add(i, b=main, c=name, p=None, repo="acme"):
        return slot(0, [i, b, c, seed, p, None], repo)

    def one(events, want=None, b=main, old=0, repo="acme"):
        batches = [x if isinstance(x, list) else [x] for x in events]
        return 329, [repo.encode(), b.encode(), old, batches], want

    def book(h, items=(), withdrawn=(), repair=()):
        return [
            h,
            *[[s.encode() for s in group] for group in (items, withdrawn, repair)],
        ]

    first = add(1)
    neighbor = add(1, other, "next")
    step = add(2, other, "next")
    foreign = add(1, other, "sister", repo="payroll")
    yield one([], book(0))
    yield one([[first, neighbor]])
    yield one([[first, step]])
    yield one([[first, foreign]], book(1, [name]))
    yield one([[first, foreign]], book(1, ["sister"]), other, repo="payroll")
    yield one([first, neighbor])
    yield one([first, step], book(2, [name]))
    yield one([first, step], book(2, ["next"]), other)
    leave = slot(1, [main, name])
    child = add(3, main, "kid", name)
    cut = [first, step, child]
    yield one(cut, book(3, [name, "kid"]))
    yield one([*cut, leave], book(3, ["kid"], [name]))
    yield one([*cut, leave, first])
    yield one([*cut, leave, add(4)], book(4, ["kid", name]))
    yield one([*cut, landing], book(3, ["kid"]))
    yield one([*cut, landing, leave])
    yield one([*cut, landing, add(4, main, "new", "kid")], book(4, ["kid", "new"]))
    yield one([*cut, landing, add(4, main, "new", name)], book(4, ["kid", "new"]))
    yield one([*cut, add(4, main, "wrong", "next")])
    yield one([first, add(2, main, "kid", name), add(3, main, "bad", "bad")])
    yield one([first, [step, leave]], book(2, [], [name]))
    yield one([first, [leave, step]], book(2, ["next"]), other)
    yield one([first, [leave, add(2)]])
    yield one([add(end - 1)], book(end - 1, [name]), old=end - 2)
    yield one([add(end - 1)], old=end - 1)
    yield one([add(end)], old=end - 1)
    yield one([add(1)], old=end - 1)
    yield one([], old=end)
    yield one([slot(0, [0, main, name, seed, None])])
    names = [f"child{i}" for i in range(65)]
    for chain in (False, True):
        ds = [
            add(i + 2, main, x, names[i - 1] if i and chain else name)
            for i, x in enumerate(names)
        ]
        yield one([first, *ds[:-1]], book(65, [name, *names[:-1]]))
        yield one([first, *ds], None if chain else book(66, [name, *names]))
        yield one([first, *ds[:-1], leave], book(65, names[:-1], [name]))

        def drop(q, *old):
            return slot(2, [main, name, q, [0, [seed]], *old])

        yield one(
            [first, *ds[:-1], drop(1)], book(65, names[:-1], [], [name])
        )
        yield one([first, *ds[:-1], drop(2)])
        yield one([first, *ds[:-1], drop(1, names[:-2])])


def full_prefix(fixture, observed):
    """The full CheckHistory resolver must agree with the live veto."""
    from .release_cuts import sequence

    start, finish, reader = sequence(fixture, observed)
    for n, (cfg, event) in ((10, (start[6], start[7][2])), (12, finish[3][0])):
        ctx = [*cfg[:3], *cfg[3][:5], cfg[4]]
        for cut in (n - 1, n, n + 1, n + 2):
            yield (
                295,
                [fixture.frames[:cut], ctx, [n, 0, event], None, reader],
                [0, 0, n < cut],
            )
        for j in (0, 1, 2):
            yield (
                295,
                [fixture.frames[: n + 1], ctx, [6, j, event], None, reader],
                [0, 0, False],
            )
        yield (
            295,
            [
                fixture.frames[: n + 1],
                ctx,
                [n, 0, swap(event, 4, event[4] + 1)],
                None,
                reader,
            ],
            [0, 0, False],
        )
