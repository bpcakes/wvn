"""Independent PS-WIRE-DEL-01 and PS-MUT-QUE-01 boundary probes."""

from . import core_wire as w
from .wire import encode, require


def targets():
    repo = "acme"
    for kind, directory, ext in [(2, "data", "wdpack"), (1, "trees", "wtpack")]:
        ulid = f"0000000000000G00000000000{kind}"
        key = f"packs/{repo}/{directory}/{'e5' * 32}-{ulid}.{ext}"
        yield [0, [repo, kind, key, ulid]], key
    yield [1, [9, "checkpoints/9.db.zst"]], "checkpoints/9.db.zst"
    yield [2, [repo, "n/2", "cache/acme/n/2"]], "cache/acme/n/2"


def ticket(target, seq):
    attempt = f"0000000000000G0000000000{seq:02}"
    intent = [1, target, attempt, 1000, 1200]
    done = [1, target, attempt, 0, 1300]
    require(w.delete_intent(intent) and w.delete_done(done), "typed purge records")
    return intent, done


def records():
    inventory = list(targets())
    for i, (target, key) in enumerate(inventory):
        req, done = ticket(target, i + 1)
        other, _ = inventory[(i + 1) % len(inventory)]
        details = [key.encode(), req[2].encode()]
        yield 227, [28, encode(target)], True
        yield 227, [15, encode(req)], True
        yield 227, [16, encode(done)], True
        for e, pins in [(3, []), (3, [3, 3]), (w.M - 1, [w.M - 1])]:
            for answer in (None, 0, 1):
                raw = None if answer is None else encode([*done[:3], answer, done[4]])
                yield 305, [e, pins, encode(req), raw], details + [answer]
        for e, pins in [(3, [4]), (0, []), (3, [3, 2]), (w.M, [])]:
            yield 305, [e, pins, encode(req), encode(done)], None
        for value in [
            [1, other, *done[2:]],
            [1, target, ticket(target, 10)[1][2], *done[3:]],
            [*done[:3], 2, done[4]],
            [*done[:4], w.M],
            [*done[:3], True, done[4]],
        ]:
            yield 305, [3, [], encode(req), encode(value)], None
        yield 305, [3, [], encode(req), b""], None
        yield 305, [3, [], encode(req) + b"\x00", None], None
        yield 305, [3, [], encode(req), encode(done) + b"\x00"], None
        wrong = [target[0], [a + "x" if a == key else a for a in target[1]]]
        bad = [1, wrong, *req[2:]]
        yield 227, [15, encode(bad)], True
        yield 305, [3, [], encode(bad), None], None
        if target[0] == 0:
            repo, kind, k, ulid = target[1]
            for body in [
                ["web", kind, k, ulid],
                [repo, 3 - kind, k, ulid],
                [repo, kind, k, "0" * 26],
                [repo, kind, k.replace("e5", "E5"), ulid],
                [repo, kind, k.replace("e5", "0"), ulid],
            ]:
                yield 305, [3, [], encode([1, [0, body], *req[2:]]), None], None


def delete_traces():
    """Probe all cuts in an intent/provider/receipt exchange including
    restarts with a live file, after a lost reply and after confirmation."""
    inventory = list(targets())
    for i, (target, _) in enumerate(inventory):
        req, ok = ticket(target, i + 1)
        raw = encode(req)
        deleted = encode(ok)
        absent = encode([*ok[:3], 1, 1300])
        wrong = encode(ticket(target, i + 10)[1])
        other = encode([1, inventory[(i + 1) % len(inventory)][0], *ok[2:]])
        for present in (True, False):

            def probe(actions, want):
                return 313, [raw, 3, present, actions], want

            closed = [2, False, None]
            for begin in ([], [3], [3, 3]):
                one = [begin]
                yield probe(one, [1, present, None])
                for event, effect, answer in (
                    (0, False, 0),
                    (1, False, 1),
                    (2, present, None),
                    (3, False, None),
                ):
                    prefix = one + [event]
                    if present and event == 1:
                        yield probe(prefix, None)
                        continue
                    yield probe(prefix, [1, effect, answer])
                    yield probe(prefix + [4], [1, effect, None])
                    for record, expected in [
                        (deleted, 0),
                        (absent, 1),
                        (other, -1),
                        (wrong, -1),
                    ]:
                        yield probe(
                            prefix + [record], closed if expected == answer else None
                        )
                        yield probe(prefix + [4, record], None)
                    yield probe(prefix + [4, 0, deleted, 4], closed)
                    if not effect:
                        yield probe(prefix + [4, 1, absent, 4], closed)
                for case in (
                    [4, begin, 0, deleted],
                    [begin, 4, 0, deleted],
                    [begin, 0, 4, 0, deleted],
                    [begin, 3, 4, 1, absent],
                    [begin, 2, 4, 0, deleted, 4],
                ):
                    yield probe(case, closed)
            for case in (
                [0],
                [1],
                [2],
                [3],
                [4, deleted],
                [[2, 3]],
                [[4, 3]],
                [[], []],
                [[], 0, deleted, 0],
                [[], 0, deleted, deleted],
                [[], 0, deleted, 4, []],
            ):
                yield probe(case, None)


def orphans():
    """Use a fresh candidate DeleteIntentRecord for each observation."""
    from .log_fixtures import incarnation
    from itertools import product

    for idx, (target, _) in enumerate(targets()):
        intent, _ = ticket(target, idx + 1)
        for age, gap in product(
            (86399999, 86400000, 86400001, 86412000),
            (59999, 60000, 300000, 599999, 600000, 600001),
        ):
            now = intent[3] + age
            raw = encode([*intent[:4], now])
            sample = [intent[3], now - gap, now, 1, 1, 2, 2, False]
            state = [0, 0, False, False]
            win = age > 86400000 and gap >= 600000 and idx < 2
            yield 314, [raw, sample, state], win
            if not win:
                continue
            for j in range(len(state)):
                s = list(state)
                s[j] = 1 if j < 2 else True
                yield 314, [raw, sample, s], False
            for j in range(len(sample)):
                t = list(sample)
                t[j] = True if j == 7 else (now if j == 1 else t[j] + 1)
                yield 314, [raw, t, state], False
            for e in (0, 1, 2, 3, w.M - 1):
                for serial in (0, 1, (1 << 64) - 1):
                    new = list(sample)
                    new[3] = new[4] = 2
                    suffix = incarnation(e, serial) if e and serial else "0" * 26
                    repo, kind, key, u = target[1]
                    change = [0, [repo, kind, key.replace(u, suffix), suffix]]
                    yield (
                        314,
                        [encode([1, change, *intent[2:4], now]), new, state],
                        e in (1, 2) and serial > 0,
                    )


def admissions():
    for high in (0, 1, 23, 24, 255, 65535, w.M - 3, w.M - 2, w.M - 1, w.M):
        for ids in (
            [],
            [high],
            [high + 1],
            [high + 2],
            [high + 1, high + 1],
            [high + 1, high + 2],
            list(range(high + 1, high + 65)),
        ):
            new = high + len(ids)
            yield (
                306,
                [high, ids],
                new if new < w.M and ids == list(range(high + 1, new + 1)) else None,
            )


def retractions():
    """Compare complete suffix, two-endpoint overflow and truncated singleton."""

    def sample(actual, given, affected, scopes, epoch, start=None):
        raw = encode([start or actual[0], given, scopes, epoch])
        pages = [actual[i : i + 1024] for i in range(0, len(actual), 1024)]
        args = [raw, pages, affected]
        if not 1 <= len(given) <= 65536:
            return 307, args, None
        endpoints = (start or actual[0]) == given[0] == actual[0] and given[
            -1
        ] == actual[-1]
        affected_once = (
            not scopes
            if epoch
            else len({encode(d) for d in scopes}) == len(scopes)
            and {encode(d) for d in scopes} == {encode(d) for d in affected}
        )
        exact = endpoints and actual == given and affected_once
        compact = endpoints and epoch and not scopes and len(given) == 2
        return 307, args, [
            endpoints, exact, compact if len(actual) > 65536 else exact
        ]

    a, b, c, d, e = [[1, i.to_bytes(32, "big")] for i in range(5)]
    for shown in ([a], [b], [a, b, c], [a, c], [b, c], [c, b, a], [a, b, b, c], []):
        for scopes in ([], [d], [d, e], [e, d], [d, e, d]):
            for bump in (True, False):
                yield sample([a, b, c], shown, [d, d, e], scopes, bump)
    yield sample([a, b, c], [a, b, c], [d], [d], False, b)
    # A range length of 65,537 cannot use one slot per tip.
    all_tips = [[1, i.to_bytes(32, "big")] for i in range(65537)]
    last = all_tips[-1]
    require(not w.retract([a, all_tips, [], True]), "full range exceeds the wire limit")
    yield sample(all_tips, [a, last], [d], [], True)
    yield sample(all_tips, [a], [d], [d], False)
    yield sample(all_tips, [a], [d], [], False)
    yield sample(all_tips, [a, last], [d], [d], False)


def recovery(tool, temp, fixture):
    """Match the eight issued origin fields before using a recovery status."""
    from .log_bytes import Signatures
    from .log_fixtures import FixtureKey, digest

    old = FixtureKey(tool, temp, 1, "runner_1_mldsa")
    runner = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
    verifier = Signatures(tool, temp)
    for k in (runner, old):
        verifier.enroll(k.kid, k.vk)
    original = next(
        row[2][0] for row in w.canonical(fixture.frames[9])[3] if row[1] == 13
    )
    require(original[5] == runner.kid, "issued origin key")

    def reply(status, signer=runner, domain="recover-job", origin=original):
        payload, _, sig = signer.signed(domain, [1, origin, 1610, status])
        verifier.verify(domain, payload, signer.kid, sig)
        *_, sample, checked = verifier.observed[-1][1]
        return [
            encode(original),
            encode(signer.vk),
            encode([payload, sig]),
            False,
            True,
            sample,
            checked,
        ]

    for status, match in [
        ([0, []], False),
        ([1, [False]], None),
        ([1, [True]], True),
        *[
            ([2, [term, 0 if term == 0 else 1, cleanup]], cleanup)
            for term in range(3)
            for cleanup in [False, True]
        ],
    ]:
        args = reply(status)
        yield 308, args, match
        yield (
            308,
            [*args[:3], True, *args[4:]],
            False if status[0] == 1 and match else match,
        )
        yield 308, [*args[:4], False, *args[5:]], None
        yield 308, [*args[:-1], [*args[-1][:-1], False]], None
        # Re-sign the recovery report for each JobKind. Local stop
        # and permission to replace are distinct decisions.
        for kind in range(4):
            current = [*original]
            current[1] = kind
            probe = reply(status, origin=current)
            probe[0] = encode(current)
            for active in (False, True):
                for nxt in (current[3], current[3] + 1, 2**63 - 2, 2**63 - 1):
                    safe = (status == [1, [True]] and not active) or (
                        kind != 3
                        and status[0] == 2
                        and status[1][0] != 0
                        and status[1][-1]
                    )
                    accepted = bool(safe and current[3] < nxt < 2**63 - 1)
                    yield (
                        347,
                        [*probe[:3], active, *probe[4:], nxt],
                        None if match is None else accepted,
                    )
            yield 347, [*probe[:4], False, *probe[5:], current[3] + 1], None
            yield 347, [*probe[:-1], [*probe[-1][:-1], False], current[3] + 1], None
    stop = [1, [True]]
    yield 308, reply(stop, old), None
    yield 308, reply(stop, domain="settlement"), None
    for i, change in enumerate(
        ["payroll", 3, "build:other", 42, "worker_2", old.kid, digest(b"later"), 2]
    ):
        require(change != original[i], "independent origin mutation")
        other = [*original[:i], change, *original[i + 1 :]]
        yield 308, reply(stop, origin=other), None
        yield 347, [*reply(stop, origin=other), original[3] + 1], None


def read_decisions():
    from itertools import product

    for finish, floor, fresh, halted in product(
        (6000, 9999, 10000, 10500, 10501, 15999, 16000, 16001),
        (None, 1, 2, 3),
        (False, True),
        (False, True),
    ):
        old = [0, 2, 1, halted]
        at_start = [6000, 3, 1, False]
        probes = [
            None,
            1,
            2,
            [at_start, 3, 1],
            [at_start, 4, 1],
            [at_start, 3, 2],
            [[6000, 1, 1, False], 1, 1],
            [[5999, 3, 1, False], 3, 1],
            [[finish + 1, 3, 1, False], 3, 1],
            [[6000, 3, 2, False], 3, 2],
            [[6000, 3, 1, True], 3, 1],
        ]
        for observed in probes:
            need = (
                fresh or halted or finish >= 10000 or (floor is not None and floor >= 2)
            )
            result = None
            if observed is None and not need:
                result = old
            if (
                not halted
                and observed == [at_start, 3, 1]
                and finish < 16000
                and (floor is None or floor < 3)
            ):
                result = at_start
            yield 309, [old, 6000, finish, floor, fresh, observed], [need, result]


def landing_group(fixture):
    """Atomic branch overlay after independent checks of slot evidence."""
    from copy import deepcopy
    from .log_fixtures import digest

    pair = w.canonical(fixture.frames[8])[3]
    targets = [[e[0].encode(), e[2][1][1].encode()] for e in pair] + [
        [b"other", b"main"]
    ]
    result = [[e[2][1][5][-1][2], e[2][1][4]] for e in pair]
    existing = [digest(b"kept"), digest(b"policy")]
    other = [targets[-1], *existing]
    both = [*result, existing]

    def case(es, verdict=None, state=()):
        return 310, [[other, *state], [encode(e) for e in es], targets], verdict

    def bind_approval(slot):
        # The overlay sees structurally bound approvals. Key verification
        # and endorsement of these bytes are checked on signed histories.
        window = slot[2][1]
        for item in window[5]:
            record = w.canonical(item[1][0])
            record[3] = window[1]
            item[1][0] = encode(record)

    yield case(pair, both)
    yield case(pair[::-1], both)
    yield case(pair + [pair[0]])
    yield case(pair, state=[other])
    yield case([])
    for i in [0, 1]:
        yield case(pair, state=[[targets[i], *existing]])
        for position, changed in [
            (0, "other"),
            (1, None),
            (2, existing[0]),
            (3, existing[1]),
            (4, existing[0]),
            (7, w.M),
            (8, False),
        ]:
            es = deepcopy(pair)
            es[i][2][1][5][0][position] = changed
            if position == 3:
                # The overlay has no prefix. This is a syntactically valid
                # fork, rejected by the separate anchor with empty history.
                yield case(es, both)
                yield 343, [[], encode(es[i]), []], None
                es[i][2][1][2] = existing[0]
            yield case(es)
        es = deepcopy(pair)
        es[i][2][1][2:4] = existing
        es[i][2][1][5][0][3] = existing[0]
        yield case(es, both, [[targets[i], *existing]])
        yield case(es, state=[[targets[i], existing[0], digest(b"different")]])

        def origin(earlier, slot, prior=(), answer=None):
            return (
                343,
                [[encode(e) for e in earlier], encode(slot), list(prior)],
                answer,
            )

        yield origin([], pair[i], answer=[None, None, result[i]])
        live = [targets[i], *existing]
        yield origin([], es[i], [live], [existing, existing, result[i]])
        yield origin([], es[i])

        # Occupancy controls the tip CAS. An authenticated earlier row,
        # including a non-tip item, determines the policy on a fork.
        parent = deepcopy(pair[i])
        p = parent[2][1]
        p[1] = "source"
        bind_approval(parent)
        p[4] = existing[1]
        row = p[5][0]
        row[2] = existing[0]
        row[5] = row[4]
        fork = deepcopy(es[i])
        fork[2][1][2] = None
        target = [None, existing, result[i]]
        yield case(
            [fork],
            [result[0], None, existing] if i == 0 else [None, result[1], existing],
        )
        yield case([fork], state=[live])
        unbound = deepcopy(parent)
        unbound[2][1][5][0][1] = pair[i][2][1][5][0][1]
        yield origin([unbound], fork)
        yield origin([parent], fork, answer=target)
        yield origin([parent], fork, [live])
        yield origin([], fork)
        yield origin([pair[1 - i]], fork)
        wrong = deepcopy(fork)
        wrong[2][1][3] = digest(b"wrong-policy")
        yield origin([parent], wrong)
        wrong[2][1][3] = None
        yield origin([parent], wrong)
        # A null policy on a fork requires a landed BootstrapPolicy
        # at the exact named basis. Exercise all three digest families.
        from .content_fixtures import preimage
        from .log_bytes import index

        k13 = result[1][1]
        boot = next(
            value
            for pack in fixture.packs
            for key, value in index(pack)[1].items()
            if key == (*k13, 13)
        )
        for alg in (1, 2, 3):
            previous = digest(b"fork", alg)
            policy = digest(preimage(13, boot), alg)
            source, implicit = deepcopy(parent), deepcopy(wrong)
            source[2][1][4] = policy
            source[2][1][5][0][2] = previous
            implicit[2][1][5][0][3] = previous
            answer = [None, [previous, policy], result[i]]
            yield origin([source], implicit, answer=answer)
            yield origin([parent], implicit)
            explicit = deepcopy(implicit)
            explicit[2][1][3] = policy
            yield origin([source], explicit, answer=answer)
            implicit[2][1][2] = previous
            yield origin([source], implicit, [[targets[i], previous, policy]])
        row[8] = False
        second = deepcopy(row)
        second[2] = digest(b"batch-tip")
        second[3] = existing[0]
        second[8] = True
        p[5].append(second)
        yield origin([parent], fork, answer=target)
        del p[5][0]
        yield origin([parent], fork)
        for n in (2, 64):
            es = deepcopy(pair)
            items = es[i][2][1][5]
            for j in range(1, n):
                row = deepcopy(items[-1])
                items[-1][-1] = False
                row[3] = items[-1][2]
                row[2] = digest(f"rev{j}".encode())
                row[5] = row[4]
                items.append(row)
            answer = deepcopy(both)
            answer[i][0] = items[-1][2]
            yield case(es, answer)
            over = deepcopy(es)
            over[i][2][1][5][0][-1] = True
            yield case(over)
            over = deepcopy(es)
            over[i][2][1][5][1][3] = existing[1]
            yield case(over)
    # The PS-WIRE-LOG-05 limit is per Repository in a group, even if
    # targets on two branches would otherwise pass the overlay check.
    repeated = deepcopy(pair[0])
    repeated[2][1][1] = "branch/two"
    yield case([pair[0], repeated])
    repeated[2][0] = repeated[2][0][:-1] + "A"
    yield case([pair[0], repeated])  # the embedded approval names main
    bind_approval(repeated)
    yield case([pair[0], repeated], [result[0], None, existing])

    # The 1..16 bound is separate from the 64-slot frame. Synthetic
    # projected slots exercise shape only, with no signature claims.
    for n in (16, 17):
        es = [deepcopy(pair[0]) for _ in range(n)]
        for i, e in enumerate(es[1:], 1):
            repo = f"test{i}"
            e[0] = e[2][1][0] = repo
            proof = e[2][1][5][0][1]
            record = w.canonical(proof[0])
            record[1] = repo
            proof[0] = encode(record)
            for meta in e[2][1][9]:
                meta[0] = meta[0].replace("/acme/", f"/{repo}/")
                meta[1] = repo
        yield case(es, [result[0], None, existing] if n == 16 else None)


def execution_cases():
    """Exhaust enabled and disabled edges over two ordered attempts.
    Each ledger belongs to one job, or to one external_op_id. A restart
    (7) loses the volatile start capability, writer failover (5) keeps it.
    The invocations tuple is used only for the result.
    """
    for kind in range(4):
        yield from _execution(kind)


def _execution(kind):
    from collections import deque
    from itertools import product

    origins = [(11, kind, 13, 1, 14, 15, 16, 1), (11, kind, 13, 2, 17, 18, 16, 2)]
    events = [(5,), (7,)]
    for o in origins:
        events.extend((tag, o) for tag in [0, 1, 6])
        for signed, durable in product((False, True), repeat=2):
            events.append((2, o, signed, durable))
            events.extend((3, o, signed, durable, t) for t in range(3))
        events.extend((4, o, *bits) for bits in product([True, False], repeat=3))

    def apply(state, event):
        live, seen, claimed, calls, armed = state
        tag = event[0]
        if tag == 7:
            return live, seen, claimed, calls, None
        if tag == 5:
            return state
        k = event[1][3]
        if tag == 0:
            if live is not None or k <= max(seen, default=0):
                return None
            return k, seen + (k,), claimed, calls, None
        if tag == 1:
            if live != k or k in claimed:
                return None
            return k, seen, claimed + (k,), calls, k
        if tag == 6:
            if armed != k:
                return None
            return live, seen, claimed, calls + (k,), None
        if live != k:
            return None
        if tag == 2:
            if k in claimed or not all(event[2:]):
                return None
        elif kind == 3:
            return None
        elif tag == 3:
            if not all(event[2:4]) or event[4] == 0:
                return None
        elif not all(event[2:]):
            return None
        return None, seen, claimed, calls, None

    initial = (None, (), (), (), None)
    reached = {initial}
    todo = deque([(initial, [])])
    while todo:
        state, steps = todo.popleft()
        for event in events:
            path = steps + [event]
            nxt = apply(state, event)
            if nxt is None:
                yield 317, [kind, path], None
                continue
            _, _, reserved, started, arm = nxt
            require(
                len(set(started)) == len(started) and (kind != 3 or len(started) <= 1),
                "per-attempt reservation",
            )
            yield 317, [kind, path], [list(reserved), list(started), arm]
            if nxt not in reached:
                reached.add(nxt)
                todo.append((nxt, path))
    require(
        any(len(s[3]) == 2 for s in reached) == (kind != 3),
        "replacement distinction",
    )
    for pos in range(8):
        a = list(origins[0])
        b = a.copy()
        b[pos] += 1
        for trace in (
            [[0, a], [1, b]],
            [[0, a], [1, a], [6, b]],
            [[0, a], [3, b, True, True, 1]],
        ):
            yield 317, [kind, trace], None
    yield 317, [kind, [[0, [11, (kind + 1) % 4, *origins[0][2:]]]]], None


def purge_cycles():
    from itertools import permutations

    inventory = list(targets())
    packs = [addr.encode() for _, addr in inventory[:2]]
    future = [1, [10, "checkpoints/10.db.zst"]]
    other = [2, ["payroll", "n/2", "cache/payroll/n/2"]]
    frozen = [t for t, _ in inventory] + [future, other]

    def job(t, serial):
        intent, receipt = ticket(t, serial)
        return [encode(intent), True, [[4], 0, encode(receipt)]]

    jobs = [job(t, i + 10) for i, t in enumerate(frozen[:4])]

    def probe(
        want,
        steps=jobs,
        *,
        used=(),
        pins=(4,),
        pending=(),
        stop=True,
        keys=packs,
        scan=frozen,
        ordinal=9,
    ):
        return (
            334,
            [
                b"acme",
                ordinal,
                keys,
                4,
                list(pins),
                [encode(x) for x in scan],
                [encode(x) for x in pending],
                list(used),
                stop,
                list(steps),
            ],
            want,
        )

    for order in permutations(jobs):
        yield probe(True, order)
    yield probe(False, pins=[4, 3])
    yield probe(False, stop=False)
    yield probe(False, scan=[*frozen, frozen[0]])
    yield probe(True, pending=[future, other])
    yield probe(False, ordinal=10)
    yield probe(True, [*jobs, job(future, 60)], ordinal=10)
    yield probe(False, [*jobs, job(other, 61)])
    yield probe(False, [*jobs, job(future, 60)])
    yield probe(True, [], scan=[future, other])
    yield probe(False, [], stop=False, scan=[])
    yield probe(False, keys=packs[1:])
    yield probe(True, jobs[1:], keys=packs[1:])
    for i, (raw, present, steps) in enumerate(jobs):
        yield probe(False, pending=[frozen[i]])
        yield probe(False, used=[raw])
        yield probe(True, used=[encode(ticket(frozen[i], 50 + i)[0])])

        def replace(j):
            return [*jobs[:i], j, *jobs[i + 1 :]]

        yield probe(
            False,
            replace(job(frozen[i], 40 + i)),
            used=[encode(ticket(frozen[i], 40 + i)[0])],
        )
        yield probe(False, [*jobs, jobs[i]])
        yield probe(False, [*jobs[:i], *jobs[i + 1 :]])
        for n in range(len(steps) + 1):
            yield probe(n == len(steps), replace([raw, present, steps[:n] + [4]]))
        absent = encode([*w.canonical(steps[2])[:3], 1, 1300])
        for trace, want in (
            ([[3], 0, steps[2]], False),
            ([[], 3, 4, 1, absent], True),
            ([[], 0, 4, steps[2]], False),
            ([[], 0, 4, 1, absent], True),
            ([[], 2, 4, 1, absent], False),
            ([[], 2, 4, 0, steps[2]], True),
            ([[], 0, jobs[i - 1][2][-1]], False),
        ):
            yield probe(want, replace([raw, present, trace]))
        # Same target after a refill. A new attempt and a new durable
        # terminal event must be established for the next frozen scan.
        req, done = ticket(frozen[i], 70 + i)
        previous = [raw]
        yield probe(
            False, replace([encode(req), True, [[], 0, steps[2]]]), used=previous
        )
        yield probe(
            True, replace([encode(req), True, [[], 0, encode(done)]]), used=previous
        )


def seed_meter(fixture):
    from itertools import product

    target = 64 << 20
    top = (1 << 63) - 2

    def trial(count, size, events, repo=b"acme"):
        args = [repo, count, size, events]
        for e in events:
            if isinstance(e, bytes):
                owner, tag, body = w.canonical(e)
                if owner != repo.decode():
                    continue
                if tag == 10:
                    size += sum(m[5] for m in body[7])
                elif tag == 17:
                    count += 1
                elif tag == 21 and body[0] == "sys.packs" and body[4] and not body[5]:
                    e = None
            if e is None:
                if count < 100 or size < target:
                    return 335, args, None
                count, size = 0, 0
            elif isinstance(e, list):
                count += e[0]
                size += e[1]
        return (
            335,
            args,
            [min(count, 100), min(size, target), count >= 100 and size >= target],
        )

    for count, size in product(
        (0, 98, 99, 100, 101, top), (0, target - 2, target - 1, target, target + 1, top)
    ):
        for stream in (
            [],
            [[0, 0]] * 20,
            [None],
            [[1, 1], None],
            [None, None],
            [[top, top], None, [1, 7]],
            [[1, 0], [0, 1]],
        ):
            yield trial(count, size, stream)
    pubs = [encode(e) for e in w.canonical(fixture.frames[4])[3]]
    land = [encode(e) for e in w.canonical(fixture.frames[8])[3]]
    sys = next(
        e
        for raw in fixture.extensions["consolidated"].frames
        for e in w.canonical(raw)[3]
        if e[1] == 21 and e[2][0] == "sys.packs" and e[2][5]
    )
    entry = encode(sys)
    additive = encode([*sys[:2], [*sys[2][:5], [], "seed", None]])
    stream = [*pubs, *land, entry]
    for repo in (b"acme", b"payroll", b"web"):
        for initial in (0, 99, 100):
            yield trial(initial, target - 1, stream, repo)
            yield trial(initial, target - 1, [*stream, additive], repo)
            yield trial(initial, target - 1, [additive, *stream], repo)
            yield trial(initial, target - 1, [*stream, additive, additive], repo)
            yield trial(initial, target, [entry, additive], repo)
