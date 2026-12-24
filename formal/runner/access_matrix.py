"""Independent differential checks for the candidate PS-MUT-00 table."""

from copy import deepcopy

from . import core_vectors as v, core_wire as w
from .frame_access import Footprints, reads, independent, stable
from .wire import encode, require


def frame(es, s=None):
    rows = [reads(s if s is not None else Footprints(), e) for e in es]
    return [[encode(e) for e in es], rows]


def checked(es):
    s = Footprints()
    return [[[encode(e) for e in group], s.apply(group)] for group in es]


def group(es, ok):
    cells = frame(es)
    require(independent(cells[1]) == ok, "pair expectation")
    return 312, [[cells]], ok


def receipt_scans(source):
    """A read of all receipts includes both prior and proposed keys."""
    scan = deepcopy(
        next(
            e
            for e in source
            if e[1] == 16 and e[2][0][0] == 2 and e[2][0][1][3][0] == 1
        )
    )
    scan[2][3] = "evict"
    scan[2][-1] = [2, []]
    origin = [*v.ORIGIN]
    origin[5] = [1, b"k" * 32]
    rid = [1, b"r" * 32]
    passed = ["r", 14, [[1, b"s" * 32], origin, 0, rid, None, []]]
    other = deepcopy(passed)
    other[0] = other[2][1][0] = "other"
    require(all(w.entry(e) for e in (passed, other, scan)), "receipt scan fixture")
    for candidate in (passed, other):
        for entries in ([candidate, scan], [scan, candidate]):
            item = frame(entries)
            require(
                independent(item[1]) == (candidate is other),
                "wildcard covers absent receipt",
            )
            ok = stable(entries)
            require(ok == (candidate is other), "new Receipt predicate")
            yield 312, [[item]], ok
    ctx = Footprints()
    prior = [[encode(passed)], ctx.apply([passed])]
    attempt = frame([scan], ctx)
    yield 312, [[prior, attempt]], True
    for key in (
        ["RepoReceipt", "r", None],
        ["RepoReceipt", "r", rid],
        ["Runner", "runner"],
        ["KeyOwner", 2, "runner"],
        ["RunnerRepo", "r", "runner"],
        ["GlobalKey", origin[5]],
    ):
        missing = deepcopy(attempt)
        missing[1][0][0].remove(encode(key))
        yield 312, [[prior, missing]], False
    revoke = ["r", 7, [v.command(7, [1, [False, "r", "runner"]])]]
    for entries in ([scan, revoke], [revoke, scan]):
        no_prior = frame(entries)
        with_pass = frame(entries, ctx)
        require(
            independent(no_prior[1]) and not independent(with_pass[1]),
            "runner scan collision",
        )
        yield 312, [[no_prior]], True
        yield 312, [[prior, with_pass]], False


def release_fences(first):
    """The interval changes Release eligibility even when no scope changes."""
    slot = deepcopy(first[17])
    publish = w.canonical(encode(first[18]))
    publish[2][1][-3] = "publish"
    for retract in (
        None,
        [v.D, [v.D], [], False],
        [v.D, [v.D], [v.D], False],
        [v.D, [v.D], [], True],
    ):
        landing = deepcopy(slot)
        landing[2][1][2:4] = [v.D, v.D]
        landing[2][1][-1] = retract
        require(w.entry(landing) and w.entry(publish), "retraction selectors")
        for pair in ([landing, publish], [publish, landing]):
            yield group(pair, retract is None)
        single = frame([landing])
        yield 312, [[single]], True
        key = encode(["RepoTaint", "r", None])
        writes = single[1][0][1]
        if retract is None:
            writes.append(key)
        else:
            writes.remove(key)
            # If that predicate were omitted, a zero-scope retraction
            # would be admitted alongside a dependent PublishRelease.
            if not retract[2] and not retract[3]:
                require(independent([*single[1], *frame([publish])[1]]), "missed read")
        yield 312, [[single]], False


def active_policies(first):
    """Existing advances commute. Creating a Branch scans all active tips."""
    for creating in (False, True):
        for other_new in (False, True):
            pair = [deepcopy(first[17]) for _ in range(2)]
            for i, e in enumerate(pair):
                branch = ("west", "east")[i]
                change = f"item{i}"
                e[2][0] = e[2][0][:-1] + str(i)
                e[2][-3] = branch
                window = e[2][1]
                window[1] = branch
                item = window[5][0]
                item[0] = change
                vote = w.canonical(item[1][0])
                vote[2:4] = [change, branch]
                item[1][0] = encode(vote)
                if not (creating, other_new)[i]:
                    window[2:4] = [v.D, v.D]
                    item[3] = v.D
            require(all(w.entry(e) for e in pair), "active-policy branch wire")
            for ordered in (pair, pair[::-1]):
                old = frame(ordered)[1]
                for read, _ in old:
                    if encode(["RepoBranchTip", "r", None]) in read:
                        read.remove(encode(["RepoBranchTip", "r", None]))
                require(independent(old), "exact branch keys miss the scan")
                yield group(ordered, not (creating or other_new))


def related_slots(first):
    """Distinguish a required read from an independent co-landing."""
    for together in (False, True):
        landing = deepcopy(first[17])
        landing[2][1][7] = [["other", "stable", v.D, bytes(32)]]
        if together:
            landing[2][1][8] = [["other", "stable"]]
        expected = frame([landing])
        tip = encode(["RepoBranchTip", "other", "stable"])
        require((tip in expected[1][0][0]) != together, "consumer cut")
        yield 312, [[expected]], True
        if together:
            expected[1][0][0].append(tip)
        else:
            expected[1][0][0].remove(tip)
        yield 312, [[expected]], False
    module = deepcopy(first[21])
    claim = deepcopy(first[19])
    claim[2][1][-5:] = ["actor", "root", module[2][6], v.D, [1, module[2][-1]]]
    for pair in ([claim, module], [module, claim]):
        require(all(w.entry(e) for e in pair), "module actor fixture")
        item = frame(pair)
        # Sponsor-only selection would miss the key written by this request.
        old = deepcopy(item[1])
        old[pair.index(module)][1].remove(encode(["Idem", "r", "actor", module[2][6]]))
        require(independent(old), "only the actor owns the replay key")
        yield group(pair, False)
        other = deepcopy(pair)
        other[pair.index(claim)][2][1][-3] = "different"
        yield group(other, True)
    # Authority of the uncredentialed sys.packs event follows the epoch.
    seed = [None, 21, ["sys.packs", 1, "seed", b"", [], [], "apply", None]]
    for before, name in (([[first[0]]], "node"), ([[first[0]], [first[1]]], "new")):
        tape = checked([*before, [seed]])
        key = encode(["Idem", None, name, "apply"])
        require(key in tape[-1][1][0][1], "module WriterNode")
        yield 312, [tape], True
        tape[-1][1][0][1].remove(key)
        yield 312, [tape], False
    for attempt in (1, 2):
        for other_repo in (False, True):
            for other_op in (False, True):
                for other_job in (False, True):

                    def event(r, k, n, op):
                        origin = [r, 3, k, n, *v.ORIGIN[4:]]
                        return [
                            r,
                            13,
                            [
                                origin,
                                [v.D, None, v.D, v.D, v.D, False, 0, None, op, None],
                            ],
                        ]

                    first_job = event("r", "prod", 1, v.D)
                    second = event(
                        "s" if other_repo else "r",
                        "build" if other_job else "prod",
                        attempt,
                        [1, b"k" * 32] if other_op else v.D,
                    )
                    for es in ([first_job, second], [second, first_job]):
                        item = frame(es)
                        distinct_job = other_repo or other_job or attempt == 2
                        distinct_effect = other_repo or other_op
                        require(
                            independent(item[1]) == (distinct_job and distinct_effect)
                            and stable(es) == distinct_effect,
                            "operation identity is independent of attempt identity",
                        )
                        yield 312, [[item]], distinct_job and distinct_effect


def external_pairs(first):
    """Settlement must read its earlier dispatch, including on frame restart."""

    def dispatch(repo, n, op):
        return [
            repo,
            13,
            [
                [repo, 3, "prod", n, *v.ORIGIN[4:]],
                [v.D, None, v.D, v.D, v.D, False, 0, None, op, None],
            ],
        ]

    start = dispatch("r", 1, v.D)
    finish = ["r", 14, [v.D, start[2][0], 3, None, None, [v.META]]]
    prior = Footprints()
    cut = [[encode(start)], prior.apply([start])]
    yield 312, [[[[encode(finish)], []]]], False
    finished = frame([finish], prior)
    yield 312, [[cut, finished]], True
    missing = deepcopy(finished)
    missing[1][0][1].remove(encode(["RepoExternalOp", "r", v.D]))
    yield 312, [[cut, missing]], False
    for repo in ("r", "s"):
        for op in (v.D, [1, b"y" * 32]):
            later = dispatch(repo, 2, op)
            for pair in ([later, finish], [finish, later]):
                check = frame(pair, prior)
                ok = repo != "r" or op != v.D
                require(independent(check[1]) == ok, "prior operation from dispatch")
                yield 312, [[cut, check]], ok
    for projected in (False, True):
        landing = deepcopy(first[17])
        landing[2][1][5][0][5] = v.D if projected else None
        landing[2][1][9][0][0] = "other-key"
        for other in (
            finish,
            dispatch("r", 2, v.D),
            dispatch("s", 2, v.D),
            v.effect(),
            v.effect("s"),
        ):
            for pair in ([landing, other], [other, landing]):
                check = frame(pair, prior)
                ok = not projected or other[0] != "r"
                require(independent(check[1]) == ok, "projected Tree Tier 3 read")
                yield 312, [[cut, check]], ok
    for release in (v.UID, None, "01ARZ3NDEKTSV4RRFFQ69G5FAW"):
        event = v.effect()
        event[2][1][2] = release
        for pair in ([event, first[18]], [first[18], event]):
            yield group(pair, release != v.UID)


def synthetic():
    # Structural inputs exercise selectors only. None of the placeholders
    # stand for a valid signature or permission to apply the actual mutation.
    source = list(v.entries())
    require({e[1] for e in source} == set(range(22)), "selector tag coverage")
    for e in source:
        ctx = Footprints()
        before = []
        if e[1] == 21 and e[2][-1] is None:
            before.append([[encode(source[0])], ctx.apply([source[0]])])
        expected = frame([e], ctx)
        yield 312, [[*before, expected]], True
        yield 312, [[*before, [expected[0], []]]], False
        # Independently remove every distinct key. A fallback that only
        # compares the number of keys would also miss the replacement test.
        for side, labels in enumerate(expected[1][0]):
            for i in range(len(labels)):
                drop = deepcopy(expected)
                del drop[1][0][side][i]
                yield 312, [[*before, drop]], False
            if labels:
                extra = deepcopy(expected)
                extra[1][0][side][0] = encode(["UnknownKey"])
                yield 312, [[*before, extra]], False
    yield 312, [checked([[e] for e in source])], True
    yield from receipt_scans(source)
    first = {tag: next(e for e in source if e[1] == tag) for tag in range(22)}
    yield from release_fences(first)
    yield from active_policies(first)
    yield from related_slots(first)
    yield from external_pairs(first)
    vote = first[12]
    for actor in ("root", "elsewhere"):
        for role in range(1, 6):
            grant = ["r", 7, [v.command(7, [0, [True, "r", actor, role]])]]
            both = [grant, vote]
            yield group(both, actor != "root" or role == 5)
            yield group(both[::-1], actor != "root" or role == 5)
    second = deepcopy(first[16])
    second[2][0][1][1:3] = ["other", "d"]
    second[2][3] = "idem2"
    yield group([first[16], second], False)
    yield group([first[13], first[14]], False)
    yield group([first[1], first[12]], False)
    yield group([first[9], first[12]], True)
    fields = checked([[first[16]], [first[10]]])
    writes = fields[1][1][0][1]
    require(encode(["RepoQueue", "r", "main"]) not in writes, "local Change edit")
    yield 312, [fields], True
    fields = deepcopy(fields)
    fields[1][1][0][1].append(encode(["RepoQueue", "r", "main"]))
    yield 312, [fields], False
    rset = ["r", 7, [v.command(7, [1, [False, "r", "runner"]])]]
    q = deepcopy(first[15])
    q[2][-3] = "qual"
    ctx = Footprints()
    preceding = [first[14]]
    begin = [[encode(e) for e in preceding], ctx.apply(preceding)]
    both = frame([q, rset], ctx)
    require(not independent(both[1]), "prior settlement grant needed")
    yield 312, [[begin, both]], False
    # Keep one-bit changes to the approval Sponsor kind from changing its Role keys.
    alternative = deepcopy(vote)
    payload = w.canonical(alternative[2][0][0])
    payload[9] = 1
    alternative[2][0][0] = encode(payload)
    require(
        frame([alternative])[1] == frame([vote])[1], "Sponsor kind leaked into role"
    )
    yield group([alternative], True)


def signed(fixture, label):
    groups = [w.canonical(raw)[3] for raw in fixture.frames]
    tape = checked(groups)
    yield 312, [tape], True
    if label == "delegated":
        # At ordinal 8 the first issuer is enrolled and the child signer
        # is a holder. Omitting all KeyOwner(1,...) reads is not equivalent.
        keys = tape[8][1][0][0]
        owners = [k for k in keys if w.canonical(k)[:2] == ["KeyOwner", 1]]
        require(len(owners) == 1, "one registered TokenIssuer")
        missing = deepcopy(tape)
        missing[8][1][0][0].remove(owners[0])
        yield 312, [missing], False
        owner = w.canonical(owners[0])[2]
        revoke = [None, 8, [v.command(8, [[4, owner], "revoke"])]]
        s = Footprints()
        for es in groups[:8]:
            s.apply(es)
        other = frame([groups[8][0], revoke], s)
        require(not independent(other[1]), "issuer revocation collision")
        yield 312, [[*tape[:8], other]], False
        # A child signer cannot use a name newly registered as a Human.
        # Check the ancestor as well as the leaf and both slot orders.
        for n in (5, 8):
            prior = Footprints()
            for es in groups[:n]:
                prior.apply(es)
            for name in ("agt_sub", "agt_rev", "unrelated"):
                root = [None, 3, [v.command(3, [name, 0, name, [v.D, v.VK]])]]
                for pair in ([groups[n][0], root], [root, groups[n][0]]):
                    cells = frame(pair, prior)
                    allowed = name == "unrelated"
                    require(independent(cells[1]) == allowed, "enrolled identity cut")
                    if not allowed:
                        old = deepcopy(cells[1])
                        index = 1 - pair.index(root)
                        for tag in ("Principal", "GlobalId"):
                            key = encode([tag, name])
                            altered = deepcopy(cells[1])
                            altered[index][0].remove(key)
                            require(not independent(altered), "other actor read must remain")
                            old[index][0].remove(key)
                        require(independent(old), "both actor reads omitted")
                    yield 312, [[*tape[:n], cells]], allowed
    if label == "published":
        change = deepcopy(tape)
        keys = change[8][1][0][0]
        keys.remove(encode(["Role", "acme", "usr_alice", 5]))
        yield 312, [change], False
        for seq in [("RunnerRepo", "acme", "run_1"), ("KeyOwner", 2, "run_1")]:
            change = deepcopy(tape)
            change[8][1][0][0].remove(encode(seq))
            yield 312, [change], False
