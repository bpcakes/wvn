"""Minimal MergeTrain admission, single-entry effects and S03 order controls."""

from copy import deepcopy
from itertools import permutations, product

from . import core_wire as w
from .access_matrix import checked, group, frame
from .branch_vectors import Branch
from .consumer_vectors import pinned
from .frame_access import Footprints, independent
from .group_vectors import fenced, group_specs, observation, replay, wire
from .log_fixtures import signed_branch
from .wire import encode, require


def auto(entry):
    e = deepcopy(entry)
    e[2][-5:-3] = ["node_primary"] * 2
    e[2][-1] = [2, []]
    return e


def actions(q, events, add=(), *, valid=True):
    """Apply local edits from the raw records, with no graph traversal."""
    for r in ("payroll", "acme", "web"):
        live = {
            (br, name): [n, rev[1]]
            for repo, _, ((_, (n, br, name, rev, _, _)), *_) in q
            if repo == r
        }
        high = max((x[0] for x in live.values()), default=0)
        for repo, tag, body in events:
            if repo != r:
                continue
            if tag == 16:
                live.pop(tuple(body[0][1][:2]), None)
            else:
                for key in list(live):
                    if key[1] == body[0]:
                        if tag == 10 and body[-1][0] == 2:
                            live[key][1] = body[1][1]
                        else:
                            del live[key]
        for repo, _, ((_, (n, br, name, rev, _, _)), *_) in add:
            if repo == r:
                high = max(high, n)
                live[br, name] = [n, rev[1]]
        yield 379, [r.encode(), wire(q), wire(events), wire(add)], [
            valid, True, high, list(live.values())
        ]


def blocked(names, entries):
    """Both original two-slot orders conflict on RepoQueueSeq."""
    s = Footprints()
    cuts = [[wire(es), s.apply(es)] for es in entries[:-1]]
    last = frame(entries[-1], s)
    overlap = len(entries[-1]) == 2
    require(independent(last[1]) != overlap, "frozen " + names)
    if overlap:
        token = encode(["RepoQueueSeq", "payroll"])
        i = next(i for i, (_, wkeys) in enumerate(last[1]) if token in wkeys)
        require(token in last[1][1 - i][0], "shared sequence read")
        missed = deepcopy(last)
        missed[1][1-i][0].remove(token)
        require(independent(missed[1]), "sequence is the deciding reservation")
    return 312, [cuts + [last]], not overlap


def admission_cases(b, temp, first, withdraw, *, probe, authority):
    """Reuse the Change on another branch before and after releasing it.

    The new Enqueue is solo, has a fresh admission number and shares no
    group with the old row. Only the live (Repository, Change) can block it.
    """
    repo = first[0]
    _, branch, name, rev, _, _ = first[2][0][1]
    full = "Enqueue requires existing non-queued Change with sole conflict-free head == expected_rev"
    for target, release in ((branch, False), ("next", False), ("next", True)):
        request = [0, [2, target, name, rev, None, None]]
        again = b.client(16, [request], "second_" + target)
        history = [(1320, [first])]
        steps = [([], [first], [])]
        if release:
            history.append((1330, [withdraw]))
            steps.append(([withdraw], [], []))
        history.append((1340, [again]))
        steps.append(([], [again], []))
        yield replay(repo, steps, observation(2, [2]) if release else None)
        signed = b.snapshot(*history)
        if probe:
            for i in (0, 2):
                accepted = pinned(temp, signed, i, denial=None if release else full)
                require(accepted == release, "one active admission across branches")
        if authority is not None:
            from .journal_vectors import returning

            expect = {repo: (2, [2]), "acme": (0, [])} if release else None
            yield from returning(authority, signed, expect)


def order_cases(tool, temp, base, *, probe, authority, emit=None):
    """Signed frame 14, swapping just two already signed payloads.

    The group ID is active only on main. Enqueue on next declares a
    different local Change and reuses that ID. A simultaneous membership
    transfer tests both serial evaluations against a pre-frame check.
    """
    repo = "payroll"
    b = Branch(tool, temp, base)
    b.prior = b.tree = None
    b.repo = repo

    def issue(n, br, name, now, label):
        b.change = name
        pub = b.submit(now, name)
        b.vote(pub[2][1], pub[2][2], now=now + 1, suffix=label, branch=br)
        specs, _ = group_specs(905, [(repo, br, name), ("acme", "main", "peer")],
                               salts=[bytes([n]) * 32, bytes([93]) * 32])
        return b.client(16, [[0, [n, br, name, pub[2][1], None, specs[0]]]], f"put{n}{br}")

    x = issue(1, "main", "chg_one", 1300, "first")
    y = issue(2, "next", "chg_two", 1310, "second")
    wd = b.client(16, [[1, ["main", "chg_one"]]], "withdraw")
    yield from admission_cases(b, temp, x, wd, probe=probe, authority=authority)
    duplicate = ("ERR_COLAND_GROUP_DUPLICATE_REPO: co_land_group already has "
                 "an active QueueEntry in this repository")
    for suffix, denial in (
        ([(1330, [wd, y])], "PS-MUT-00 intra-frame footprint conflict between entry 1 and 0"),
        ([(1330, [y, wd])], "PS-MUT-00 intra-frame footprint conflict between entry 0 and 1"),
        ([(1330, [y])], duplicate),
        ([(1330, [wd]), (1340, [y])], None),
    ):
        signed = b.snapshot((1320, [x]), *suffix)
        events = [w.canonical(raw)[3] for raw in signed.frames]
        require(events[13:] == [[x], *(s for _, s in suffix)], "order witness suffix")
        yield blocked("group occupancy", events)
        if probe:
            for i in (0, 2):
                require(pinned(temp, signed, i, denial=denial) == (denial is None),
                        "group availability must match the pinned serial result")
            if emit:
                emit(14, suffix, denial)
        if authority is not None:
            from .journal_vectors import returning

            # Pre-frame membership rejects both orders. The next frame is free.
            expect = {"payroll": (2, [2]), "acme": (0, [])} if len(suffix) == 2 else None
            yield from returning(authority, signed, expect)

    # Remove the group altogether. The same disjoint Change names no
    # longer trigger the secondary occupancy test. Both slots are visible.
    def solo(event, key):
        op = deepcopy(event[2][0])
        op[1][-1] = None
        return b.client(16, [op], key)

    left, right = solo(x, "first_solo"), solo(y, "second_solo")
    for pos, items in enumerate(([wd, right], [right, wd])):
        signed = b.snapshot((1320, [left]), (1330, items))
        frames = [w.canonical(raw)[3] for raw in signed.frames]
        yield blocked("same-Repository queue without groups", frames)
        if probe:
            reason = f"PS-MUT-00 intra-frame footprint conflict between entry {1-pos} and {pos}"
            require(not pinned(temp, signed, 0, denial=reason),
                    "full verifier must enforce the reservation")
            require(not pinned(temp, signed, 2, denial=reason),
                    "filtered verifier must enforce the same visible reservation")
            if emit:
                print("PASS ungrouped pair", pos, "both readers reject", reason)
        if authority is not None:
            yield from returning(authority, signed, None)
        yield from actions([left], [wd], [right], valid=False)

    yield 394, [wire([x]), encode(wd), encode(y)], [True, False, False]
    yield from actions([x], [wd], [y], valid=False)
    yield fenced([x], y, exits=[wd], allowed=False, before=False, after=True)
    for k in (1, 2):
        edit = b.client(11, ["chg_one", k], "clear" + str(k))
        yield 394, [wire([x]), encode(edit), encode(y)], [True, False, False]
        yield fenced([x], y, exits=[edit], allowed=False, before=False, after=True)
        for order in permutations([edit, y]):
            yield blocked("local lifecycle", [order])
    spare = deepcopy(y)
    spare[2][0][1][-1] = None
    yield 394, [wire([x]), encode(wd), encode(spare)], [True, True, True]
    yield from actions([x], [wd], [spare], valid=False)
    # The two effects commute, but waiting a frame is the
    # explicit batching cost of the shared RepoQueueSeq read.
    yield fenced([x], spare, exits=[wd], allowed=False, before=True, after=True)
    yield fenced([x], spare, allowed=True, before=True, after=True)
    yield 394, [[], encode(wd), encode(spare)], [False, False, True]
    yield 394, [wire([x]), encode(wd), encode(y) + b"x"], None
    changed = deepcopy(y)
    changed[2][0][1][5][0] = x[2][0][1][5][0]
    for owner in ("acme", "payroll"):
        pre = deepcopy(x)
        pre[0] = owner
        for with_group, other_scope, removing in product((False, True), repeat=3):
            add = deepcopy(changed)
            add[0] = "web" if other_scope else owner
            if not with_group:
                add[2][0][1][5] = None
            e = deepcopy(wd)
            e[0] = owner
            if not removing:
                e[2][0][1][1] = "third"
            overlap = with_group and not other_scope
            yield 394, [wire([pre]), encode(e), encode(add)], [
                removing, removing and not overlap, not removing or not overlap
            ]


def ancestor_cases(tool, temp, base, *, probe, authority, emit=None):
    """The direct parent stays queued in both orders. Its parent moves."""
    b = Branch(tool, temp, base)
    b.prior = b.tree = None
    b.repo = "payroll"
    publications = []
    for i, name in enumerate(("chg_X", "chg_B", "chg_C")):
        b.change = name
        now = 1300 + 10 * i
        p = b.submit(now, name)
        b.vote(p[2][1], p[2][2], now=now + 1, suffix=f"issue{i}")
        publications.append(p)

    def enroll(n, idx, parent):
        item = publications[idx][2]
        op = [0, [n, "main", item[0], item[1], parent, None]]
        return b.client(16, [op], f"put{n}")

    x = enroll(1, 0, None)
    middle = enroll(2, 1, "chg_X")
    child = enroll(3, 2, "chg_B")
    withdraw = b.client(16, [[1, ["main", "chg_X"]]], "withdraw")
    clear = b.client(11, ["chg_B", 2], "clear")
    retry = enroll(4, 0, "chg_C")
    prefix = [(1340, [x]), (1350, [middle]), (1360, [child]), (1370, [withdraw])]
    cycle = "Enqueue depends_on_change cycle"
    for suffix, denial in (
        ([(1380, [clear, retry])], "PS-MUT-00 intra-frame footprint conflict between entry 1 and 0"),
        ([(1380, [retry, clear])], "PS-MUT-00 intra-frame footprint conflict between entry 0 and 1"),
        ([(1380, [retry])], cycle),
        ([(1380, [clear]), (1390, [retry])], None),
    ):
        signed = b.snapshot(*prefix, *suffix)
        events = [w.canonical(raw)[3] for raw in signed.frames]
        require(events[15:] == [es for _, es in prefix + suffix], "dependency witness suffix")
        yield blocked("indirect ancestry", events)
        if probe:
            for i in (0, 2):
                require(pinned(temp, signed, i, denial=denial) == (denial is None),
                        "dependency walk must match the pinned serial result")
            if emit:
                emit(19, suffix, denial)
        if authority is not None:
            from .journal_vectors import returning

            expect = {"payroll": (4, [3, 4]), "acme": (0, [])} if len(suffix) == 2 else None
            yield from returning(authority, signed, expect)

    # The pre-frame walk rejects either order before the removal.
    # A subsequent frame sees the first gap at B and can admit X.
    q = [middle, child]
    yield 393, [wire(q), encode(retry), encode(clear)], [
        True, False, False, [b"chg_C", b"chg_B", b"chg_X"], [b"chg_C", b"chg_B"]
    ]
    yield from actions(q, [clear], [retry], valid=False)
    yield fenced(q, retry, exits=[clear], allowed=False, before=False, after=True)
    yield fenced([child], retry, allowed=True, before=True, after=True)
    history = [([], [row], []) for row in (x, middle, child)] + [([withdraw], [], [])]
    yield replay("payroll", history + [([clear], [retry], [])], None)
    yield replay("payroll", history + [([clear], [], []), ([], [retry], [])],
                 observation(4, [3, 4]))

    # Compare every possible ancestor cut, including the first absent
    # row. At depth 65 the old walk fails closed before lookup 65.
    for depth in (1, 2, 3, 63, 64, 65):
        chain = []
        for n in range(1, depth + 1):
            row = deepcopy(x)
            parent = None if n == depth else f"a{n + 1}"
            row[2][0][1] = [n, "main", f"a{n}", x[2][0][1][3], parent, None]
            chain.append(row)
        fresh = deepcopy(retry)
        fresh[2][0][1][0] = depth + 1
        fresh[2][0][1][4] = "a1"
        path = [f"a{n}".encode() for n in range(1, min(64, depth) + 1)]
        for idx in range(1, depth + 2):
            edit = deepcopy(clear)
            edit[2][0] = f"a{idx}"
            yield 393, [wire(chain), encode(fresh), encode(edit)], [
                idx > 1 and (depth <= 64 or idx <= 64), depth <= 64,
                idx > len(path), path, path[:idx]
            ]


def statuses():
    """Status is a property of the current head set, including divergent siblings."""
    old, rev = [1, b'o' * 32], [1, b'r' * 32]
    other = [2, b'r' * 48]
    for code, landed, queued, heads, cleared, approvals in product(
        range(8), ([], [old], [rev, old]), (False, True),
        ([], [rev], [old, rev], [other], [rev, old], [other, old, rev]), (None, 0, 1),
        ([], [[0, rev]], [[1, old]], [[0, old], [1, other], [2, rev]])
    ):
        final = any(revision in landed for revision in heads)
        live = any((cleared is None or n > cleared) and heads == [r] for n, r in approvals)
        # The input flag describes the pre-cut. The sole admission is gone.
        withdrawn = (5 if final else 7 if code == 7 else
                     2 if len(heads) > 1 else 0 if not heads else 3 if live else 1)
        yield 395, [code, landed, queued, heads, cleared, approvals], [
            withdrawn, 5 if final else 6, None if final else 7,
            None if final or code == 7 else 2 if len(heads) > 1 else 0 if not heads else 1,
        ]


def cases(tool, temp, base, *, probe=True, authority=None):
    yield from statuses()
    yield from ancestor_cases(tool, temp, base, probe=probe, authority=authority)
    yield from order_cases(tool, temp, base, probe=probe, authority=authority)
    b = Branch(tool, temp, base)
    ac, pay = "acme", "payroll"
    b.prior = b.tree = None

    def publish(name, repo, now, g, n, parent=None):
        b.repo = repo
        b.change = "ch_" + name
        file = b"band_1=123\n" if name == "x" else None
        pub = b.submit(now, b.change, initial_file=file)
        b.vote(*pub[2][1:3], now=now + 10, suffix=name)
        args = [n, "main", b.change, pub[2][1], parent, g]
        return b.client(16, [[0, args]], "join_" + name)

    first, _ = group_specs(900, [(pay, "main", "ch_x"), (ac, "main", "ch_y")])
    second, _ = group_specs(910, [(ac, "main", "ch_z"), (pay, "main", "ch_v")])
    x = publish("x", pay, 1300, first[0], 1)
    y = publish("y", ac, 1320, first[1], 1)
    z = publish("z", ac, 1340, second[0], 2, "ch_y")
    v = publish("v", pay, 1360, second[1], 2)
    full = [x, y, v, z]

    def leave(repo, name):
        b.repo = repo
        return b.client(16, [[1, ["main", "ch_" + name]]], "leave_" + name)

    wx, wy, wv = leave(pay, "x"), leave(ac, "y"), leave(pay, "v")
    conflict = [0, [b.source[2][1][5][0][2]]]
    ev = auto(b.client(16, [[2, ["main", "ch_x", 1, conflict]]], "leave_x_evict"))
    short = [*b.rows, (1380, [x, y])]
    complete = [*short, (1390, [v, z])]
    reject = "CallerAuth::WriterAutonomous not permitted for this entry/actor"
    for events, deny, acme, payroll in (
        ([ev], None, [1, 2], [2]),
        ([wy], None, [2], [1, 2]),
        ([wx, wy, wv], None, [2], []),
        ([wv, wy, wx], None, [2], []),
        ([auto(wy), auto(wv)], reject, [], []),
        ([auto(wv), auto(wy)], reject, [], []),
    ):
        signed = signed_branch(base, 9, [*complete, (1400, events)], b.media, b.requests,
                               b.alice, b.writer)
        groups = [w.canonical(raw)[3] for raw in signed.frames]
        cuts = checked(groups)
        require(independent(cuts[-1][1]), "local edits on distinct Changes")
        yield 312, [cuts], True
        if probe:
            for i in ((0,) if deny else (0, 1, 2)):
                require(pinned(temp, signed, i, denial=deny) == (deny is None),
                        "single-entry replay")
        if authority is not None:
            from .journal_vectors import returning

            expect = None if deny else {ac: (2, acme), pay: (2, payroll)}
            yield from returning(authority, signed, expect)
        yield from actions(full, events, valid=deny is None)
        for repo, ids in ((ac, acme), (pay, payroll)):
            yield replay(repo, [([], [x, y], []), ([], [v, z], []), (events, [], [])],
                         None if deny else observation(2, ids))

    # Evict consumes the queue snapshot. A separate withdrawal on that
    # very branch still conflicts, but no partner withdrawal is necessary.
    for order in permutations([ev, wv]):
        yield group(order, False)

    b.repo = ac
    clear_child = b.client(11, ["ch_z", 2], "clear_z")
    for pair in permutations([wy, clear_child]):
        yield 312, [checked([pair])], True
        if probe:
            signed = signed_branch(base, 9, [*complete, (1400, list(pair))], b.media,
                                   b.requests, b.alice, b.writer)
            require(pinned(temp, signed, 0), "both orders clear the same two local rows")
        yield from actions(full, pair)
    for events in ([wy], [wx, wy, wv], [ev, wy], [ev, auto(wy)]):
        for order in permutations(events):
            valid = all(e[2][0][0] == 2 or e[2][-1][0] != 2 for e in events)
            yield from actions(full, order, valid=valid)
    # A missing immediate parent blocks a fresh admission. The retained
    # parent link of an existing child may legitimately end at a gap.
    for q, allowed in (([], False), ([x], False), ([y], True), ([x, y], True)):
        gid = z[2][0][1][5][0].encode()
        for spent in ([], [gid]):
            yield 393, [wire(q), encode(z), spent], [not spent, allowed]
    chain = []
    for i in range(66):
        e = deepcopy(z)
        e[2][0][1] = [i + 1, "main", f"c{i}", z[2][0][1][3],
                      None if i == 0 else f"c{i-1}", None]
        yield 393, [wire(chain), encode(e), []], [True, i <= 64]
        chain.append(e)
    loop = deepcopy(chain[0])
    loop[2][0][1][4] = "c3"
    yield 393, [wire(chain[1:4]), encode(loop), []], [True, False]
    yield 393, [wire(chain[2:4]), encode(loop), []], [True, True]

    # Every old five-field eviction must now be rejected at the decoder.
    for tail in ([], ["ch_y"]):
        bad = deepcopy(ev)
        bad[2][0][1].append(tail)
        yield 379, [pay.encode(), wire(full), [encode(bad)], []], None


def reproduce():
    """Replay the S03, candidate policy and selective retraction cases."""
    from pathlib import Path
    from tempfile import TemporaryDirectory
    from . import openssl, policy_vectors
    from .interop import TIPS
    from .log_interop import check, history, stage_reference

    def name(entry):
        _, tag, fields = entry
        if tag == 11:
            return f"WithdrawApprovals({fields[0]})"
        k, args = fields[0]
        if k == 0:
            return f"Enqueue({args[1]}, {args[2]})"
        return f"Withdraw({args[0]}, {args[1]})"

    observed = {14: [], 19: []}

    def report(start, suffix, denial):
        observed[start].append((len(suffix), denial is None))
        for i, (_, entries) in enumerate(suffix):
            outcome = "reject " + denial if denial and i == len(suffix) - 1 else "accept"
            if len(entries) == 2:
                outcome += " (same reason in both views)"
            print(start + i, " + ".join(map(name, entries)), "->", outcome, flush=True)

    tool = openssl()
    with TemporaryDirectory(prefix="queue-replay-") as directory:
        temp = Path(directory)
        stage_reference(tool, temp)
        primary = history(tool, temp)
        auth = check(primary, tool, temp)
        require(auth.tips[-1][1].hex() == TIPS["published"], "published tip")
        print("Full and payroll-filtered bundles at the same pre-frame cut")
        for create in (order_cases, ancestor_cases):
            records = create(tool, temp, primary, probe=True, authority=None, emit=report)
            for _ in records:
                pass
        for results in observed.values():
            require(results == [(1, False), (1, False), (1, False), (2, True)], "queue histories")
        print("S03 closed for both pairs in both views. The split retries succeed.", flush=True)

        def policy(repo, branch, expected):
            verdict = "accept" if expected else "reject ERR_UNCONFIGURED_BRANCH"
            print(f"Enqueue({repo}, {branch}) -> pinned reader and policy both {verdict}",
                  flush=True)

        records = policy_vectors.enqueue(tool, temp, primary, emit=policy)
        require(sum(1 for _ in records) == 21, "candidate branch probes")

        from .retract_histories import erasure_cases, overlaps, selective_history

        signed = selective_history(tool, temp, primary)
        require([v for _, _, v in signed] == [
            False, False, True, True, False, True, False, True, True, False, True, False
        ], "exact rollback, clean inverse, conflict and fix-forward controls")
        print("PASS both views preserve the clean region for LF and CRLF.", flush=True)

        require(sum(1 for _ in overlaps(tool, temp, primary)) == 8,
                "same-tip and overlapping retraction shapes")
        print("PASS a same-tip no-op qualifies only when it also restores the base Tree.",
              flush=True)

        def erasure(kind, erased, observed, by_tree):
            print(kind, "after erasure" if erased else "before erasure",
                  "dependency", observed, "Tree projection", by_tree, flush=True)

        rows = erasure_cases(tool, temp, primary, emit=erasure)
        from collections import Counter
        require(Counter(op for op, _, _ in rows) == {377: 27, 392: 20, 278: 16},
                "retraction, erasure and projection probes")
        print("PASS rollback denies the child in both views before and after erasure.",
              flush=True)
        from .merge_conflict_vectors import cases as conflicts

        runs = list(conflicts(tool, temp, primary, None))
        require(Counter(deny is None for _, _, deny in runs) == {True: 6, False: 4},
                "eviction decisions")
        print("PASS both views agree on ten conflict histories including multiple erasures,",
              "an earlier erasure, a ChunkManifest, clean edits and stale admissions.", flush=True)


if __name__ == "__main__":
    import subprocess
    import sys
    from . import ROOT, interop, review

    review.check_scope(review.load())
    if sys.argv[1:] == ["--replay"]:
        reproduce()
    elif sys.argv[1:]:
        sys.exit("Run python3 -B -m formal.runner.queue_exit_vectors")
    else:
        cmd, env = interop.vector_runtime()
        result = subprocess.run(
            cmd + ["-B", "-m", "runner.queue_exit_vectors", "--replay"], cwd=ROOT, env=env
        )
        sys.exit(result.returncode)
