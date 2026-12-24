"""Independent restack, prose edit, reversal and clock-vote history.

The positive history introduces each RevisionHeader in a fresh Pack and
records an admission before automatic landing. Keep empty Pack lists
and a missing admission as independent negative controls.
"""

from . import core_wire as w
from .history_fold import logged_preimage
from .log_fixtures import FixtureKey, digest, incarnation, named, pack, signed_branch
from .wire import encode, require


def history(tool, temp, f, *, fresh, queued=True):
    repo = "payroll"
    entries = [w.canonical(raw)[3] for raw in f.frames]
    _, start, tree, intent = entries[4][1][2][:4]
    bootstrap = entries[8][1][2][1][4]
    stub = entries[6][0][2][0]
    requests = f.requests.copy()
    media = {m[0]: p for m, p in zip(f.catalog, f.packs, strict=True)}
    lead = FixtureKey(tool, temp, 1, "bob_rotated_mldsa")
    owner = FixtureKey(tool, temp, 2, "alice_root")
    standby = FixtureKey(tool, temp, 1, "node_standby_mldsa")

    def add(n, *members):
        seq = sorted(members, key=lambda x: x[0][1])
        data, m = pack(repo, incarnation(2, n), seq)
        media[m[0]] = data
        return m

    def member(k, domain, value):
        raw = encode(value)
        return named(domain, raw), k, raw

    def blob(data):
        return digest(data), 3, data

    def item(file):
        return [file[0], file[0], False, False, len(file[2])]

    def leaf(file):
        return [0, item(file)]

    def change(file):
        return [0, [*item(file), None, None]]

    def tree_record(*rows):
        return member(1, "tree", [1, False, False, list(rows)])

    policy = member(
        13,
        "policy",
        [
            1,
            [0],
            1,
            [],
            [],
            {},
            {},
            {
                "main": [
                    True,
                    True,
                    8,
                    4,
                    1,
                    [0, 1, 2],
                    True,
                    True,
                    [],
                    [],
                    ["ast:markdown_docs_only"],
                ]
            },
            {},
            [],
            [],
        ],
    )
    raw = blob(policy[2])
    old = blob(b"band_1=100\n")
    new = blob(b"band_1=100\nband_2=200\n")
    approved = blob(b"# Payroll\n\nInitial bands.\n")
    edited = blob(b"# Payroll\n\nInitial bands updated prose after restack.\n")
    directory = tree_record(["policy.cbor", leaf(raw)])
    wvn = [".wvn", [2, [directory[0], False, False]]]

    def tree_at(band, document=None, protected=True):
        return tree_record(
            *([wvn] if protected else []),
            *([["README.md", leaf(document)]] if document else []),
            ["bands.txt", leaf(band)],
        )

    voted = tree_at(old, approved, False)
    mid = tree_at(new)
    projected = tree_at(new, approved)
    final = tree_at(new, edited)

    def revision(name, base, parents, edits, root, kind, thread, clock):
        credit = ["usr_bob", 0, "usr_bob", None, None, "thr_" + thread, None, None]
        return member(
            6,
            "rev",
            [
                1,
                repo,
                "chg_pay_" + name,
                base,
                parents,
                [0, edits],
                root[0],
                intent,
                True,
                kind,
                None,
                credit,
                clock,
            ],
        )

    middle = revision(
        "mid",
        start,
        [],
        {".wvn/policy.cbor": change(raw), "bands.txt": change(new)},
        mid,
        1,
        "pmid",
        12100,
    )
    left = revision(
        "2", start, [], {"README.md": change(approved)}, voted, 1, "p2a", 12105
    )
    right = revision(
        "2", middle[0], [left[0]], {"README.md": change(edited)}, final, 2, "p2b", 12140
    )
    reverse = revision(
        "rev", right[0], [], {"README.md": [4, []]}, mid, 6, "prev", 12200
    )
    first = [
        add(29, new, approved, edited, raw),
        add(
            31,
            directory,
            voted,
            projected,
            mid,
            final,
            middle,
            left,
            policy,
            *(() if fresh else (right, reverse)),
        ),
    ]
    sibling = [add(32, approved), add(33, voted, left)]
    second = [add(34, right)] if fresh else []
    third = [add(35, reverse)] if fresh else []

    def request(tag, body, idem, actor, key):
        row = [*body, actor, actor, "idem_" + idem, None, None]
        e = [repo, tag, row]
        encoded = encode(logged_preimage(e))
        requests[row[-3]] = encoded
        row[-2] = named("req", encoded)
        preimage = encode([1, repo, tag, *row[-5:-1]])
        row[-1] = [0, [key.kid, key.sign("caller-auth", preimage)]] if key else [2, []]
        return e

    def publish(rev, added, idem):
        header = w.canonical(rev[2])
        return request(
            10,
            [header[2], rev[0], header[6], intent, header[4], [rev[0]], 1, added],
            idem,
            "usr_bob",
            lead,
        )

    def approval(rev, base, name, time):
        header = w.canonical(rev[2])
        msg = encode(
            [
                1,
                repo,
                header[2],
                "main",
                rev[0],
                header[6],
                base,
                "usr_alice",
                "usr_alice",
                0,
                "thr_" + name,
                time,
            ]
        )
        return [msg, [0, owner.kid], owner.sign("approval", msg)]

    def log(signed, name):
        idem = "idem_ap_b" + name
        preimage = encode([1, repo, signed, idem])
        requests[idem] = preimage
        return [repo, 12, [signed, idem, named("req", preimage)]]

    def land(number, rev, approval, time, idem, added):
        header = w.canonical(rev[2])
        automatic = number == 2
        revert = [right[0], [right[0]], [], True] if number == 3 else None
        before = bootstrap if number == 1 else policy[0]
        row = [
            header[2],
            approval,
            rev[0],
            header[3],
            header[6],
            projected[0] if automatic else None,
            intent,
            time,
            True,
        ]
        window = [
            repo,
            "main",
            header[3],
            before,
            policy[0],
            [row],
            [],
            [],
            [],
            [*first, *added],
            None,
            revert,
        ]
        return request(
            17,
            [incarnation(2, 8000 + number), window],
            idem,
            "node_standby" if automatic else "usr_alice",
            None if automatic else owner,
        )

    a = approval(middle, tree, "amid", 12110)
    b = approval(left, tree, "a2a", 12112)
    c = approval(reverse, final[0], "arev", 12210)
    tail = [
        (12105, [publish(middle, first, "bmid"), publish(left, sibling, "b2a")]),
        (12115, [log(a, "mid"), log(b, "2a")]),
        (12120, [land(1, middle, a, 12120, "l_pmid", [])]),
        (12145, [publish(right, second, "b2b")]),
        (12160, [land(2, right, b, 12160, "l_p2_auto", second)]),
        (12205, [publish(reverse, third, "brev")]),
        (12220, [land(3, reverse, c, 12220, "l_prev", [*second, *third])]),
    ]
    if queued:
        entry = request(16, [[0, [1, "main", "chg_pay_2", right[0], None, None]]],
                        "log_queue", "usr_alice", owner)
        tail.insert(4, (12155, [entry]))
    state = signed_branch(f, 16, tail, media, requests, owner, None, standby)
    checkpoint = named("jframe", w.canonical(state.frames[-2])[0])
    clock = 100_000_000
    vote = owner.signed(
        "op-sign",
        [
            1,
            2,
            "usr_alice",
            "idem_adv1",
            12225,
            2 * clock,
            [9, [clock, "resume_after_maintenance"]],
        ],
    )
    frame = [None, 9, [len(state.frames) - 1, checkpoint, stub, stub, clock, [vote]]]
    sample = signed_branch(
        state, len(state.frames), [(clock, [frame])], media, requests, owner, None, standby
    )
    return sample, [tree, voted[0], mid[0], projected[0], final[0]], policy[0]


def assess(sample, roots, policy, *, fresh):
    from .receipt_vectors import observations, tree_nodes, GEAR, swap

    packs, members, facts, codec = observations(sample, "payroll")
    nodes = tree_nodes(members, *roots)
    sources = [
        list(map(list, packs.items())),
        [],
        list(facts.values()),
        codec,
        GEAR,
        [],
    ]
    entries = [w.canonical(raw)[3] for raw in sample.frames]
    for n in range(16, 25):
        valid = fresh or n not in (19, 22)
        yield 205, [sample.frames[n]], [e[1] for e in entries[n]] if valid else None
        for e in entries[n]:
            require(w.entry(e) == valid, "publication pack cardinality")
            yield 204, [encode(e)], e[1] if valid else None
    if not fresh:
        return
    for i in (18, 21, 23):
        e = encode(entries[i][0])
        yield 378, [sample.frames[:i], 17, e, 0, nodes, sources], i != 23
        yield 378, [sample.frames[:i], None, e, 0, nodes, sources], True
        yield 378, [sample.frames[: i + 1], None, e, 0, nodes, sources], False
        yield 378, [sample.frames[: i + 1], 17, e, 0, nodes, sources], False
    final = encode(entries[23][0])
    yield 377, [sample.frames[:23], final, nodes, [], sources], True
    yield 377, [sample.frames[:22], final, nodes, [], sources], True
    yield 377, [sample.frames[:21], final, nodes, [], sources], False
    args = [b"payroll", b"main", policy, roots, nodes, [], sources]
    yield 355, args, True
    yield 355, swap(args, 1, b"dev"), False
    yield 355, swap(args, 5, [b"README.md"]), False
    for i, j in ((1, 0), (2, 0), (3, 2), (4, 2)):
        yield 355, swap(args, 3, swap(roots, i, roots[j])), False


def cases(tool, temp, f, *, probe=True):
    from .consumer_vectors import pinned

    if probe:
        missing, *_ = history(tool, temp, f, fresh=True, queued=False)
        denial = ("ERR_WRITER_AUTO_NOT_QUEUED: WriterAutonomous CommitLanding requires "
                  "active QueueEntry with expected_rev == item.revision_id")
        require(not pinned(temp, missing, 0, denial=denial), "approval alone cannot land")
    for fresh, tip in (
        (False, "33bd28f3db6b7e759ebb5d9336e87df8a54bd17a2d1abfc7a28d238bc319861c"),
        (True, "0a654f40b6cd49b793bb902176f9ea8e4e4bef6e0892efe2ea4127ee43b9a0a9"),
    ):
        sample, roots, policy = history(tool, temp, f, fresh=fresh)
        require(
            named("jframe", w.canonical(sample.frames[-1])[0])[1].hex() == tip,
            "restack fork tip",
        )
        if probe:
            denial = None if fresh else "PublishRevision added_packs must contain 1..256 packs"
            for i in (0, 2):
                require(pinned(temp, sample, i, denial=denial) == fresh, "restack Pack closure")
        yield from assess(sample, roots, policy, fresh=fresh)
