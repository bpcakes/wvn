"""Resolver probes using the admitted-prefix interface of CheckHistory.

The controls start at the independent history containing a governing
policy. Alternate suffixes use the fixture keys to exercise projection
at different ordinal cuts. Their signatures and shapes are checked here.
Projection tests make no claim of landing or authority admission for a
synthetic suffix, especially one containing an unauthorized settlement.
"""

from . import core_wire as w
from .log_bytes import Signatures, declared_seeds, header_root, slots_for_history
from .log_fixtures import FixtureKey, components, merkle, named
from .receipt_vectors import tree_nodes, augmented, swap
from .wire import encode, require


def cases(fixture, members, actions, reader, tool, temp):
    frames = fixture.frames
    seeds = declared_seeds(slots_for_history(frames), None)
    writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
    owner = FixtureKey(tool, temp, 2, "alice_root")
    verifier = Signatures(tool, temp)
    for k in (writer, owner):
        verifier.enroll(k.kid, k.vk)

    def extend(prefix, clock, entries):
        last = w.canonical(prefix[-1])[0]
        require(w.canonical(last)[5] < clock, "increasing journal clock")
        i = len(prefix)
        root = merkle(components(seeds, i, entries))
        require(
            root == header_root([[0, e] for e in entries], seeds, i),
            "ordered member commitments",
        )
        hdr = [
            1,
            i,
            named("jframe", last),
            1,
            "node_primary",
            clock,
            len(entries),
            root,
        ]
        sig = writer.signed("jframe-sig", hdr)
        verifier.verify("jframe-sig", *sig)
        raw = encode([*sig, entries])
        require(w.shape(w.canonical(raw)), "alternative SignedJournalFrame")
        return [*prefix, raw]

    def grant(allow):
        req = [
            1,
            1,
            "usr_alice",
            "idem_access_" + str(int(allow)),
            1200,
            5000,
            [7, [1, [allow, "acme", "run_1"]]],
        ]
        op = owner.signed("op-sign", req)
        verifier.verify("op-sign", *op)
        return ["acme", 7, [op]]

    control = w.canonical(frames[7])[3][0]
    pub = w.canonical(frames[4])[3][0]
    receipt = w.canonical(w.canonical(members[(*control[2][6], 9)])[0])
    root, scope = receipt[8:10]
    ((a, b, _),) = (k for k in members if k[2] == 13)
    policy = [a, b]
    cfg = dict(w.canonical(members[(*policy, 13)])[5].items)
    require(
        cfg[receipt[3]][0] == receipt[4] and cfg[receipt[3]][5] is None,
        "governing policy",
    )
    require(root == pub[2][2], "base root")
    tree = w.canonical(members[(*root, 1)])
    future = swap(tree, 3, sorted([["guide.md", [1, [b"main.rs"]]], *tree[3]]))
    cand, src = augmented(reader, 1, future, 760)
    trees = [*tree_nodes(members, root, control[2][9]), cand]
    now = 1355
    context = [
        b"acme",
        receipt[3].encode(),
        policy,
        now,
        cand,
        scope,
        root,
        scope,
        trees,
    ]
    prefix = frames[:8]

    def positions(i=6, j=7):
        return [
            j,
            0,
            encode(control),
            *[[i, offset, e] for offset, e in enumerate(actions)],
        ]

    q = positions()
    direct = swap(context, 4, root)

    def trial(
        expected,
        *,
        history=prefix,
        ctx=context,
        row=q[3],
        qual=q,
        source=src,
        gens=(0, 0),
    ):
        args = [history, ctx, row, qual, source]
        require(len(encode([1, 295, *args])) < (4 << 20), "history probe transport")
        return [295, args, None if expected is None else [*gens, expected]]

    yield trial(True)
    yield trial(True, ctx=direct, qual=None, history=frames[:7])
    yield trial(False, qual=None)
    yield trial(False, history=frames[:7])
    yield trial(False, ctx=swap(context, 3, receipt[21] - 1))
    yield trial(False, ctx=swap(context, 3, 1265))
    yield trial(False, history=frames[:6])
    yield trial(None, history=[*frames[:3], *frames[4:8]])
    yield trial(None, history=[*prefix, frames[7]])
    for i, val in ((0, 6), (1, 1), (2, actions[0][0]), (3, q[4]), (4, q[5]), (5, q[3])):
        yield trial(False, qual=swap(q, i, val))
    for i in range(3):
        at = q[3 + i]
        for j, val in ((0, 5), (1, (i + 1) % 3), (2, swap(at[2], 5, 1259))):
            yield trial(False, qual=swap(q, 3 + i, swap(at, j, val)))
    for i, val in (
        (0, 5),
        (1, 1),
        (2, swap(actions[0], 4, 2)),
        (2, swap(actions[0], 5, 1259)),
    ):
        yield trial(False, row=swap(q[3], i, val))

    # An intermediate withdrawal at any of the three cuts is visible.
    # A later re-grant cannot rehabilitate an invalid historical cut.
    off, on = grant(False), grant(True)
    denied = extend(prefix, 1290, [off])
    yield trial(False, history=denied)
    yield trial(True, history=extend(denied, 1300, [on]))
    between = extend(frames[:7], 1265, [off])
    late = extend(extend(between, 1275, [control]), 1290, [on])
    yield trial(False, history=late, qual=positions(j=8))
    # Same-tree reuse depends only on the settlement and decision cuts.
    yield trial(True, history=late, ctx=direct, qual=None)
    early = extend(frames[:6], 1230, [off])
    early = extend(early, 1260, w.canonical(frames[6])[3])
    early = extend(early, 1270, [on])
    early = extend(early, 1275, [control])
    q2 = positions(7, 9)
    yield trial(False, history=early, qual=q2, row=q2[3])
    yield trial(False, history=early, ctx=direct, qual=None, row=q2[3])

    # A tag 17 window determines both lists of duties. The first case
    # uses the exact signed frame at ordinal 8. The alternate windows
    # test local check projection only. Other admission rules such as
    # the caller signature and head CAS have independent tests.
    local = [b"rust:compile"]
    strict = [scope, scope, q[3], None]
    proof = [*strict[:3], q]

    def admit(
        want,
        *,
        history=prefix,
        incoming=frames[8],
        index=0,
        items=trees,
        candidates=(strict,),
        catalog=src,
    ):
        args = [history, incoming, index, items, [], list(candidates), catalog]
        require(len(encode([1, 350, *args])) < (4 << 20), "landing evidence transport")
        return 350, args, want

    candidate_only = [[], local, []]
    yield admit(candidate_only)
    yield admit(candidate_only, candidates=[proof])
    yield admit(None, items=trees[1:])
    yield admit(None, candidates=[])
    yield admit(None, candidates=[[scope, scope, q[4], None]])
    yield admit(None, candidates=[[scope, scope, q[5], None]])
    yield admit(None, candidates=[[root, scope, q[3], None]])
    yield admit(None, history=frames[:7])
    yield admit(None, index=1)
    yield admit(None, index=2)
    for erased in (policy, root, scope, control[2][6], receipt[13]):
        yield admit(None, catalog=swap(src, 1, [erased]))

    def project(history, *, both=False, ids=None, changed=False, alternate_policy=None):
        slots = w.canonical(frames[8])[3]
        win = slots[0][2][1]
        if ids is not None:
            win[6] = ids
        last = win[5][-1]
        if changed or both:
            newer = cand if changed else root
            last[2] = named("rev", b"alternate")
            last[4] = newer
            last[5] = root
        if both:
            win[2] = pub[2][1]
            win[3] = policy
            last[3] = win[2]
        if alternate_policy is not None:
            win[4] = alternate_policy
        return extend(history, 1400, slots)[-1]

    yield admit(None, incoming=project(prefix, ids=[]))
    yield admit(None, incoming=project(prefix, ids=[control[2][7]]))
    yield admit(None, incoming=project(prefix, alternate_policy=root))
    for both in (True, False):
        history = frames[:9] if both else prefix
        want = [local if both else [], local, []]
        same = project(history, both=both)
        other = project(history, both=both, changed=True)
        yield admit(want, history=history, incoming=same)
        yield admit(None, history=history, incoming=other)
        yield admit(want, history=history, incoming=other, candidates=[proof])
        yield admit(
            None,
            history=history,
            incoming=other,
            candidates=[swap(proof, 3, swap(q, 0, 6))],
        )
    yield admit(None, history=denied, incoming=project(denied))
    yield admit(
        None,
        history=late,
        incoming=project(late, changed=True),
        candidates=[swap(proof, 3, positions(j=8))],
    )
    yield admit(candidate_only, history=late, incoming=project(late))
    yield admit(
        None,
        history=early,
        incoming=project(early),
        candidates=[[scope, scope, q2[3], None]],
    )

    # The affected set on a tag 17 landing is an explicit input. Leave
    # every observed Receipt unmodified while projecting these records.
    yield trial(True, history=frames[:9])
    for repo, changed, all_scopes, gens, accept in (
        ("acme", [scope], False, (0, 1), False),
        ("acme", [], True, (1, 0), False),
        ("acme", [root], False, (0, 0), True),
        ("payroll", [scope], False, (0, 0), True),
        ("payroll", [], True, (0, 0), True),
    ):
        landing = w.canonical(frames[8])[3]
        entry = next(e for e in landing if e[0] == repo)
        window = entry[2][1]
        window[11] = [window[5][0][2], [window[5][0][2]], changed, all_scopes]
        yield trial(accept, history=extend(prefix, 1290, landing), gens=gens)
    parity = w.canonical(w.canonical(members[(*control[2][7], 9)])[0])[9]
    require(parity != scope, "separate parity generation")
    landing = w.canonical(frames[8])[3]
    window = landing[0][2][1]
    window[11] = [window[5][0][2], [window[5][0][2]], [parity], False]
    alt = extend(prefix, 1290, landing)
    yield trial(False, history=alt)
    yield trial(True, history=alt, qual=None, ctx=direct)
    for n in (14, 15, 16):
        time = w.canonical(w.canonical(frames[n - 1])[0])[5]
        yield trial(
            n == 14,
            history=frames[:n],
            ctx=swap(context, 3, time),
            gens=(int(n > 14), 0),
        )
