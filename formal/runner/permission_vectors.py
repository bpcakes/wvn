"""Queue projections over type-checked slots and prior authenticated facts.

Operations 402..405 isolate the admission predicates. Mutations of signed
records below exercise wire, state and selector logic only. Signature checks
and end-to-end admission of the original histories run separately.
"""

from copy import deepcopy
from itertools import permutations, product

from . import core_vectors as v, core_wire as w
from .access_matrix import frame
from .branch_vectors import Branch, suffix
from .frame_access import Footprints, independent
from .group_vectors import paired_commands, wire
from .log_fixtures import digest
from .queue_exit_vectors import auto
from .wire import encode, require


def solitary(event):
    single = deepcopy(event)
    single[2][0][1][4:] = [None, None]
    return single


def constraints(grouped):
    """Dependency only, group only, and both on one QueueEntry."""
    dependent = solitary(grouped)
    dependent[2][0][1][4] = "chg_parent"
    both = deepcopy(grouped)
    both[2][0][1][4] = "chg_parent"
    return [dependent, grouped, both]


def blocks(first, exits, clears, pubs, landed):
    """Observe admission, interruption and every release of a local block."""
    q = solitary(first[0])
    _, br, change, rev, _, _ = q[2][0][1]
    key = [q[0].encode(), br.encode(), change.encode()]
    evict = auto(exits[0])
    evict[2][0] = [2, [br, change, 1, [0, [rev]]]]
    side = deepcopy(q)
    side[2][0][1][1] = "next"
    withdraw = exits[0]
    side_pop = deepcopy(withdraw)
    side_pop[2][0][1][0] = "next"
    abandoned = deepcopy(clears[0])
    abandoned[2][1] = 1
    other = deepcopy(pubs[0])
    other[2][0] = "new_change"
    writer = auto(q)
    edit = auto(pubs[0])
    exits_here = [withdraw, evict, clears[0]]
    # Foreign and other-Branch slots do not undo a same-site stop.
    neutral = [[], [other], [edit], [edit, edit], [first[1], clears[1]],
               [side, side_pop], [clears[0]], [abandoned]]
    for why, noise in product(exits_here, neutral):
        old = [q, why, *noise]
        for end, queued, blocked, allowed in (
            ([], False, True, True),
            ([writer], True, True, False),
            ([q], True, False, True),
            ([pubs[0]], False, False, True),
            ([landed[0]], False, False, True),
            ([side], False, True, True),
            ([pubs[0], writer], True, False, True),
            ([q, edit], True, False, True),
            ([q, withdraw, writer], True, True, False),
            ([q, edit, clears[0]], False, True, True),
        ):
            events = wire(old + end)
            for cut in (0, 1, len(old), len(events)):
                yield 402, [*key, events[:cut], events[cut:]], [queued, blocked, False, True, allowed]
    for prefix in ([], [first[1]], [side], [pubs[0]], [writer]):
        # A caller's Clear when this site is empty creates no new block.
        yes = prefix == [writer]
        yield 402, [*key, wire(prefix), wire([clears[0]])], [False, yes, False, True, True]

    # A caller solo Enqueue or CommitLanding is the only release. Try
    # every interruption boundary after each kind of caller declaration.
    declarations = constraints(first[0])
    for declared, why, noise in product(declarations, exits_here, neutral):
        start = [declared, why, *noise]
        for end, queued, blocked, constrained, allowed in (
            ([], False, True, True, True),
            ([writer], True, True, True, False),
            ([pubs[0]], False, False, True, True),
            ([pubs[0], edit, writer], True, False, True, False),
            ([q], True, False, False, True),
            ([landed[0]], False, False, False, True),
            ([pubs[0], q, withdraw, pubs[0], writer], True, False, False, True),
            ([side], False, True, True, True),
            ([declared, edit], True, False, True, True),
        ):
            events = wire(start + end)
            for cut in range(len(events) + 1):
                yield 402, [*key, events[:cut], events[cut:]], [
                    queued, blocked, constrained, True, allowed
                ]

    # No ordinary exit. A publication alone must not release the second
    # stop, even if a different constraint replaces the first one.
    for original, replacement in product([q, *declarations], repeat=2):
        locked = replacement != q
        start = [original, pubs[0], replacement]
        for end, queued, allowed in (
            ([], True, True),
            ([edit, pubs[0]], False, True),
            ([pubs[0], side, writer], True, not locked),
            ([pubs[0], first[1], solitary(first[1]), writer], True, not locked),
        ):
            events = wire(start + end)
            for cut in range(len(events) + 1):
                yield 402, [*key, events[:cut], events[cut:]], [
                    queued, False, locked, True, allowed
                ]


def ancestry(q):
    """Cover missing, stale, null and unlanded bases at every depth."""
    admission = auto(solitary(q))
    raw = encode(admission)
    ids = [admission[2][0][1][3], *(digest(bytes([i])) for i in range(1, 68))]
    bases = [digest(b"base" + bytes([i])) for i in range(68)]
    for count in (1, 2, 3, 5, 65):
        links = [[ids[i], bases[i], ids[i+1] if i+1 < count else None] for i in range(count)]
        done = bases[:count]
        for enable, code, blocked, constrained in product(
            (False, True), (1, 3, 6), (False, True), (False, True)
        ):
            yield 403, [raw, links, done, enable, code, blocked, constrained], (
                enable and code != 6 and not (blocked or constrained)
            )
        # A caller may declare either field. That does not make the
        # row a solo admission. The writer wire form itself is forbidden.
        for declared in constraints(q):
            args = [links, done, True, 1, False, False]
            yield 403, [encode(declared), *args], False
            yield 403, [encode(auto(declared)), *args], None
        for missing in range(count):
            partial = done[:missing] + done[missing+1:]
            zero = deepcopy(links)
            zero[missing][1] = None
            yield 403, [raw, links, partial, True, 1, False, False], False
            yield 403, [raw, zero, partial, True, 1, False, False], True
            broken = links[:missing] + links[missing+1:]
            yield 403, [raw, broken, done, True, 1, False, False], False
            cycle = deepcopy(links)
            cycle[missing][2] = ids[0]
            yield 403, [raw, cycle, done, True, 1, False, False], False
        # Older, unrelated caller history must not extend the walk.
        unrelated = [[ids[count], bases[count], None], *links]
        yield 403, [raw, unrelated, done, True, 3, False, False], True


def credentials(base, first, exits, pub, land, genesis):
    """Compare direct and delegated decisions at the same landing cut."""
    direct = solitary(first[0])
    client = w.canonical(base.extensions["delegated"].frames[8])[3][0]
    delegated = deepcopy(direct)
    delegated[2][1:3] = client[2][-5:-3]
    delegated[2][-1] = client[2][-1]
    # A delegated caller can set and explicitly release the same stop.
    key = [delegated[0].encode(), *(s.encode() for s in delegated[2][0][1][1:3])]
    for initial, solo in ((direct, delegated), (delegated, direct)):
        grouped = deepcopy(initial)
        grouped[2][0][1][5] = first[0][2][0][1][5]
        for declared in constraints(grouped):
            before = wire([declared, pub])
            yield 402, [*key, before, wire([auto(direct)])], [True, False, True, True, False]
            yield 402, [*key, before, wire([solo])], [True, False, False, True, True]
    chain = [w.canonical(raw) for raw, _ in client[2][-1][1][0]]
    issuer = genesis[0][2][4]
    require(len(chain) == 2 and all(link[4] for link in chain), "delegation depth")
    cases = (
        (direct, [[1, direct[2][2]], [0, direct[2][-1][1][0]]]),
        (delegated, [
            [1, delegated[2][2]], [4, issuer], [0, chain[0][3]],
            *([1, link[5]] for link in chain), *([3, link[1]] for link in chain), *([0, link[4][0]] for link in chain),
        ]),
        (auto(direct), []),
    )
    writer = auto(land)
    other = [[1, "other"], [0, v.D], [4, "other"], [3, bytes(16)]]
    for q, subjects in cases:
        require(w.entry(q) and w.entry(writer), "admission and landing schemas")
        ctx = Footprints()
        history = [[wire(es), ctx.apply(es)] for es in (genesis, [q])]
        signer = q[2][2]
        roles = [[None, signer.encode(), 0, True]]
        with_edit = [*history, [wire([auto(pub)]), ctx.apply([auto(pub)])]]
        for cut in (history, with_edit):
            for revoked in ([], other, *([s] for s in subjects), subjects + other):
                current = not any(s in revoked for s in subjects)
                for target, ok in ((writer, current), (land, True)):
                    yield 404, [cut, wire([q]), wire([target]), wire(revoked), roles], ok
            yield 404, [cut, [], wire([writer]), [], roles], False
            stale = deepcopy(q)
            stale[2][0][1][3] = v.D
            yield 404, [cut, wire([stale]), wire([writer]), [], roles], False
        # Last role observation wins. Revoking a grant is reversible,
        # whereas revoking a subject permanently blocks that admission.
        for scope, who, role in product((None, q[0], "web"), (signer, "stranger"), range(6)):
            key = [scope.encode() if scope else None, who.encode(), role]
            live = [*key, True]
            off = [*key, False]
            here = who == signer and ((scope is None and role == 0) or
                                      (scope == q[0] and role in (0, 1, 2)))
            for grants, ok in (([live], here), ([live, off], False), ([off, live], here)):
                yield 404, [with_edit, wire([q]), wire([writer]), [], grants], not subjects or ok
        read = frame([writer], ctx)
        expected = ctx.credentials(q[0], q[2][2], q[2][-1])
        require(len(expected) == len({encode(s) for s in subjects}) + (4 if subjects else 0),
                "QueueEntry credentials and every QueueManage role")
        yield 312, [[*with_edit, read]], True
        for key in sorted(expected):
            missing = deepcopy(read)
            missing[1][0][0].remove(key)
            yield 312, [[*with_edit, missing]], False
        for subject in subjects:
            revoke = [None, 8, [v.command(8, [subject, "retired"])]]
            for slots in permutations([writer, revoke]):
                proposed = frame(slots, ctx)
                require(not independent(proposed[1]), "queue credential read was missed")
                yield 312, [[*with_edit, proposed]], False
        if subjects:
            for scope, role in ((None, 0), (q[0], 0), (q[0], 1), (q[0], 2)):
                edit = [scope, 7, [v.command(7, [0, [False, scope, signer, role]])]]
                for slots in permutations([writer, edit]):
                    proposed = frame(slots, ctx)
                    require(not independent(proposed[1]), "same-frame QueueManage removal")
                    yield 312, [[*with_edit, proposed]], False
        after = [*with_edit, [wire([exits[0]]), ctx.apply([exits[0]])]]
        yield 404, [after, wire([q]), wire([writer]), [], roles], False
        # The stale caller's credentials leave the index on a fresh admission.
        replacement = auto(direct)
        updated = [*after, [wire([replacement]), ctx.apply([replacement])]]
        yield 404, [updated, wire([replacement]), wire([writer]), wire(subjects), []], True


def consumed(first, again, windows):
    """The all-Repository check applies even with independent local selectors."""
    for reuse in (False, True):
        new = deepcopy((first if reuse else again)[0])
        new[0] = "web"
        new[2][0][1][2] = "side"
        prefix = Footprints()
        prior = [wire(first), prefix.apply(first)]
        for es in permutations([*windows, new]):
            proposed = frame(es, prefix)
            require(independent(proposed[1]), "distinct local queue reservations")
            require(prefix.unspent(es) != reuse, "global group reuse")
            yield 312, [[prior, proposed]], not reuse


def dependencies(tool, temp, base):
    """Extract the actual landed suffix including both retracted positions."""
    _, (frames, step, *_), accepted = next(suffix(tool, temp, base, probe=False))
    require(accepted, "positive retraction")
    old = [e for raw in frames for e in w.canonical(raw)[3] if e[1] == 17]
    new = w.canonical(step)
    events = [*old, new]
    for n in range(len(events) + 1):
        for i, (repo, _, data) in enumerate(events):
            row = data[1][5][0]
            for r, b in ((repo, "main"), (repo, "side"), ("web", "main")):
                historical = r == repo and i < n
                same = historical and b == data[1][1]
                retracted = n == len(events) and repo == new[0] and i < n-1
                # The earlier edit was fully fixed at the tip, so this
                # zero-edit candidate satisfies all three shape predicates.
                ledger = [[step, True, True, True]] if n == len(events) else []
                remains = same and not (retracted and row[2] == new[2][1][-1][0])
                yield 405, [
                    wire(events[:n]), r.encode(), b.encode(), row[0].encode(), row[2], ledger
                ], [historical, same, same and not retracted, remains, True]


def signed_constraints(tool, temp, base, context, *, probe=True):
    """Cold replay with an active policy that really permits auto_enqueue.

    The parent is queued and still unlanded. Only the two nullable fields
    in the child's first Enqueue differ between the four histories. Reuse
    the exact same caller fix and autonomous request in every branch.
    """
    from .content_fixtures import observation, preimage
    from .consumer_vectors import pinned
    from .group_vectors import group_specs
    from .journal_vectors import extend
    from .log_bytes import index

    b = Branch(tool, temp, base)
    b.prior = b.tree = None
    b.repo = "acme"
    slots = w.canonical(base.frames[8])[3]
    cfg, = (body[1][4] for r, tag, body in slots if r == b.repo and tag == 17)
    policy, = (
        body for meta, pack in zip(base.catalog, base.packs, strict=True)
        if meta[1] == b.repo
        for key, body in index(pack)[1].items() if key == (*cfg, 13)
    )
    require(dict(w.canonical(policy)[7].items)["main"][0] is True, "auto_enqueue enabled")

    def enqueue(n, pub, label, dep=None, group=None):
        change, rev = pub[2][:2]
        return b.client(16, [[0, [n, "main", change, rev, dep, group]]], label)

    b.change = "chg_parent"
    parent = b.submit(1300, "parent", initial_file=b"parent\n")
    root = enqueue(1, parent, "q_parent")
    b.change = "chg_child"
    child = b.submit(1310, "child", initial_file=b"child\n")
    specs, _ = group_specs(995, [(b.repo, "main", b.change), ("payroll", "main", "peer")])
    joins = [
        enqueue(2, child, f"join_{i}", dep, group)
        for i, (dep, group) in enumerate(product((None, "chg_parent"), (None, specs[0])))
    ]
    solo, paired, dependent, both = joins
    previous = [child[2][1]]
    fixed = b.submit(1340, "fix", expected=previous, parents=previous, initial_file=b"fixed\n")
    writer = auto(enqueue(3, fixed, "auto"))
    caller = enqueue(3, fixed, "solo")
    previous = [fixed[2][1]]
    later = b.submit(1360, "later", expected=previous, parents=previous, initial_file=b"later\n")
    retry = auto(enqueue(4, later, "retry"))
    denial = ("ERR_AUTO_ENQUEUE_BLOCKED: Change was withdrawn, evicted, or last queued with "
              "depends_on_change / CoLandGroupSpec and requires caller-authorized Enqueue")
    publish_parent, publish_child, fix, followup = b.rows
    for initial, tail, reason in (
        (solo, [(1350, [writer])], None),
        (dependent, [(1350, [writer])], denial),
        (paired, [(1350, [writer])], denial),
        (both, [(1350, [writer])], denial),
        (dependent, [(1350, [caller])], None),
        (both, [(1350, [caller]), followup, (1370, [retry])], None),
    ):
        b.rows = [publish_parent, publish_child, (1320, [root]), (1330, [initial]), fix]
        fork = b.snapshot(*tail)
        if probe:
            for view in (0, 1):
                require(pinned(temp, fork, view, denial=reason) == (reason is None),
                        "constrained Enqueue full and filtered replay")
        anchor, frames = extend(context, fork)
        # Supply the pre-frame kind 13 opening only for the automatic
        # decision. The oracle independently checks its policy digest.
        if tail[-1][1][0][2][-1] == [2, []]:
            frames[-1][1].append(observation(cfg[0], preimage(13, policy)))
            frames[-1][3].append([cfg, 13, policy])
        high = 4 if len(tail) > 1 else 3
        expected = [True, high, list(range(1, high + 1)), [1, high], []]
        yield 399, [anchor, frames, b"acme"], None if reason else expected
        # Isolate the cut before the final choice. The parent stays
        # queued, the fix has removed the child, and no retry is spent.
        yield 399, [anchor, frames[:-1], b"acme"], [True, high - 1, list(range(1, high)), [1], []]


def cases(tool, temp, base):
    entries = [w.canonical(raw)[3] for raw in base.frames[:9]]
    first, exits, clears, again = paired_commands(Branch(tool, temp, base), entries)
    yield from blocks(first, exits, clears, entries[4], entries[8])
    yield from ancestry(first[0])
    yield from credentials(base, first, exits, entries[4][0], entries[8][0], entries[0])
    yield from consumed(first, again, entries[8])
    yield from dependencies(tool, temp, base)
