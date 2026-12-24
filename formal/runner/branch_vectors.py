"""Signed PS-WIRE-LOG-03 and PS-WIRE-LOG-05 boundary histories.

The payroll branch has BootstrapPolicy, one landed Revision and no Checks.
The published prefix ends at frame 8. Every suffix and bundle is freshly signed.
"""

from . import core_wire as w
from .history_fold import logged_preimage
from .log_fixtures import (
    FixtureKey,
    digest,
    incarnation,
    named,
    pack,
    signed_branch,
    xof,
)
from .wire import encode, require


class Branch:
    def __init__(self, tool, temp, base):
        self.base = base
        self.alice = FixtureKey(tool, temp, 2, "alice_root")
        self.writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
        self.lead = FixtureKey(tool, temp, 1, "bob_rotated_mldsa")
        self.source = w.canonical(base.frames[8])[3][1]
        self.repo = "payroll"
        window = self.source[2][1]
        self.prior, self.tree = window[5][0][2:5:2]
        self.policy = window[4]
        self.requests = dict(base.requests)
        self.media = {m[0]: p for m, p in zip(base.catalog, base.packs, strict=True)}
        self.rows = []
        self.change = "chg_revise"
        self.owner = "usr_alice"
        self.n = 0

    def add(self, *values):
        self.n += 1
        raw, meta = pack(
            self.repo,
            incarnation(1, 2000 + self.n),
            sorted(values, key=lambda x: x[0][1]),
        )
        self.media[meta[0]] = raw
        return meta

    def client(self, code, fields, suffix):
        idem = "idem_" + suffix
        entry = [self.repo, code, [*fields, self.owner, self.owner, idem, None, None]]
        raw = encode(logged_preimage(entry))
        key = named("req", raw)
        self.requests[idem] = raw
        signed = encode([1, self.repo, code, self.owner, self.owner, idem, key])
        entry[2][-2:] = [
            key,
            [0, [self.alice.kid, self.alice.sign("caller-auth", signed)]],
        ]
        require(w.entry(entry), "signed client event")
        return entry

    def submit(
        self,
        now,
        suffix,
        *,
        expected=(),
        parents=(),
        origin=1,
        requested_status=None,
        internal=False,
        alter_intent=False,
        alter_credit=None,
        initial_file=None,
        text_snapshot=None,
        no_edits=False,
    ):
        def member(k, domain, value):
            raw = encode(value)
            return named(domain, raw), k, raw

        text = encode(
            [
                1,
                xof(b"wvn-erase-salt-vec-v1\0" + suffix.encode()),
                "Withdraw the initial band",
                ["No active bands"],
                [],
                [],
            ]
        )
        prose = digest(text)
        intent = member(7, "intent", [1, prose, [], None])
        inherited = internal and not alter_intent
        if inherited:
            intent = self.original_intent
        elif not internal:
            self.original_intent = intent
        empty = member(1, "tree", [1, False, False, []])
        manifests = []
        if text_snapshot is not None:
            from .fastcdc_vectors import split_chunks

            before, files = text_snapshot
            require(not internal and not no_edits and initial_file is None,
                    "regular text publication")
            values, listing, changes = [(prose, 3, text)], [], {}
            for path, data in sorted(files.items()):
                oid = digest(data)
                large = len(data) > 262144
                key = oid
                if large:
                    parts = [(digest(p), 4, p) for p in split_chunks(data)]
                    descriptor = [1, oid, len(data), [[d, len(p)] for d, _, p in parts]]
                    manifest = member(2, "chunk-manifest", descriptor)
                    key = manifest[0]
                leaf = [oid, key, large, False, len(data)]
                listing.append([path, [0, leaf]])
                if before.get(path) != data:
                    if large:
                        manifests.append(manifest)
                        values.extend(parts)
                    else:
                        values.append((oid, 3, data))
                    changes[path] = [0, [*leaf, None, None]]
            changes.update({path: [4, []] for path in before.keys() - files.keys()})
            dp = self.add(*values)
            empty = member(1, "tree", [1, False, False, listing])
        elif initial_file is not None:
            require(self.prior is None and not internal, "initial publication")
            oid = digest(initial_file)
            dp = self.add((prose, 3, text), (oid, 3, initial_file))
            file = [oid, oid, False, False, len(initial_file)]
            empty = member(1, "tree", [1, False, False, [["bands.txt", [0, file]]]])
        elif not inherited:
            dp = self.add((prose, 3, text))
        actor = "node_primary" if internal else self.owner
        credit = [actor, int(internal), actor, None, None, actor if internal else "thr_" + suffix, None, None]
        if alter_credit is not None:
            credit[alter_credit[0]] = alter_credit[1]
        delta = [0, {"bands.txt": [4, []]} if self.prior is not None else {}]
        if text_snapshot is not None:
            delta = [0, changes]
        if no_edits:
            delta = [0, {}]
        if initial_file is not None:
            delta = [0, {"bands.txt": [0, [*file, None, None]]}]
        header = member(
            6,
            "rev",
            [
                1,
                self.repo,
                self.change,
                self.prior,
                list(parents),
                delta,
                empty[0],
                intent[0],
                True,
                origin,
                None,
                credit,
                now,
            ],
        )
        tp = self.add(empty, header) if inherited else self.add(empty, header, intent, *manifests)
        rev = header[0]
        heads = sorted([rev, *[x for x in expected if x not in parents]], key=encode)
        action = self.client(
            10,
            [
                self.change,
                rev,
                empty[0],
                intent[0],
                list(expected),
                heads,
                requested_status
                if requested_status is not None
                else (2 if len(heads) > 1 else 1),
                [tp] if inherited else [dp, tp],
            ],
            suffix,
        )
        if internal:
            action[2][8:10] = [actor, actor]
            action[2][-1] = [2, []]
            require(
                encode(logged_preimage(action)) == self.requests[action[2][-3]],
                "internal request",
            )
        self.rows.append((now, [action]))
        return action

    def vote(self, revision, tree, *, now=1310, suffix="", branch="main"):
        actor = "usr_bob"
        msg = encode(
            [
                1,
                self.repo,
                self.change,
                branch,
                revision,
                tree,
                self.tree,
                actor,
                actor,
                0,
                "thr_reviewer",
                now,
            ]
        )
        approval = [msg, [0, self.lead.kid], self.lead.sign("approval", msg)]
        idem = "idem_approval" + suffix
        raw = encode([1, self.repo, approval, idem])
        self.requests[idem] = raw
        self.rows.append((now, [[self.repo, 12, [approval, idem, named("req", raw)]]]))
        return approval

    def landing(self, submit, vote, record):
        _, rev, tree, intent = submit[2][:4]
        item = [self.change, vote, rev, self.prior, tree, None, intent, 1320, True]
        pins = self.source[2][1][9] + submit[2][7]
        window = [
            self.repo,
            "main",
            self.prior,
            self.policy,
            self.policy,
            [item],
            [],
            [],
            [],
            pins,
            None,
            record,
        ]
        return self.client(17, [incarnation(1, 9021), window], "return")

    def snapshot(self, *extra):
        return signed_branch(
            self.base,
            9,
            [*self.rows, *extra],
            self.media,
            self.requests,
            self.alice,
            self.writer,
        )

    def decisions(self, tool, temp, *, reject_last=False):
        """Feed the authenticated tag 10 sequence to the same Submit evaluator."""
        from .caller_vectors import snapshot, cut
        from .content_fixtures import GEAR, observation, preimage, witnesses
        from .log_bytes import Signatures, index
        from .receipt_vectors import swap

        prior = [[encode(m), self.media[m[0]]] for m in self.source[2][1][9]]
        known = [self.prior]
        seen = []
        check = Signatures(tool, temp)
        kid, key = self.alice.kid, self.alice.vk
        check.enroll(kid, key)
        who = self.owner.encode()
        credit = [[], [], []]
        for seq, (now, (entry,)) in enumerate(self.rows):
            if entry[1] != 10:
                continue
            fields = entry[2]
            added = fields[7]
            member_packs = [self.media[m[0]] for m in added]
            codec = []
            obs = []
            for raw in [*(p for _, p in prior), *member_packs]:
                obs.extend(witnesses(raw))
                for (a, _, k), data in index(raw, codec=codec)[1].items():
                    obs.append(observation(a, preimage(k, data)))
            request = self.requests[fields[-3]]
            obs.append(observation(1, b"wvn-req-v1\0" + request))
            session = incarnation(1, 3700 + seq)
            req = encode([1, session, w.canonical(request), fields[-1]])
            sources = [1, list(prior), member_packs, [], obs, codec, GEAR]
            custody = [
                session.encode(),
                1,
                1291,
                1600,
                now,
                [m[0].encode() for m in added],
                seen,
            ]
            live = snapshot([now, [], [[who, 0]], [], []], {}, [], [[kid, key]])
            caller = cut(live, [[who, kid]], [[kid, key]], [], roles=[[who, 0]])
            state = [
                custody,
                caller,
                list(known),
                list(known),
                [self.tree],
                [fields[2]],
                [self.prior],
            ]
            autonomous = fields[-1][0] == 2
            uses = []
            if not autonomous:
                check.verify(
                    "caller-auth",
                    encode([1, self.repo, 10, *fields[8:12]]),
                    kid,
                    fields[-1][1][1],
                )
                uses = [check.observed[-1][1][-1]]
            else:
                caller[1] = b"node_primary"
                # The origin and pre-frame heads must come from real records,
                # even if a stale proposal supplies different values here.
                caller.append([False, 0, 1, []])
            args = [req, encode(entry), sources, state, uses]
            invalid = reject_last and seq == len(self.rows) - 1
            yield 290, args, None if invalid or autonomous else []
            yield 290, swap(args, 4, []), None
            thread = b"thr_" + fields[-3].split("_", 1)[1].encode()
            if autonomous:
                updated = credit
            else:
                updated = [
                    [x, *before] if x not in before else before
                    for x, before in zip((who, who, thread), credit, strict=True)
                ]
            yield 361, [*args, credit], None if invalid else updated
            if autonomous:
                # The attribution check alone cannot authorize an edit.
                actual = swap(args, 3, swap(state, 4, [self.tree, fields[2]]))
                at = self.snapshot().frames[: 9 + seq]
                yield 382, [*actual, at, []], fields[10] == "idem_auto3"
                yield 382, [*args, at, []], False
                missing = swap(actual[3], 3, [self.prior])
                yield 382, [*swap(actual, 3, missing), at, []], False
                yield 382, [*actual, [*at, b""], []], False
                for not_live in (None, 5, 7):
                    stale = swap(caller, 5, [True, 3, not_live, seen])
                    yield 361, [*swap(args, 3, swap(state, 1, stale)), credit], None
                wrong_node = swap(caller, 1, b"other")
                yield 361, [*swap(args, 3, swap(state, 1, wrong_node)), credit], None
            credit = updated
            wrong = seen[:-1] if seen else [self.prior]
            yield 290, swap(args, 3, swap(state, 0, swap(custody, 6, wrong))), None
            seen = fields[5]
            known.append(fields[1])
            prior.extend(
                [encode(m), p] for m, p in zip(added, member_packs, strict=True)
            )


def parent_paths(*, text_only=False):
    """Resolve every modifying parent separately from the new base."""
    from itertools import product

    blob = [1, b"d" * 32]
    variants = (
        None,
        [0, [blob, blob, False, False, 5]],
        [0, [blob, blob, False, True, 5]],
        [1, [b"target"]],
    )

    def tree(file):
        return encode(
            {
                "open/file": [0, [blob, blob, False, False, 5]],
                **({"other/file": file} if file else {}),
            }
        )

    if not text_only:
        for alg in (1, 2, 3):
            values = [digest(bytes([i]), alg) for i in range(4)]
            for a, b in product(range(16), repeat=2):
                hs = [v for i, v in enumerate(values) if a & (1 << i)]
                ps = [v for i, v in reversed(list(enumerate(values))) if b & (1 << i)]
                for mask in range(16):
                    ever = [v for i, v in enumerate(values) if mask & (1 << i)]
                    yield 383, [hs, ps, ever], [v for v in ps if v in hs and v not in ever]

    for a, x, b, y, onto, out in (() if text_only else product(variants, repeat=6)):
        for allow, deny, all_paths in (
            ([None], [], True),
            ([b"open"], [], False),
            ([None], [b"other"], False),
        ):
            parents = [(a, x), (b, y)]
            edits = [(u, v) for u, v in parents if u != v]
            inherited = (
                all(onto in (u, v) and out == v for u, v in edits)
                if edits else out == onto
            )
            yield (
                383,
                [allow, deny, [[tree(u), tree(v)] for u, v in parents],
                 tree(onto), tree(out), None],
                all_paths or inherited,
            )
    # Real file changes on both sides must pass the same merge used for
    # carry-forward. Resolve the bytes under each of the three Digests.
    from .content_fixtures import GEAR, observation, witnesses

    raw = b"start\nbody\nlast\n"
    left = b"mine\nbody\nlast\n"
    right = b"start\nbody\ntheirs\n"
    both = b"mine\nbody\ntheirs\n"
    conflict = b"other\nbody\nlast\n"
    for alg in (1, 2, 3):
        data = (raw, left, right, both, conflict)
        facts = [observation(alg, x) for x in data]
        keys = [[alg, fact[2]] for fact in facts]
        encoded, meta = pack(
            "acme", incarnation(1, 778),
            [(key, 3, val) for key, val in zip(keys, data, strict=True)], alg=alg,
        )
        sources = [[encode(meta), encoded]]
        facts.extend(witnesses(encoded))
        trees = [
            tree([0, [key, key, False, False, len(val)]])
            for key, val in zip(keys, data, strict=True)
        ]
        for pairs, onto, out, want in (
            ([(0, 1)], 2, 3, True),
            ([(0, 1), (2, 3)], 2, 3, True),
            ([(3, 3), (0, 1)], 2, 3, True),
            ([(0, 1), (0, 4)], 2, 3, False),
            ([(0, 1)], 4, 1, False),
            ([(0, 1)], 2, 2, False),
            ([(0, 1)], 2, 1, False),
            ([(0, 1)], 2, 0, False),
        ):
            for erased in ([], [keys[0]], [keys[1]], [keys[2]], [keys[3]]):
                parent_data = [[trees[a], trees[b]] for a, b in pairs]
                source = [b"acme", [sources, erased, facts, [], GEAR, []]]
                yield (
                    383,
                    [[b"open"], [], parent_data, trees[onto], trees[out], source],
                    want and not erased,
                )


def retraction_surface():
    """Cover absence, mode-only edits, intervening edits and unrelated paths."""
    from itertools import product

    mid = digest(b"row")
    states = [None, *([0, [mid, mid, False, mode, 3]] for mode in (False, True))]
    for a, b, c, out in product(states, repeat=4):

        def row(x, extra=False):
            return encode(
                {
                    **({"f": x} if x is not None else {}),
                    **({"aux": states[1]} if extra else {}),
                }
            )

        # An absent side or a mode change cannot form a regular-file
        # quartet. An inverse must restore each touched entry when
        # the tip is unchanged or already fixed. Shape 3 keeps the tip.
        for later, extra in product((False, True), repeat=2):
            rollback = out == a and not extra
            inverse = a != b and c in (a, b) and later == extra and out == a
            unchanged_tip = out == c and later == extra
            yield (
                377,
                [row(a), [row(b), row(c, later)], row(out, extra), None],
                rollback or inverse or unchanged_tip,
            )
    # Invert the original change and preserve an independent, later edit.
    for _, args, ok in parent_paths(text_only=True):
        parents, onto, out, source = args[2:]
        if source is not None and len(parents) == 1:
            bad, before = parents[0]
            yield 377, [before, [bad, onto], out, source], ok or out in (before, onto)


def conflict_lines():
    """Keep the other path so a full rollback cannot satisfy Shape 2."""
    from .content_fixtures import GEAR, observation, witnesses

    data = (
        b"bad\n", b"before\n", b"later\n", b"before\nlater\n",
        b"forged\n", b"before\nlater", b"later\nbefore\n", b"bad\nbefore\n",
    )
    for alg in (1, 2, 3):
        samples = [observation(alg, x) for x in data]
        keys = [[alg, fact[2]] for fact in samples]
        raw, meta = pack(
            "acme", incarnation(1, 808),
            [(key, 3, val) for key, val in zip(keys, data, strict=True)], alg=alg,
        )
        samples.extend(witnesses(raw))
        files = [[0, [key, key, False, False, len(val)]]
                 for key, val in zip(keys, data, strict=True)]
        bad, before = (encode({"f": row}) for row in files[:2])
        applied = [encode({"f": row, "aux": files[1]}) for row in files]
        for i, out in enumerate(applied):
            for erased in ([], [keys[0]], [keys[i]]):
                source = [b"acme", [[[encode(meta), raw]], erased, samples, [], GEAR, []]]
                yield 377, [before, [bad, applied[2]], out, source], (
                    i == 2  # no clean inverse, only Shape 3
                )


def retraction_sources(history, branch, tree, *other):
    from .receipt_vectors import observations, tree_nodes, GEAR

    packs, members, samples, codec = observations(history, branch.repo)
    nodes = tree_nodes(members, branch.tree, tree, *other)
    sources = [
        list(map(list, packs.items())),
        [],
        list(samples.values()),
        codec,
        GEAR,
        [],
    ]
    return nodes, sources


def suffix(tool, temp, base, *, probe=True):
    """Two revisions return to the original empty Tree. Shape 1 can restore the entire Tree.
    A selective inverse still requires a genuine original delta.
    """
    from .consumer_vectors import pinned

    b = Branch(tool, temp, base)
    old, tree = b.prior, b.tree
    b.change = "ch_delete"
    pub = b.submit(1300, "return_to_empty")
    first = b.landing(pub, b.vote(*pub[2][1:3]), None)
    b.rows.append((1320, [first]))
    b.change = "ch_reverse"
    b.prior, b.tree = pub[2][1:3]
    new = b.submit(1330, "reverse", origin=6, no_edits=True)
    vote = b.vote(*new[2][1:3], now=1340, suffix="new")
    for start, span, denial in (
        (old, [old, b.prior], None),
        (old, [old], "RetractRecord.retracted_tip_range must be full contiguous lineage suffix [revert_rev_id .. expected_tip] (or two-endpoint overflow > 65,536)"),
        (b.prior, [b.prior], "RetractRecord false revert: candidate tree is neither full rollback, exact clean inverse merge, nor pure fix-forward retraction"),
    ):
        body = b.landing(new, vote, [start, span, [], True])[2][1]
        body[5][0][7] = 1350
        body[9].extend(pub[2][7])
        step = b.client(17, [incarnation(1, 997), body], "reverse_land")
        history = b.snapshot((1350, [step]))
        if probe:
            for view in (0, 2):
                require(pinned(temp, history, view, denial=denial) == (denial is None),
                        "full suffix and selective progress")
        nodes, sources = retraction_sources(history, b, new[2][2], tree)
        yield 377, [list(history.frames[:-1]), encode(step), nodes, [], sources], denial is None


def cases(tool, temp, base, *, probe=True):
    from .consumer_vectors import pinned

    # Replacing multiple live heads requires HeadReconcile, even when
    # there is an additional parent outside the competing heads.
    for origin in (1, 4):
        root = Branch(tool, temp, base)
        x = root.submit(1300, "left")
        y = root.submit(1310, "right", expected=x[2][5], requested_status=0)
        z = root.submit(
            1320,
            "merge",
            expected=y[2][5],
            parents=[*y[2][5], root.prior],
            origin=origin,
        )
        require(
            len(y[2][5]) == 2 and z[2][5] == [z[2][1]], "signed divergent head history"
        )
        if probe:
            case = root.snapshot()
            for view in (0, 2):
                reason = (
                    None
                    if origin == 4
                    else "replacing > 1 live head requires RevisionOrigin::HeadReconcile (origin == 4) and Reconcile verb"
                )
                require(
                    pinned(temp, case, view, denial=reason) == (origin == 4),
                    "HeadReconcile required",
                )
        yield from root.decisions(tool, temp, reject_last=origin != 4)

    # AutoRestack preserves attribution across restart. A no-op
    # Regenerate has no protected output and must fail its origin check.
    chain = Branch(tool, temp, base)
    tip = chain.submit(1300, "start")
    for now, origin in ((1310, 3), (1320, 5)):
        heads = tip[2][5]
        tip = chain.submit(
            now,
            "auto" + str(origin),
            expected=heads,
            parents=heads,
            origin=origin,
            internal=True,
        )
        if probe and origin == 3:
            authorized = chain.snapshot()
            require(
                all(pinned(temp, authorized, view) for view in (0, 2)),
                "automatic restack",
            )
    if probe:
        updated = chain.snapshot()
        require(
            all(
                not pinned(
                    temp,
                    updated,
                    view,
                    denial="WriterAutonomous Regenerate modified 0 paths",
                )
                for view in (0, 2)
            ),
            "missing regenerated output",
        )
    yield from chain.decisions(tool, temp)

    for field, altered in ((1, 0), (3, "runtime"), (5, "thread_other")):
        wrong = Branch(tool, temp, base)
        initial = wrong.submit(1300, "root")
        before = initial[2][5]
        wrong.submit(1310, "altered_credit", expected=before, parents=before,
                     origin=3, internal=True, alter_credit=(field, altered))
        if probe:
            denial = ("ERR_WRITER_AUTO_PROVENANCE_ALTERED: WriterAutonomous PublishRevision "
                      "provenance must be [writer_node_id, 1, writer_node_id, null, null, "
                      "writer_node_id, null, null]")
            require(not pinned(temp, wrong.snapshot(), 0, denial=denial), "autonomous credit")
        yield from wrong.decisions(tool, temp, reject_last=True)

    changed = Branch(tool, temp, base)
    first = changed.submit(1300, "start")
    heads = first[2][5]
    changed.submit(
        1310, "altered", expected=heads, parents=heads, origin=3,
        internal=True, alter_intent=True,
    )
    if probe:
        revised = changed.snapshot()
        for view in (0, 2):
            require(
                not pinned(
                    temp, revised, view,
                    denial="ERR_WRITER_AUTO_INTENT_ALTERED: WriterAutonomous PublishRevision must preserve parent intent_id and description_blob",
                ),
                "automatic revision provenance",
            )
    yield from changed.decisions(tool, temp)

    branch = Branch(tool, temp, base)
    pub = branch.submit(1300, "withdraw", origin=6)
    yield from branch.decisions(tool, temp)
    revision = pub[2][1]
    vote = branch.vote(revision, pub[2][2])
    old = branch.prior
    # The span ends at the *pre-frame* tip. A second copy of this tip
    # cannot abbreviate a one-item span, even with an epoch bump.
    yield from retraction_surface()
    yield from conflict_lines()
    yield from suffix(tool, temp, base, probe=probe)
    from .retract_histories import erasure_cases, followups, overlaps, selective_history
    yield from selective_history(tool, temp, base, probe=probe)
    yield from erasure_cases(tool, temp, base, probe=probe)
    yield from followups(tool, temp, base, probe=probe)
    yield from overlaps(tool, temp, base, probe=probe)
    for retract, valid in (
        (None, True),
        ([old, [old], [], False], True),
        ([old, [old], [], True], True),
        ([old, [old, old], [], True], False),
    ):
        step = branch.landing(pub, vote, retract)
        history = branch.snapshot((1320, [step]))
        if retract is not None:
            nodes, sources = retraction_sources(history, branch, pub[2][2])
            args = [list(history.frames[:-1]), encode(step), nodes, [], sources]
            yield 377, args, valid
            if valid:
                yield 377, [list(history.frames), *args[1:]], False
                yield 377, [*args[:2], nodes[:-1], *args[3:]], False
                yield 377, [*args[:3], [revision], sources], retract[-1]
        if probe:
            for view in (0, 2):
                wanted = (
                    None
                    if valid
                    else "RetractRecord.retracted_tip_range must be full contiguous lineage suffix [revert_rev_id .. expected_tip] (or two-endpoint overflow > 65,536)"
                )
                require(
                    pinned(temp, history, view, denial=wanted) == valid,
                    "retraction reference behavior",
                )
        visible = [old, revision] if retract is None else [revision]
        yield (
            357,
            [[branch.repo.encode(), b"main"], [encode(branch.source), encode(step)]],
            [[old, revision], visible] if valid else None,
        )


def protections(fixture):
    """Op 387 projects checked tag 17 records onto the active branch policies.
    Exercises the gate in isolation. Real Check receipts are opened by op 350.
    """
    from .content_fixtures import observation, preimage
    from .log_bytes import index
    from copy import deepcopy

    pair = w.canonical(fixture.frames[8])[3]
    assert len(pair) == 2 and pair[0][0] == "acme"
    refs = {
        tuple(p[0:2]): blob
        for pack in fixture.packs
        for p, blob in index(pack)[1].items()
        if p[2] == 13
    }
    source = next(e[2][1][4] for e in pair if e[0] == "acme")
    first = refs[tuple(source)]
    raw = w.canonical(first)
    br = dict(raw[7].items)["main"]
    bp = refs[tuple(pair[1][2][1][4])]
    tag = "rust:compile"
    docs = [first, bp]
    ids = [named("policy", doc) for doc in docs]
    for owner in (1, 2):
        change = deepcopy(raw)
        change[1] = [0, owner]
        change[2] = 2
        change[6] = {"gen:cargo": [2, "smoke:boot", ["Cargo.lock"], 0]}
        change[7] = {
            "main": br,
            "release": [False, False, 4, 2, 1, [0, owner], True, True, ["release:mobile"], [tag], ["gen:cargo", "ast:markdown_docs_only"]],
        }
        doc = encode(change)
        docs.append(doc)
        ids.append(named("policy", doc))
    obs = [observation(1, preimage(13, x)) for x in docs]
    packs = [[1, doc] for doc in docs]
    require(source == ids[0], "PolicyConfig catalog")

    def update(name, policy):
        e = deepcopy(pair[0])
        landing = e[2][1]
        landing[1] = name
        landing[4] = ids[policy]
        for item in landing[5]:
            vote = w.canonical(item[1][0])
            vote[3] = name
            item[1][0] = encode(vote)
        return e

    one = update("main", 2)
    two = update("staging", 3)
    old = update("main", 0)
    drops = update("staging", 1)
    passes = [[k, tag.encode()] for k in ids[2:]]

    def test(
        history,
        n,
        m,
        yes,
        *,
        roles=(0,),
        kind=0,
        separate=True,
        rooted=False,
        waived=(),
        evidence=passes,
        proposed=docs[2],
        items=packs,
        observed=obs,
        branch=b"release",
        valid=True,
    ):
        return (
            387,
            [
                [encode(e) for e in history],
                [b"acme", branch],
                rooted,
                list(roles),
                kind,
                separate,
                proposed,
                list(waived),
                evidence,
                items,
                observed,
            ],
            [n, m, yes] if valid else None,
        )

    from .core_vectors import command

    def choose(br, repo="acme"):
        return [repo, 7, [command(7, [2, [repo, br]])]]

    # Role and signature checks belong to ControlPrefix. This cut tests
    # the targeted branch, latest governing policy and new branch decision.
    select = choose("staging")
    reset = choose("main")
    yield test([select], 0, 0, False, valid=False)
    yield test([one, select, two], 0, 0, False, valid=False)
    yield test([one, two, choose("absent")], 0, 0, False, valid=False)
    yield test([one, two, choose("main", "payroll")], 0, 0, False, valid=False)
    for trail, n in (([select], 2), ([select, one], 2), ([select, reset], 1),
                     ([select, pair[1], choose("main", "payroll")], 2)):
        current = [one, two, *trail]
        yield test(current, 2, 1, True, roles=[n], proposed=docs[n+1])
        yield test(current, 2, 1, False, roles=[3-n], proposed=docs[n+1])
        yield test(current, 2, 1, False, proposed=docs[4-n])
    yield test([one, two, select, drops], 2, 0, True, roles=[], proposed=bp)

    yield test([], 0, 0, True, rooted=True, roles=[])
    yield test(pair[1:], 0, 0, True, rooted=True, roles=[2])
    yield test(pair, 1, 0, True, rooted=True)
    yield test(pair, 1, 0, False, rooted=True, roles=[2])
    yield test([one], 1, 1, False, rooted=True)
    yield test([one], 1, 1, True, roles=[1])
    yield test([one], 1, 1, False, roles=[2])
    yield test([one], 1, 1, False, kind=1)
    yield test([one], 1, 1, False, separate=False)
    yield test([one], 1, 1, False, evidence=[])
    yield test([one], 1, 1, True, evidence=[], waived=[tag.encode()])
    yield test([one], 1, 1, False, evidence=[], waived=[b"other"])
    yield test([one, old], 1, 0, True, roles=[], evidence=[], items=packs[:1])
    yield test([old, one], 1, 1, False, evidence=[])
    for history in (
        [one, two], [two, one], [one, old, one, two], [two, drops, one, two],
    ):
        # Both policies name the new Branch, with different roles and rules.
        # Only the newest policy of the *first* landed Branch governs it.
        primary = 1 if history[0] == one else 2
        stale = 3 - primary
        keep = docs[1 + primary]
        ack = [passes[primary - 1]]
        yield test(history, 2, 1, True, proposed=keep)
        yield test(history, 2, 1, True, roles=[primary], evidence=ack, proposed=keep)
        yield test(history, 2, 1, False, roles=[stale], proposed=keep)
        yield test(history, 2, 1, False, roles=[1, 2], proposed=docs[1 + stale])
        yield test(history, 2, 1, False, evidence=[passes[stale - 1]], proposed=keep)
        yield test(history, 2, 1, False, roles=[0, 1, 2], proposed=bp)
        yield test(history, 2, 1, True, proposed=keep, items=[packs[primary + 1]],
                   observed=[obs[primary + 1]])
        yield test(history, 2, 1, False, proposed=keep, items=[packs[stale + 1]], valid=False)
        yield test(history, 2, 1, False, proposed=keep, observed=[obs[stale + 1]], valid=False)
    yield test([one, two, drops], 2, 1, True, roles=[1], evidence=passes[:1])
    yield test([one, two, drops], 2, 1, False, roles=[2])
    yield test([one, two, drops, old], 2, 0, True, roles=[])
    yield test([old, two], 2, 0, True, roles=[], items=[packs[0]], proposed=bp)
    yield test([two, drops, one], 2, 0, True, roles=[], items=[packs[1]], proposed=bp)
    # Mutate one protected component at a time. Even a policy owner may
    # not drop it during the new-branch cut. A narrower owner set or a
    # higher quorum is permitted by this particular gate.
    cfg = w.canonical(docs[2])
    for i in (5, 6, 7):
        cfg[i] = dict(cfg[i].items)
    def mutation(field, key, value, allowed=False):
        changed = deepcopy(cfg)
        if key is None:
            changed[field] = value
        elif value is None:
            del changed[field][key]
        else:
            changed[field][key] = value
        return test([one], 1, 1, allowed, roles=[0, 1], proposed=encode(changed))

    yield mutation(1, None, [0, 1, 2])
    yield mutation(2, None, 1)
    yield mutation(1, None, [0], True)
    yield mutation(2, None, 3, True)
    yield mutation(7, "release", None)
    for pos, value in enumerate((True, True, 3, 1, 0, [0], False, False, [], [], [])):
        rules = deepcopy(cfg[7]["release"])
        rules[pos] = value
        yield mutation(7, "release", rules)
    yield mutation(6, "gen:cargo", None)
    yield mutation(6, "gen:cargo", [1, "smoke:boot", ["Cargo.lock"], 0])
    for name in (tag, "release:mobile", "smoke:boot"):
        yield mutation(5, name, None)
        for pos, value in enumerate(([1, bytes(32)], "mac", 0, ["x"], [[1, bytes(32)]], 2, 2)):
            check = deepcopy(cfg[5][name])
            check[pos] = value
            yield mutation(5, name, check)
