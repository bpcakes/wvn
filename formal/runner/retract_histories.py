"""Independent signed PS-WIRE-LOG-05 histories on one Repository and Branch."""

from copy import deepcopy

from .branch_vectors import Branch, retraction_sources
from .consumer_vectors import pinned
from .log_bytes import index
from .log_fixtures import digest, directory, incarnation
from .wire import encode, require


FALSE_REVERT = ("RetractRecord false revert: candidate tree is neither full rollback, "
                "exact clean inverse merge, nor pure fix-forward retraction")
NO_PARENT = "Enqueue depends_on_change is neither queued nor landed on branch"


class TextHistory(Branch):
    """A landed file with two independent regions for non-overlap checks."""

    def __init__(self, tool, temp, base, *, ending=b"\n"):
        super().__init__(tool, temp, base)
        self.files = {}
        self.snapshots = []
        self.pins = list(self.source[2][1][9])
        self.ending = ending
        self.append("left", "back", False)

    def append(self, line, later, keep_note, *, solo=False):
        i = len(self.snapshots)
        when = 1300 + i * 30
        label = f"cut{i}"
        self.change = "chg_" + label
        raw = f"front\n{line}\ngap\n{later}\nback\n".encode().replace(b"\n", self.ending)
        files = {"bands.txt": raw}
        if keep_note:
            files["note.txt"] = b"separate later addition\n"
        ret = None
        if i == 3:
            bad, tip = [x[0] for x in self.snapshots[1:]]
            ret = [tip, [tip], [], True] if solo else [bad, [bad, tip], [], True]
        pub = self.submit(when, label, origin=1 if ret is None else 6,
                          text_snapshot=(self.files, files))
        vote = self.vote(*pub[2][1:3], now=when + 10, suffix=label)
        window = self.landing(pub, vote, ret)[2][1]
        window[5][0][7] = when + 20
        self.pins.extend(pub[2][7])
        window[9] = list(self.pins)
        action = self.client(17, [incarnation(1, 9600 + i), window], label + "_land")
        self.rows.append((when + 20, [action]))
        self.prior, self.tree = pub[2][1:3]
        self.files = files
        self.snapshots.append((self.prior, self.tree, pub[2][7][0], digest(raw)))

    def erase_files(self, versions):
        """Remove the named file payloads while retaining prose and original indices."""
        refs, targets, directories, keep = [], [], [], []
        for pack, blob in versions:
            payload = self.media[pack[0]]
            members = index(payload)[1]
            require(len(members) == 2 and (*blob, 3) in members, "file and intent")
            keep.extend(([a, key], kind, value) for (a, key, kind), value in members.items()
                        if [a, key] != blob)
            directories.append(directory(pack, payload))
            refs.append([self.repo, pack[0], pack[4], pack[5], pack[3]])
            targets.append(blob)
        old_index = self.add(*directories)
        erase = [targets, [self.add(*keep), old_index], refs, 0]
        vote = self.alice.signed(
            "op-sign", [1, 1, self.owner, "idem_erase", 1415, 20000, [20, [self.repo, *erase]]]
        )
        self.rows.append((1420, [[self.repo, 20, [*erase, [vote]]]]))


class Retraction(TextHistory):
    """Sign the same four cuts with a clean or conflicting later edit."""

    def __init__(self, tool, temp, base, *, tip=("bad", "R"), note=True, ending=b"\n"):
        super().__init__(tool, temp, base, ending=ending)
        self.append("bad", "back", False)
        self.append(*tip, note)

    def erase_bad(self):
        self.erase_files([self.snapshots[1][2:]])

    def depends(self, parent="chg_cut2"):
        self.change = "chg_child"
        pub = self.submit(1430, "child", text_snapshot=(self.files, self.files))
        self.vote(*pub[2][1:3], now=1440, suffix="child")
        op = [0, [1, "main", self.change, pub[2][1], parent, None]]
        self.rows.append((1450, [self.client(16, [op], "child_enq")]))

    def land_child(self):
        """Carry the admitted dependency through the actual landing decision."""
        pub, vote = self.rows[-3][1][0], self.rows[-2][1][0][2][0]
        window = self.landing(pub, vote, None)[2][1]
        window[5][0][7] = 1460
        action = self.client(17, [incarnation(1, 9610), window], "child_land")
        return self.snapshot((1460, [action]))


def verify(temp, signed, denial):
    for view in (0, 2):
        require(pinned(temp, signed, view, denial=denial) == (denial is None),
                "full and single-Repository signed history outcome")


def selective_history(tool, temp, base, *, probe=True):
    """A later note distinguishes a selective inverse from a full rollback."""
    for conflict, ending in ((True, b"\n"), (False, b"\n"), (False, b"\r\n")):
        prior = Retraction(tool, temp, base, tip=("right" if conflict else "bad", "R"), ending=ending)
        before, bad, tip = prior.snapshots
        require(before[0] != bad[0] and tip[0] != bad[0], "distinct Revisions")
        cases = [
            ("left", "R", True, not conflict),  # only exact clean inverse
            ("left", "back", True, False),      # lost clean region
        ]
        if ending == b"\n":
            cases.extend((
                ("left", "back", False, True),  # full rollback
                ("right" if conflict else "bad", "R", True, True),  # pure fix-forward
                ("other", "R", True, False),    # invented line
            ))
        for line, later, keep_note, expected in cases:
            b = deepcopy(prior)
            b.append(line, later, keep_note)
            action = b.rows[-1][1][0]
            signed = b.snapshot()
            require((b.tree != before[1]) == keep_note, "rollback only without the note")
            if probe:
                verify(temp, signed, None if expected else FALSE_REVERT)
            nodes, sources = retraction_sources(signed, b, b.tree, before[1], bad[1], tip[1])
            yield 377, [list(signed.frames[:-1]), encode(action), nodes, [], sources], expected


def branch_evidence(signed, repo, branch, *, roots=None):
    """Emit only this Repository's final members and authenticated tombstones."""
    from .core_wire import canonical
    from .content_fixtures import GEAR, observation, preimage, witnesses
    from .receipt_vectors import tree_nodes

    _, _, live, tombs, refs = canonical(signed.pages[0][0])
    media = {m[0]: p for m, p in zip(signed.catalog, signed.packs, strict=True)}
    sources, evidence, calls, members = [], [], [], {}
    for meta in live:
        if meta[1] != repo:
            continue
        raw = media[meta[0]]
        sources.append([encode(meta), raw])
        evidence.extend(witnesses(raw))
        members.update(index(raw, codec=calls)[1])
    erased = [d for owner, d, _ in tombs if owner == repo]
    for (alg, mid, kind), raw in members.items():
        require([alg, mid] not in erased, "erased member in surviving Packs")
        evidence.append(observation(alg, preimage(kind, raw)))
    for owner, key, _, _, widx in refs:
        if owner == repo:
            require((*widx, 16) in members, "payload-free retired directory")
            require(key not in {m[0] for m in live}, "retired Pack still in bundle")
    if roots is None:
        roots = [[a, mid] for a, mid, kind in members if kind == 1]
    return [
        repo.encode(), branch.encode(), [sources, erased, evidence, calls, GEAR, []],
        tree_nodes(members, *roots), [], list(signed.frames),
    ]


def opening(b, signed):
    from .core_wire import canonical

    _, _, _, tombs, refs = canonical(signed.pages[2][0])
    opened = branch_evidence(signed, b.repo, "main", roots=[s[1] for s in b.snapshots])
    erased = opened[2][1]
    if erased:
        _, _, retired, bad = b.snapshots[1]
        require(erased == [bad] and tombs == [[b.repo, bad, 21]], "later local erasure")
        require(refs == [[b.repo, retired[0], retired[4], retired[5], retired[3]]],
                "original .widx reference")
    return opened


def membership_projection(b, signed, original, rebuilt):
    """Isolate M6 coordinate 33 on the actual one-entry erasure frame.

    Other cells are held fixed except the three required append counters
    and the redaction columns. This is an effect-bound probe, separate
    from signature verification and the projection of all signed fields.
    """
    from .core_wire import canonical
    from .product import cells, COORDINATES

    frame = signed.frames[-1]
    h, _, _, slots = canonical(frame)
    require(len(slots) == 1 and slots[0][:2] == [b.repo, 20], "one erasure frame")
    cut = canonical(h)[1]
    require(cut == 21, "erasure at 21")
    def queue(keep):
        live = [0, 2, 3] if keep else [0, 3]
        rows = [(b.repo, "main", b.snapshots[i][0]) for i in live]
        return [[], [], [], sorted(rows), [], [(b.repo, 1)], [(b.repo, "main", b.policy)],
                [(b.repo, "main")]]

    old = dict.fromkeys(COORDINATES, None)
    old.update(len=cut, footprints=cut, applied=cut, queue=queue(original))
    updated = old | dict(len=cut+1, footprints=cut+1, applied=cut+1,
                         tombstones=slots[0][2][0], repo_taint=1, storage_epoch=1)
    prior = cells(old)
    after = cells(updated)
    require(original == rebuilt, "tag 20 must preserve live dependencies")
    yield 392, [prior, after, frame], True
    for keep in (rebuilt, not rebuilt):
        cold = cells(updated | dict(queue=queue(keep)))
        stable = original == keep
        yield 392, [prior, cold, frame], stable
        yield 392, [after, cold, 11], stable
        for changed in (False, True):
            signs = [False] * 8
            signs[5] = changed
            yield 278, [after, cold, signs], changed != stable


def erasure_cases(tool, temp, base, *, probe=True, emit=None):
    """Compare the same intermediate Revision before and after the erase.

    The first pair separates admission from projection. A full rollback of
    one multiply edited path has a non-matching clean inverse before erasure.
    The inverse observation may change once the bytes disappear. The
    classification and the dependency cut must stay the same.
    """
    for kind, note, changes, full, fix in (
        ("one-file rollback", False, ("left", "back", False), True, False),
        ("selective inverse", True, ("left", "R", True), False, False),
        ("rollback across paths", True, ("left", "back", False), True, False),
        ("pure fix-forward", True, ("bad", "R", True), False, True),
    ):
        prior = Retraction(tool, temp, base, note=note)
        prior.append(*changes)
        for erased in (False, True):
            b = deepcopy(prior)
            if erased:
                b.erase_bad()
            signed = b.snapshot()
            evidence = opening(b, signed)
            inverse = kind == "selective inverse" or (
                erased and kind in ("one-file rollback", "pure fix-forward")
            )
            later_dependency = kind in ("selective inverse", "pure fix-forward")
            by_tree = fix or not full
            if probe:
                verify(temp, signed, None)
                b.depends()
                with_child = b.snapshot()
                verify(temp, with_child, None if later_dependency else NO_PARENT)
                if later_dependency:
                    verify(temp, b.land_child(), None)
                if emit:
                    emit(kind, erased, later_dependency, by_tree)
            yield 377, [evidence, 20, b"chg_cut2"], [
                full, inverse, fix, False, later_dependency, by_tree
            ]
            yield 377, [evidence, 20, b"chg_cut1"], [
                full, inverse, fix, False, False, False
            ]
            yield 377, [evidence, 20, b"chg_cut3"], [
                full, inverse, fix, True, True, True
            ]
            if erased:
                yield from membership_projection(b, signed, later_dependency, by_tree)
            if kind == "selective inverse" and erased:
                # A missing payload without a local tag 20 slot cannot
                # justify skipping the comparison. Mutations below test the
                # projection alone, outside the signature-verification layer.
                absent = deepcopy(evidence)
                absent[-1] = absent[-1][:-1]
                yield 377, [absent, 20, b"chg_cut2"], None
                from .core_wire import canonical
                for other in (True, False):
                    r = deepcopy(evidence)
                    last = canonical(r[-1][-1])
                    if other:
                        last[3][0][0] = "acme"
                    else:
                        last[3][0][2][0] = [prior.snapshots[2][3]]
                    r[-1][-1] = encode(last)
                    yield 377, [r, 20, b"chg_cut2"], None


def followups(tool, temp, base, *, probe=True):
    """Distinguish a replacement head from a divergent sibling of a landed head."""
    from .core_wire import canonical

    ready = Retraction(tool, temp, base)
    landed = ready.prior
    for diverged in (False, True):
        b = deepcopy(ready)
        pub = b.submit(
            1400, "followup", expected=[landed], parents=[] if diverged else [landed],
            requested_status=0, text_snapshot=(b.files, {**b.files, "new.txt": b"next\n"}),
        )
        heads = pub[2][5]
        require((landed in heads) == diverged, "distinguish replacement from divergence")
        completed = b.client(11, [b.change, 1], "abandon")
        b.rows.append((1410, [completed]))
        if probe:
            denial = "ChangeLifecycle::Abandon forbidden on already-Landed Change" if diverged else None
            verify(temp, b.snapshot(), denial)
        yield 395, [2 if diverged else 0, [landed], False, heads, None, []], (
            [5, 5, None, None] if diverged else [1, 6, 7, 1]
        )
        if diverged:
            continue
        b.depends()
        signed = b.snapshot()
        if probe:
            verify(temp, signed, None)
        pre = [encode(e) for raw in signed.frames[:-1] for e in canonical(raw)[3]]
        yield 405, [pre, b.repo.encode(), b"main", b"chg_cut2", landed, []], [
            True, True, True, True, False
        ]


def joined(tool, temp, base, context):
    """Carry both classifications through TrainReplay and the live child.

    The prefix and its signed rollback are identical. Only the later
    redaction changes what the first pass can still supply at ordinal 20.
    The queue projection itself must derive the dependency decision.
    """
    from .journal_vectors import extend
    from .log_bytes import Signatures

    for selective in (False, True):
        online = Retraction(tool, temp, base, note=selective)
        online.append("left", "R" if selective else "back", selective)
        sig = Signatures(tool, temp)
        for k in (online.writer, online.alice):
            sig.enroll(k.kid, k.vk)
        frozen = None
        for erased in (False, True):
            b = deepcopy(online)
            if erased:
                b.erase_bad()
            b.depends()
            branch = b.land_child()
            if frozen is None:
                frozen = branch.frames[:21]
            require(branch.frames[:21] == frozen, "identical retraction prefix")
            anchor, frames = extend((*context[:2], sig), branch)
            require(len(frames) == 25 + erased, "one child landing")
            evidence = opening(b, branch)
            require(evidence[-1] == [x[0] for x in frames], "exact signed first pass")

            def query(rows, result, repo=b"payroll", *, history=None):
                if history is None:
                    history = [x[0] for x in rows]
                opened = [*rows[:20], [*rows[20], [*evidence[:-1], history]], *rows[21:]]
                return 399, [anchor, opened, repo], result

            empty = [True, 0, [], [], []]
            yield query(frames[:-2], empty)
            yield query(frames[:-1], [True, 1, [1], [1], []] if selective else None)
            yield query(frames, [True, 1, [1], [], []] if selective else None)
            yield query(frames, empty if selective else None, b"acme")
            # No caller-supplied classification can replace the actual opening.
            yield 399, [anchor, frames[:21], b"payroll"], None
            # A first pass over a longer journal or a different signed suffix
            # cannot establish the projection of this prefix. In both tests
            # the opening at ordinal 20 and all earlier evidence stay identical.
            yield query(frames[:-2], None, history=branch.frames)
            b.rows.pop()  # Omit the child's Enqueue and re-sign its approval frame one tick later.
            clock, entries = b.rows[-1]
            b.rows[-1] = clock + 1, entries
            other = b.snapshot().frames
            require(other[:-1] == branch.frames[:-3] and other[-1] != branch.frames[-3],
                    "only the final approval frame differs")
            yield query(frames[:-2], None, history=other)


def overlaps(tool, temp, base, *, probe=True):
    """Distinguish a solo target from a distinct Revision with the same Tree."""
    changed, unchanged, repaired = ("bad", "R"), ("bad", "back"), ("left", "back")
    # Flags from operation 377 are rollback, inverse, fix-forward,
    # Release eligibility, live dependency, immutable Tree projection.
    for solo, tip, outcome in (
        (True, changed, None),
        (True, unchanged, [True, False, False, False, False, False]),
        (False, unchanged, [True, True, False, False, False, False]),
        (False, repaired, [True, True, True, False, True, True]),
    ):
        b = Retraction(tool, temp, base, tip=tip, note=False)
        b.append(*(tip if solo else repaired), False, solo=solo)
        signed = b.snapshot()
        require((b.tree == b.snapshots[2][1]) == (solo or tip == repaired), "candidate vs tip")
        if probe:
            verify(temp, signed, FALSE_REVERT if outcome is None else None)
        evidence = opening(b, signed)
        yield 377, [evidence, 20, b"chg_cut2"], outcome
        yield 377, [signed.frames[:-1], encode(b.rows[-1][1][0]), evidence[3], [],
                    evidence[2]], outcome is not None
        if probe and outcome is not None:
            b.depends()
            verify(temp, b.snapshot(), None if outcome[4] else NO_PARENT)
