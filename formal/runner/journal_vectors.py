"""Queue projections derived from raw, signed history with no supplied exit list."""

from .branch_vectors import Branch
from .content_fixtures import observation, preimage
from .core_wire import canonical
from .group_vectors import paired_commands
from .log_bytes import Signatures
from .log_fixtures import signed_branch
from .wire import encode, require


def revisions(frames, packed):
    """Expose exactly the kind 6 openings needed by the tag 10 reader."""
    for raw, obs, calls, items, cuts in frames:
        hashes = list(obs)
        members = list(items)
        for _, tag, data in canonical(raw)[3]:
            if tag != 10:
                continue
            rev = data[1]
            header = packed[*rev, 6]
            hashes.append(observation(rev[0], preimage(6, header)))
            members.append([rev, 6, header])
        yield [raw, hashes, calls, members, cuts]


def witness(ordinal, *, present=True):
    n = (ordinal + 1) // 2 if present else 0
    return [True, n, list(range(1, n + 1)), [n] if present and ordinal % 2 else [], []]


def accepted_prefixes(tool, temp, fixture, anchor, source, packed, *, controls):
    from .log_interop import hash_inputs

    frames = list(revisions(source, packed))

    def case(data, expected=None, repo="acme"):
        return 399, [anchor, data, repo.encode()], expected

    # These five histories contain no enqueued Changes. They exercise
    # actual control, rotation, publication, job, landing, sequence,
    # effect and media inputs, including the empty pre-genesis cut.
    for n in range(len(frames) + 1):
        yield case(frames[:n], witness(0))
    if not controls:
        return

    # Removing a RevisionHeader may not silently turn a publication
    # into a stutter. A selector conflict or an unverified write also
    # cannot be treated as an accepted no-op.
    raw, hashes, calls, headers, plans = frames[4]
    require(len(headers) == 2, "two first publication openings")
    for j in range(2):
        bad = headers.copy()
        digest, k, header = bad[j]
        bad[j] = [digest, k, header[:-1] + bytes([header[-1] ^ 1])]
        for changed in (bad, headers[:j] + headers[j + 1 :]):
            yield case([*frames[:4], [raw, hashes, calls, changed, plans]])
    yield case(frames[:5] + frames[6:7])
    yield case(frames[:1] * 2)

    b = Branch(tool, temp, fixture)
    base = frames[:6]
    first, exits, clear, again = paired_commands(
        b, [canonical(f[0])[3] for f in base]
    )
    second_exit = []
    for repo, tag, body in exits:
        b.repo = repo
        second_exit.append(b.client(tag, [body[0]], "withdraw_next_" + repo))
    sig = Signatures(tool, temp)
    sig.enroll(b.writer.kid, b.writer.vk)

    def complete(groups):
        tail = [(1230 + 10 * i, entries) for i, entries in enumerate(groups)]
        fork = signed_branch(
            fixture, 6, tail, b.media, b.requests, b.alice, b.writer
        )
        verified = list(base)
        for raw_frame, (_, _, obs) in list(
            zip(fork.frames, hash_inputs(fork.frames), strict=True)
        )[6:]:
            msg, key, signature, entries = canonical(raw_frame)
            require(all(tag in (11, 16) for _, tag, _ in entries), "unchanged Pack cut")
            sig.verify("jframe-sig", msg, key, signature)
            _, (_, _, _, _, pub, call) = sig.observed[-1]
            verified.append([raw_frame, [*obs, pub], [call], [], base[-1][4]])
        return verified

    for reverse in (False, True):
        def pair(es):
            return es[::-1] if reverse else es

        stream = complete([pair(first), pair(exits), pair(again), pair(second_exit)])
        for repo in ("acme", "payroll", "web"):
            for count in range(1, 5):
                expected = witness(count, present=repo != "web")
                yield case(stream[: 6 + count], expected, repo)
        unilateral = complete([pair(first), pair(exits)[:1]])
        for repo in ("acme", "payroll"):
            now = 2 if pair(exits)[0][0] == repo else 1
            yield case(unilateral, witness(now), repo)
        # A local withdrawal and a partner clearance can be projected
        # through two different tag readers. Both remove the active row.
        mixed = complete([pair(first), pair([exits[0], clear[1]])])
        for repo in ("acme", "payroll"):
            yield case(mixed, witness(2), repo)
    # The admission counter survives a withdrawal.
    yield case(complete([first, exits, first]))
    yield from primary_moves(tool, temp, fixture, anchor, frames[:9])
    return anchor, frames[:9], sig


def primary_moves(tool, temp, fixture, anchor, base, *, probe=True):
    """A signed selection validates both the root duty and the old Branch."""
    from .access_matrix import group
    from .consumer_vectors import pinned
    from .log_interop import hash_inputs

    b = Branch(tool, temp, fixture)
    signatures = Signatures(tool, temp)
    for who in (b.alice, b.lead, b.writer):
        signatures.enroll(who.kid, who.vk)
    for actor, key, name, rejection in (
        ("usr_alice", b.alice, "main", None),
        ("usr_alice", b.alice, "unlanded", "SetPrimaryBranch requires an existing already-landed branch in repo"),
        ("usr_bob", b.lead, "main", "RootOperatorCommand signer lacks GlobalAdmin/RepoAdmin role"),
    ):
        command = key.signed(
            "op-sign", [1, 1, actor, "move", 1290, 1390, [7, [2, ["payroll", name]]]]
        )
        slot = ["payroll", 7, [command]]
        fork = b.snapshot((1300, [slot]))
        if probe:
            for view in (0, 2):
                require(pinned(temp, fork, view, denial=rejection) == (rejection is None),
                        "primary branch admission")
        raw = fork.frames[-1]
        _, _, obs = list(hash_inputs(fork.frames))[-1]
        signatures.verify("jframe-sig", *canonical(raw)[:3])
        signatures.verify("op-sign", *command)
        points = [s for _, s in signatures.observed[-2:]]
        signed = [raw, [*obs, *[x[-2] for x in points]], [x[-1] for x in points], [], base[-1][4]]
        yield 399, [anchor, [*base, signed], b"payroll"], (
            witness(0) if rejection is None else None
        )
        yield group([slot], True)
        if rejection is None:
            for order in ([slot, b.source], [b.source, slot]):
                yield group(order, False)


def extend(context, fork):
    """Add signed slots after the first joint landing, including retirements.

    Open the final surviving RevisionHeaders only. Reconstruct the historical
    inventory from the authenticated slots and the retired directory references.
    """
    from .log_bytes import index
    from .log_interop import hash_inputs

    anchor, base, signatures = context
    require([x[0] for x in base] == fork.frames[:9], "signed queue base")
    frames = list(base)
    final = canonical(fork.pages[0][0])
    survivors = {m[0] for m in final[2]}
    packed = {}
    for meta, raw in zip(fork.catalog, fork.packs, strict=True):
        if meta[0] not in survivors:
            continue
        for key, value in index(raw)[1].items():
            require(packed.setdefault(key, value) == value, "ambiguous RevisionHeader")
    inventory = {m[0]: m for m in canonical(base[-1][4][0][1][0])[2]}
    tombs, refs = [], []
    for i, (_, _, obs) in enumerate(hash_inputs(fork.frames)):
        if i < 9:
            continue
        raw = fork.frames[i]
        msg, key, signature, entries = canonical(raw)
        start = len(signatures.observed)
        signatures.verify("jframe-sig", msg, key, signature)
        for repo, tag, data in entries:
            require(tag in (10, 11, 12, 16, 17, 20), "unexpected queue extension type")
            if tag == 20:
                for command in data[4]:
                    signatures.verify("op-sign", *command)
                tombs.extend([repo, member, i] for member in data[0])
                for ref in data[2]:
                    prior = inventory.pop(ref[1])
                    require(ref == [repo, prior[0], prior[4], prior[5], prior[3]],
                            "unmatched retirement")
                    refs.append(ref)
            if tag in (10, 20):
                for m in data[7 if tag == 10 else 1]:
                    require(m[0] not in inventory, "upload incarnation reused")
                    inventory[m[0]] = m
        ordered = [inventory[k] for k in sorted(inventory)]
        views = []
        for repo, _ in base[-1][4]:
            selected = [m for m in ordered if repo is None or m[1].encode() == repo]
            removed = [m for m in tombs if repo is None or m[0].encode() == repo]
            retired = [m for m in refs if repo is None or m[0].encode() == repo]
            views.append([repo, [encode([1, 0, selected, removed, retired])]])
        calls = []
        for _, observed in signatures.observed[start:]:
            obs.append(observed[-2])
            calls.append(observed[-1])
        frames.extend(revisions([[raw, obs, calls, [], views]], packed))
    require([1, 0, ordered, tombs, refs] == final, "queue suffix must recover exact signed inventory")
    return anchor, frames


def returning(context, fork, expected):
    """Check local authority with no forecast of the final queue as input."""
    from .retract_histories import branch_evidence

    anchor, frames = extend(context, fork)
    for frame in frames[9:]:
        for repo, tag, body in canonical(frame[0])[3]:
            if tag == 16 and body[0][0] == 2 and body[0][1][3][0] == 0:
                frame.append(branch_evidence(fork, repo, body[0][1][0]))
    for repo in ("payroll", "acme"):
        result = None
        if expected is not None:
            width, live = expected[repo]
            result = [True, width, list(range(1, width + 1)), live, []]
        yield 399, [anchor, frames, repo.encode()], result
