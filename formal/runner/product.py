"""PS-PROJ-00..08 product observations on the signed fixture histories.

Use a separate, deliberately finite *review profile*. Fields are ordered
as in the eight projection clauses. Each carries a commitment to the
concrete field or the listed witness. A sample event can be checked for
agreement with both endpoints without interpreting it as a TLC edge.
MachineNext remains a distinct requirement. No projection invents a
checkout for a checkpoint, an authority signature or a missing grant.
"""

from hashlib import sha384

from . import catalog, rings, trace_spec
from .wire import encode, decode, require

COORDINATES = (
    "len epoch node writer_state clock footprints snapshots applied fold_eq "
    "principals keys roles runner_repos denials pack_segments physical tombstones "
    "pending pins deletes checkpoints cache storage_epoch dispatches leases settlements "
    "receipts qualifications repo_taint scope_taint tips changes approvals queue lanes periods "
    "releases bisect sequences effects bundle"
).split()
FORMULAS = (
    "len epoch node writer_state clock footprints",
    "len snapshots applied fold_eq",
    "principals keys roles runner_repos denials",
    "pack_segments physical tombstones pending pins deletes checkpoints cache storage_epoch",
    "dispatches leases settlements receipts qualifications repo_taint scope_taint",
    "tips changes approvals queue lanes periods",
    "releases bisect sequences effects",
    "bundle",
)


def commit(v):
    return [2, sha384(encode(v)).digest()]


def cells(values):
    require(set(values) == set(COORDINATES), "incomplete product")
    return [commit(values[k]) for k in COORDINATES]


def observe(image, prefix, bundle):
    """Authenticated cut with no live worker leases or pending offers.

    This profile observes all activated physical names before local purge.
    The bundle cell contains independently verified results for the full
    stream and every Repository created at this cut.
    """
    from .frame_access import Footprints
    from .log_bytes import physical as allocation

    picture, matches_rebuild = image
    (
        cursor,
        entries,
        live,
        tomb,
        branches,
        releases,
        keys,
        repos,
        roster,
        receipts,
        jobs,
        grants,
        votes,
        quals,
        signatures,
        epochs,
        retired,
        owners,
        idem,
        policies,
        decisions,
        module_events,
        primary,
    ) = picture
    ((_, length, epoch, clock, long_step),) = cursor
    require(length == len(prefix) == len(signatures), "cut cursor")
    require(
        long_step == (length >= 2 and clock - decode(signatures[-2][-1])[5] > 43200000),
        "persisted prior interval",
    )
    coords = {k: [] for k in COORDINATES}
    # Reconstitute the actual slot inputs in their exact ordinal order.
    grouped = []
    history = Footprints()
    footprints = []
    serial = 0
    for n, raw in enumerate(prefix):
        header, _, _, values = decode(raw, depth_limit=32)
        h = decode(header)
        require(n == h[1] and len(values) == h[6], "prefix bounds")
        footprints.append(history.apply(values))
        for r, t, x in values:
            if t not in (10, 14, 20, 21):
                continue
            for m in x[{10: 7, 14: 5, 20: 1, 21: 4}[t]]:
                owner, i = allocation(m)
                if owner == epoch:
                    serial = max(serial, i)
        grouped.extend((n, i, e[1], encode(e)) for i, e in enumerate(values))
    require(entries == grouped, "retained slots")
    writer = signatures[-1][2] if prefix else None
    require(
        (not prefix and not owners) or owners[-1][:2] == (epoch, writer),
        "single epoch owner",
    )
    principals = []
    initial_roles = []
    physical = set()
    settlements = []
    activation_cuts = set()
    taint_epochs = {}
    first_or_selected = {}
    dependencies = set()
    for n, i, t, value in entries:
        repo, kind, data = decode(value, depth_limit=32)
        require(kind == t, "slot tag")
        if t == 0:
            principals.append((data[0], 0, data[0]))
            initial_roles.append([None, data[0], 0])
        if t == 3:
            principals.append(decode(data[0][0])[-1][1][:3])
        if t == 7:
            action, payload = decode(data[0][0])[-1][1]
            if action == 2:
                require(payload[0] == repo, "primary selection scope")
                first_or_selected[repo] = payload[1]
        if t == 17:
            window = data[1]
            first_or_selected.setdefault(repo, window[1])
            require(window[11] is None, "classify retractions with the archive profile")
            for item in window[5]:
                dependencies.add((repo, window[1], tuple(item[2])))
        require(t != 16, "observe the queue with the admission profile")
        if t == 10:
            activation_cuts.add(n)
            physical.update(pack[0] for pack in data[7])
        if t == 14:
            settlements.append((repo, data[0], data[1], data[2], data[3], n, i))
            if data[5]:
                activation_cuts.add(n)
            physical.update(pack[0] for pack in data[5])
        if t == 20:
            activation_cuts.add(n)
            taint_epochs[repo] = taint_epochs.get(repo, 0) + 1
            physical.update(pack[0] for pack in data[1])
        if t == 21 and (data[4] or data[5]):
            activation_cuts.add(n)
            physical.update(pack[0] for pack in data[4])
    require(epochs == list(enumerate(sorted(activation_cuts), 1)), "activation cut")
    require(set(k for k, _, _ in live) <= physical, "missing physical")
    require((bundle is None) == (length == 0), "bundle genesis")
    if bundle is not None:
        require(
            {k for k, _ in bundle} == {None, *[r for (r,) in repos]}
            and len(bundle) == len(repos) + 1,
            "roster totality",
        )
    require(len(settlements) == len(decisions), "settlement coverage")
    require(sorted(first_or_selected.items()) == primary, "primary selection history")
    coords.update(
        len=length,
        epoch=epoch if prefix else None,
        node=writer,
        clock=clock,
        footprints=footprints,
        applied=length,
        fold_eq=matches_rebuild,
        principals=principals,
        keys=keys,
        roles=initial_roles + [[r, p, role] for r, p, t, role in grants if t == 0],
        runner_repos=[[r, p] for r, p, t, role in grants if t == 1],
        pack_segments=live,
        physical=sorted(physical),
        tombstones=tomb,
        storage_epoch=[epochs[-1][0] if epochs else 0, retired, serial],
        dispatches=jobs,
        settlements=settlements,
        receipts=receipts,
        qualifications=quals,
        repo_taint=sorted(taint_epochs.items()),
        tips=branches,
        changes=roster,
        approvals=votes,
        # Eight fields in PS-PROJ-06 order. The base histories contain
        # no admissions, stops, queued groups or retractions. They still
        # have branch dependencies from every item of each landing.
        queue=[[], [], [], sorted(dependencies), [], [(r, 1) for (r,) in repos], policies, primary],
        effects=[[], idem],
        releases=releases,
        bundle=bundle,
    )
    return coords


def event(name, idx, epoch, action, a, b, description):
    src, cfg = description
    # Stage 1 profile, separate from the model-specific TLC replay stream.
    before, after = commit(a), commit(b)
    payload = dict(args=[], before=a, after=b, cfg_sha256=cfg, tla_sha256=src)
    label = [0, action] if a != b else [1, "Unchanged"]
    wire = [1, idx, epoch, name, label, before, after, payload]
    obs = [[2, encode(a), before[1]], [2, encode(b), after[1]]]
    return obs, wire


def local_actions(values):
    """Single-field probes. Names here are independent of Lean's slot numbers."""
    expected = (
        "writer_state",
        "snapshots checkpoints",
        "pending storage_epoch",
        "pins",
        "cache",
        "leases",
        "lanes",
        "bisect",
        "deletes",
        "physical",
        "",
        "writer_state snapshots pending pins storage_epoch leases lanes bisect",
    )
    for k, names in enumerate(expected):
        for i, name in enumerate(COORDINATES):
            changed = list(values)
            changed[i] = commit(["runtime", k, i])
            yield 392, [values, changed, k], name in names.split()
    yield 392, [values, values, 12], False
    yield 392, [values[:-1], values, 0], False
    yield 392, [values, values[:-1], 0], False


def apply_effects(a, b, source, controls):
    yield 392, [a, b, source], True
    if isinstance(source, bytes):
        yield 392, [a, b, 11], False  # a restart cannot install a signed frame
        if controls:
            for name in ("len", "applied", "footprints", "writer_state"):
                post = list(b)
                i = COORDINATES.index(name)
                post[i] = commit(["unsolicited"]) if name == "writer_state" else a[i]
                yield 392, [a, post, source], False
            yield 392, [a, b, source + b"\x00"], False
    elif a != b:
        yield 392, [a, b, 10], False


def transition(pre, post, index, ep, action, ids, *, mutations, source):
    a, b = cells(pre), cells(post)
    yield from apply_effects(a, b, source, mutations)
    flags = []
    for i, (name, form) in enumerate(zip(rings.MACHINES, FORMULAS, strict=True)):
        ks = form.split()
        left = [commit(pre[k]) for k in ks]
        right = [commit(post[k]) for k in ks]
        flags.append(left != right)
        obs, row = event(name, index, ep, action, left, right, ids[i])
        yield 279, [a, b, i, obs, encode(row)], True
        if mutations and i == index % 8:
            flip = [1 - row[4][0], row[4][1]]
            yield 279, [a, b, i, obs, encode([*row[:4], flip, *row[5:]])], False
            yield 279, [a, b, (i + 1) % 8, obs, encode(row)], False
            yield 279, [a, b, i, [], encode(row)], False
            wrong = list(a)
            wrong[COORDINATES.index(ks[-1])] = commit(["missing"])
            yield 279, [wrong, b, i, obs, encode(row)], False
    yield 278, [a, b, flags], True
    if action == "ApplyFrame":
        require(flags[0:2] == [True, True], "length affects two coordinates")
        if index == 5:
            require(flags[4:6] == [True, True], "dispatch and approval atomic")
        if index == 14:
            require(flags[3:5] == [True, True], "redaction and generation atomic")
    for i in range(8):
        yield 278, [a, b, [*flags[:i], not flags[i], *flags[i + 1 :]]], False


def cases(frames, images, bundles, *, controls=False):
    suite = catalog.load()
    descriptors = [trace_spec.descriptor(suite.models[n])[:2] for n in rings.MACHINES]
    require(len(images) == len(frames) + 1 == len(bundles), "all replay cuts")
    xs = [observe(image, frames[:k], bundles[k]) for k, image in enumerate(images)]
    physical = [
        b["storage_epoch"][0] != a["storage_epoch"][0]
        for a, b in zip(xs[:-1], xs[1:], strict=True)
    ]
    require(
        [i for i, changed in enumerate(physical) if changed]
        == [
            n
            for n in (4, 6, 10, 12, 14, 17 if len(frames) == 19 else 16)
            if n < len(frames)
        ],
        "storage epoch boundaries",
    )
    yield 285, [0, frames, [sum(physical)]], [sum(physical), physical, True]
    for i, (a, b) in enumerate(zip(xs[:-1], xs[1:], strict=True)):
        yield from transition(
            a,
            b,
            i,
            b["epoch"],
            "ApplyFrame",
            descriptors,
            mutations=controls,
            source=frames[i],
        )
    if not controls:
        return
    before = xs[-1]
    # Post-commit, local observations, including an exact end-to-end stutter.
    kinds = (0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 8, 10)
    for tag, patch in zip(
        kinds,
        (
            {"writer_state": [["node_standby", 16, 2, 12000, False]]},
            {"writer_state": [["node_standby", 16, 2, 12000, True]]},
            {"snapshots": [[15, False]], "checkpoints": [15]},
            {"checkpoints": [], "snapshots": []},
            {"pending": ["upload-1"]},
            {"pending": []},
            {"pins": [before["physical"][0]]},
            {"pins": []},
            {"cache": ["cached"]},
            {"cache": []},
            {"leases": ["attempt"]},
            {"leases": []},
            {"lanes": ["main"]},
            {"lanes": []},
            {"bisect": ["search"]},
            {"bisect": []},
            {"deletes": [[before["storage_epoch"][1][0][0], "intent"]]},
            {
                "physical": [
                    x
                    for x in before["physical"]
                    if x != before["storage_epoch"][1][0][0]
                ]
            },
            {"deletes": [[before["storage_epoch"][1][0][0], "done"]]},
            {},
        ),
        strict=True,
    ):
        after = before | patch
        yield from transition(
            before, after, 15, 2, "Local", descriptors, mutations=False, source=tag
        )
        before = after
    v = cells(before)
    yield from local_actions(v)
    yield 278, [v, v, [False] * 7], False
    yield 278, [v, v[:-1], [False] * 8], False
    yield 278, [v[:-1], v, [False] * 8], False


def inventory_cases(fixture, uses, images, bundles, seals, *, controls, tool, temp):
    """Join independently folded SQLite cuts to actual manifest pages.

    Cover the empty roster and every subsequent cut. Equality includes row
    order and contents. Digest substitutions keep both byte and row counts.
    Only the review fixtures assume a single page for the mutation probes.
    """
    from .sqlite_core import inventory_order

    cuts = []
    plans = {}
    for envelope, pages, _ in seals:
        manifest = decode(decode(envelope)[0])
        key = manifest[4], manifest[2]
        require(key not in plans, "duplicate scope at cut")
        plans[key] = pages
    for n in range(1, len(images)):
        state, rebuilt = images[n]
        require(rebuilt and n == state[0][0][1], "unaligned inventory cut")
        repos = [r.encode() for (r,) in sorted(state[7])]
        source = encode(
            [
                [decode(raw) for _, _, raw in sorted(state[2])],
                *inventory_order(state[1], state[3], state[16]),
            ]
        )
        views = [
            [r.encode() if r is not None else None, plans.pop((n, r))]
            for r, _ in bundles[n]
        ]
        cuts.append(views)
        yield 371, [repos, source, views], True
        if not controls:
            continue
        yield 371, [repos, source, views[:-1]], False
        if repos:
            yield 371, [repos, source, views + [views[-1]]], False
            if any(owner.encode() == repos[0] for _, owner, _ in state[2]):
                yield 371, [repos[1:], source, views[:1] + views[2:]], False
        for j, (r, pages) in enumerate(views):
            (raw,) = pages
            for col, field in ((2, 3), (3, 1), (4, 4)):
                page = decode(raw, depth_limit=32)
                if not page[col]:
                    continue

                def replacing(bs):
                    return (
                        371,
                        [repos, source, views[:j] + [[r, [bs]]] + views[j + 1 :]],
                        False,
                    )

                row = page[col][0]
                d = row[field][1]
                row[field][1] = bytes([d[0] ^ 1]) + d[1:]
                changed = encode(page)
                require(len(changed) == len(raw), "equal width mutation")
                yield replacing(changed)
                row[field][1] = d
                if len(page[col]) > 1:
                    page[col][0], page[col][1] = page[col][1], page[col][0]
                    yield replacing(encode(page))
                    page[col][0], page[col][1] = page[col][1], page[col][0]
                page[col].pop()
                yield replacing(encode(page))
    require(not plans, "unprojected inventory")

    yield from prospective(fixture, uses, images, cuts, controls=controls)
    from .journal_vectors import accepted_prefixes

    anchor, frames, packed = yield from authority_replay(
        fixture, uses, images, cuts, controls=controls
    )
    return (yield from accepted_prefixes(
        tool, temp, fixture, anchor, frames, packed, controls=controls
    ))


def prospective(fixture, uses, images, cuts, *, controls):
    """Feed all guards identical frame bytes and candidate plans at every ordinal."""
    from . import clock_vectors
    from .log_bytes import index
    from .content_fixtures import observation
    from .core_wire import canonical

    frames = []
    issued = 0
    totals = [[0] * 6]
    for i, (_, args, _) in enumerate(clock_vectors.published(fixture, uses)):
        src, anchor, _, live, obs, calls, _, reg, signers, _ = args
        openings = []
        for _, tag, data in canonical(src[1])[3]:
            if tag == 13 and data[0][1] == 3:
                issued += 1
                origin, li = data
                obs.append(
                    observation(
                        origin[6][0],
                        b"wvn-job-req-v1\0" + encode([1, *origin[:3], *li]),
                    )
                )
            if tag == 14 and data[1][1] == 3:
                issued += 1
                sid = data[0]
                members = [
                    items[(*sid, 8)]
                    for raw in fixture.packs
                    if (*sid, 8) in (items := index(raw)[1])
                ]
                require(len(members) == 1, "retry history input")
                raw, _ = canonical(members[0])
                openings.append([sid, raw])
                obs.append(observation(sid[0], b"wvn-settlement-v1\0" + raw))
                _, origin, li, _ = canonical(raw)
                obs.append(
                    observation(
                        origin[6][0],
                        b"wvn-job-req-v1\0" + encode([1, *origin[:3], *li]),
                    )
                )
        frames.append([src, live, obs, calls, reg, signers, openings, cuts[i]])
        state = images[i + 1][0]
        totals.append(
            [i + 1, len(state[7]), len(state[2]), len(state[3]), len(state[16]), issued]
        )
    require(len(frames) == len(cuts) and frames, "joined history")

    def run(fs, want=None, genesis=anchor):
        return 373, [genesis, fs], want

    for i in range(len(frames) + 1):
        yield run(frames[:i], totals[i])
    # Rebuilds must use the complete ordered records, even for an
    # already purged prefix. Alter only the full view while retaining all
    # valid filtered plans, then only one nonempty filtered plan.
    from copy import deepcopy

    for i, frame in enumerate(frames):
        if frame[6]:
            sid, body = frame[6][0]
            for evidence in ([], [[sid, body + b"!"]], frame[6] * 2):
                new = frame.copy()
                new[6] = evidence
                yield run([*frames[:i], new])
        if totals[i + 1][3:5] == totals[i][3:5]:
            continue
        for j, (_, pages) in enumerate(frame[-1]):
            page = canonical(pages[0])
            for column in (3, 4):
                if not page[column]:
                    continue
                changed = deepcopy(frame[-1])
                target = deepcopy(page)
                target[column] = target[column][:-1]
                changed[j][1][0] = encode(target)
                yield run([*frames[:i], [*frame[:-1], changed]])
    if not controls:
        return
    yield run(frames, None, [anchor[0], b"!" * len(anchor[1])])
    yield run(frames[1:])
    yield run(frames[:1] + frames[:1])
    for i in (0, 1, 4, 8, len(frames) - 1):
        for k in (2, 3, 7):
            row = frames[i].copy()
            row[k] = []
            yield run([*frames[:i], row])
    yield run(frames[:2] + frames[3:4])
    # At publication, passing either the pre-frame plans or a partial
    # roster would accept a cut based on a different state.
    row = frames[4].copy()
    require(row[-1] != frames[3][-1], "catalog delta")
    for plans in (frames[3][-1], row[-1][:-1], row[-1] + [row[-1][-1]]):
        yield run(frames[:4] + [[*row[:-1], plans]])


def authority_replay(fixture, uses, images, cuts, *, controls):
    """Supply raw frames, verified primitive observations and Pack evidence.
    The input has no external signer list, Runner grants or seed table.
    Compare key provenance, epochs, job ledgers and inventory counts with
    a separate SQLite replay after every frame.
    """
    from .log_bytes import index
    from .core_wire import canonical
    from .content_fixtures import observation
    from .log_interop import hash_inputs

    by_value = {(tag, x[3]): x for tag, x in uses}
    packed = {}
    for raw in fixture.packs:
        for key, data in index(raw)[1].items():
            require(
                packed.setdefault(key, data) == data, "inconsistent duplicate member"
            )
    frames = []
    retired = set()

    def compare(length):
        picture, good = images[length]
        require(good, "failed SQLite checkpoint cross-check")
        ((_, n, epoch, clock, _),) = picture[0]
        require(n == length, "authority prefix")
        # No writer exists until genesis. The SQL cursor reserves 1 for
        # initialization. The Lean cursor uses the predecessor value 0.
        writer = picture[14][-1][2].encode() if n else None
        keys = []
        for kid, owner in picture[6]:
            alg, value = canonical(kid)
            keys.append([alg, value, owner.encode(), kid not in retired])
        repos = sorted(r.encode() for (r,) in picture[7])
        return [
            n,
            epoch if n else 0,
            clock,
            writer,
            sorted(keys),
            repos,
            len(picture[10]),
            sum(t == 14 for _, _, t, _ in picture[1]),
            len(picture[2]),
            len(picture[3]),
            len(picture[16]),
        ]

    outputs = [compare(0)]
    for i, (current, src, obs) in enumerate(hash_inputs(fixture.frames)):
        raw = src[1]
        if i == 0:
            anchor = current
        header, _, _, entries = canonical(raw)
        calls = []
        members = {}

        def key(kid, vk):
            obs.append(observation(kid[0], b"wvn-pubkey-v1\0" + encode(vk)))

        def use(domain, body):
            _, _, _, _, pub, u = by_value[domain, body]
            obs.append(pub)
            calls.append(u)

        def fetch(d, k):
            b = packed[*d, k]
            members[*d, k] = [d, k, b]
            return b

        use(14, header)
        for repo, tag, data in entries:
            if tag == 0:
                for j in (2, 5, 8):
                    key(data[j], data[j + 1])
            if 2 <= tag <= 8:
                cmd = data[0][0]
                use(3, cmd)
                payload = canonical(cmd)[6][1]
                if tag == 3 and payload[3] is not None:
                    key(*payload[3])
                if tag == 4:
                    if payload[1] is not None:
                        key(*payload[1])
                    if payload[2] is not None:
                        retired.add(encode(payload[2]))
                if tag == 5:
                    key(*payload[1][1:])
                if tag == 6:
                    key(*payload[1:3])
                if tag == 8 and payload[0][0] == 0:
                    retired.add(encode(payload[0][1]))
            if tag in (9, 20):
                for command in data[-1]:
                    use(3, command[0])
            if tag not in (13, 14):
                continue
            if tag == 13:
                origin, inputs = data
            else:
                sid, origin, kind, rid, _, _ = data
                payload, _ = canonical(fetch(sid, 8))
                use(31, payload)
                obs.append(observation(sid[0], b"wvn-settlement-v1\0" + payload))
                _, same, inputs, _ = canonical(payload)
                require(same == origin, "settlement origin")
                if kind == 0:
                    receipt, _ = canonical(fetch(rid, 9))
                    use(30, receipt)
                    obs.append(observation(rid[0], b"wvn-receipt-v1\0" + receipt))
            req = origin[6]
            obs.append(
                observation(
                    req[0], b"wvn-job-req-v1\0" + encode([1, *origin[:3], *inputs])
                )
            )
            spec = inputs[4]
            obs.append(observation(spec[0], b"wvn-check-spec-v1\0" + fetch(spec, 11)))
        frames.append([raw, obs, calls, list(members.values()), cuts[i]])
        outputs.append(compare(i + 1))

    def run(fs, want=None):
        return 376, [anchor, fs], want

    for n, expected in enumerate(outputs):
        yield run(frames[:n], expected)
    if controls:
        yield run(frames[1:])
        yield run(frames[:1] * 2)
        yield run(frames[:2] + frames[3:4])
        yield run([*frames[:2], frames[4], frames[3]])
        for i in [3, 5, 6, 14]:
            new = frames[i].copy()
            new[0] = new[0][:-1]
            yield run([*frames[:i], new])

    # Refuse omission of any needed primitive, unsigned acceptance of any
    # one signature, and every absent typed member in a job proof.
    # Recheck the terminal evidence on the external retry branch, even
    # though its common prefix is already covered by the primary cases.
    for i, frame in enumerate(frames):
        branch = any(
            t in (13, 14) and data[0 if t == 13 else 1][1] == 3
            for _, t, data in canonical(frame[0])[3]
        )
        if not (controls or branch):
            continue
        for j in (1, 2, 3):
            values = frame[j]
            for k, item in enumerate(values):
                if j == 1 and values.count(item) > 1:
                    continue
                new = frame.copy()
                new[j] = values[:k] + values[k + 1 :]
                yield run([*frames[:i], new])
                if j == 2:
                    denial = item[:-1] + [False]
                    new = frame.copy()
                    new[j] = values[:k] + [denial] + values[k + 1 :]
                    yield run([*frames[:i], new])
                if j == 3:
                    d, kind, b = item
                    changed = b[:-1] + bytes([b[-1] ^ 1])
                    new = frame.copy()
                    new[j] = values[:k] + [[d, kind, changed]] + values[k + 1 :]
                    yield run([*frames[:i], new])
    return anchor, frames, packed
