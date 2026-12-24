"""Fresh co-landings over the published four-frame enrollment prefix.

The only differences between runs are the consumer mode and its dependent
bytes. We vary visibility without re-signing a single JournalFrame.
"""

import json
import os
import subprocess
import sys
import tomllib

from . import VECTORS, core_wire as w
from .log_fixtures import (
    FixtureKey,
    digest,
    incarnation,
    named,
    pack,
    pinned_env,
    signed_branch,
)
from .wire import encode, require


def build(base, alice, lead, writer, mode, *, runner=None, declarations=None):
    media, requests = {}, {}
    approvals, pubs, lands = [], [], []
    group = incarnation(1, 7002)

    def store(r, *items):
        raw, meta = pack(
            r, incarnation(1, 1 + len(media)), sorted(items, key=lambda row: row[0][1])
        )
        media[meta[0]] = raw
        return meta

    def member(k, d, body):
        raw = encode(body)
        return named(d, raw), k, raw

    def request(label, *fields):
        idem = "idem_" + label
        raw = encode([1, *fields, idem])
        requests[idem] = raw
        return [idem, named("req", raw)]

    def caller(tag, who, key, label, *args):
        data = [who, who, *request(label, *args)]
        sig = key.sign("caller-auth", encode([1, r, tag, *data]))
        return [*data, [0, [key.kid, sig]]]

    for n, r in enumerate(("acme", "payroll")):
        title = "chg_" + r
        checks, consumers, extra = {}, [], []
        source = "policy_owners = [0]\n[branches.main]\nassurance = 0\napprover_roles = [0,1,2]\n"
        if r == "acme":
            source += f'[[consumers]]\ndownstream_repo = "payroll"\ndownstream_branch = "main"\ncheck_ids = ["rust:compile"]\nmode = {mode}\n'
            c = tomllib.loads(source)["consumers"][0]
            consumers.append(
                [
                    c[x]
                    for x in (
                        "downstream_repo",
                        "downstream_branch",
                        "check_ids",
                        "mode",
                    )
                ]
            )
        else:
            clean_env = w.canonical(base.env)
            clean_env[2] = None
            env_raw = encode(clean_env)
            chk, env = named("check-spec", base.check), named("env-fp", env_raw)
            checks["rust:compile"] = [chk, "linux", 1, ["default"], [env], None, None]
            extra = [(chk, 11, base.check), (env, 12, env_raw)]
            source += f'[checks."rust:compile"]\nplatform = "linux"\nassurance = 1\nvariants = ["default"]\ncheck_spec_digest = "1:{chk[1].hex()}"\napproved_env_fingerprints = ["1:{env[1].hex()}"]\n'
        tomllib.loads(source)
        policy = member(
            13,
            "policy",
            [
                1,
                [0],
                1,
                [],
                [],
                checks,
                {},
                {"main": [False, False, 8, 4, 0, [0, 1, 2], False, False, [], [], []]},
                {},
                consumers,
                [],
            ],
        )
        text = policy[2]
        prose = encode(
            [
                1,
                bytes([77 + mode + n * 2]) * 32,
                "Initialize branch",
                ["policy present"],
                [],
                [],
            ]
        )
        files = [("policy.cbor", text)]
        if declarations is not None:
            files.append(("policy.toml", declarations(r, source).encode("utf-8")))
        dp = store(
            r,
            *[(digest(data), 3, data) for _, data in files],
            (digest(prose), 3, prose),
        )
        attrs = [
            (path, [digest(data), digest(data), False, False, len(data)])
            for path, data in files
        ]
        sub = member(
            1,
            "tree",
            [1, False, False, [[name, [0, fields]] for name, fields in attrs]],
        )
        tree = member(
            1, "tree", [1, False, False, [[".wvn", [2, [sub[0], False, False]]]]]
        )
        delta = [
            0,
            {".wvn/" + name: [0, [*fields, None, None]] for name, fields in attrs},
        ]
        intent_data = [1, digest(prose), [], None]
        intent = member(7, "intent", intent_data)
        author = ["usr_bob", 0, "usr_bob", None, None, "thr_bob" + str(n), None, None]
        rev = member(
            6,
            "rev",
            [
                1,
                r,
                title,
                None,
                [],
                delta,
                tree[0],
                intent[0],
                True,
                1,
                None,
                author,
                1210,
            ],
        )
        tp = store(r, sub, tree, intent, policy, rev, *extra)
        sender = caller(
            10,
            "usr_bob",
            lead,
            "pub_" + r,
            r,
            title,
            rev[0],
            tree[0],
            intent[0],
            [],
            [rev[0]],
            1,
        )
        pubs.append(
            [
                r,
                10,
                [title, rev[0], tree[0], intent[0], [], [rev[0]], 1, [dp, tp], *sender],
            ]
        )
        approval = encode(
            [
                1,
                r,
                title,
                "main",
                rev[0],
                tree[0],
                None,
                "usr_alice",
                "usr_alice",
                0,
                "thr_alice" + str(n),
                1220,
            ]
        )
        vote = [approval, [0, alice.kid], alice.sign("approval", approval)]
        approvals.append([r, 12, [vote, *request("app_" + r, r, vote)]])
        item = [title, vote, rev[0], None, tree[0], None, intent[0], 1290, True]
        window = [
            r,
            "main",
            None,
            None,
            policy[0],
            [item],
            [],
            [],
            [["payroll", "main"]] if r == "acme" else [],
            [dp, tp],
            None,
            None,
        ]
        signer = caller(
            17, "usr_alice", alice, "land_" + r, r, group, *window[1:9], *window[10:]
        )
        lands.append([r, 17, [group, window, *signer]])
    suffix = [(1210, pubs), (1220, approvals)]
    if mode == 0 and runner is not None:
        from .upstream_vectors import commitment

        up, down = (e[2][1] for e in lands)
        final = up[5][-1]
        opening = [*up[:2], final[2], final[4], bytes(range(32, 64))]
        bound = commitment(opening)
        r = "payroll"
        root = down[5][-1][4]
        page = member(14, "scope-page", [1, 0, {}, [[None, []]]])
        scope = member(10, "scope", [1, False, [page[0]], 0, 1])
        fields = [root, None, root, scope[0], chk, True, 0, None, None, bound]
        request_hash = named("job-req", encode([1, r, 0, "rust:compile", *fields]))
        origin = [r, 0, "rust:compile", 73, "run_1", runner.kid, request_hash, 1]
        rec = encode(
            [
                1,
                r,
                runner.kid,
                "rust:compile",
                chk,
                1,
                "linux",
                "default",
                root,
                scope[0],
                None,
                True,
                0,
                env,
                0,
                True,
                True,
                1,
                {},
                None,
                1221,
                1240,
                bound,
            ]
        )
        rid = named("receipt", rec)
        proof = [rec, runner.sign("receipt", rec)]
        payload = encode([1, origin, fields, [0, proof]])
        sid = named("settlement", payload)
        signed = encode([payload, runner.sign("settlement", payload)])
        evidence = store(r, (rid, 9, encode(proof)), (sid, 8, signed), scope, page)
        suffix.append((1250, [[r, 14, [sid, origin, 0, rid, None, [evidence]]]]))
        r = "acme"
        up[7] = [["payroll", "main", rid, opening[4]]]
        signer = caller(
            17, "usr_alice", alice, "land_" + r, r, group, *up[1:9], *up[10:]
        )
        lands[0] = [r, 17, [group, up, *signer]]
    return signed_branch(
        base,
        4,
        [*suffix, (1290, lands)],
        media,
        requests,
        alice,
        writer,
    )


def pinned(temp, fixture, i, *, denial=None):
    path = temp / "replay.wvnbndl"
    path.write_bytes(fixture.bundle(i))
    head = named("jframe", w.canonical(fixture.frames[0])[0])[1].hex()
    tip = named("jframe", w.canonical(fixture.frames[-1])[0])[1].hex()
    cmd = [
        os.environ.get("WVN_GENERATOR_PYTHON", sys.executable),
        "-I",
        "-B",
        str(temp / VECTORS.name),
        "--verify-bundle",
        str(path),
        "--trust-genesis",
        head,
    ]
    result = subprocess.run(
        cmd,
        cwd=temp,
        env=pinned_env(temp),
        text=True,
        capture_output=True,
        timeout=120,
    )
    if result.returncode == 0:
        require(
            json.loads(result.stdout)
            == {"ok": True, "journal_len": len(fixture.frames), "tip": tip},
            "projected tip",
        )
        return True
    if (
        denial is not None
        and result.returncode == 1
        and result.stderr.splitlines()[-1:] == ["ValueError: " + denial]
    ):
        return False
    raise RuntimeError(result.stderr)


def filtered_attestations(
    tool, temp, changed, writer, disclosures, entry, policy, point
):
    """Start at a checked prefix and use only disclosures in this Repository."""
    from .log_bytes import read_stream, Signatures
    from .boundary_vectors import replace
    import copy

    r, window = entry[0], entry[2][1]
    name = r.encode()
    n = len(changed.frames) - 1
    stream = changed.streams[1 if r == "acme" else 2]
    frame = list(read_stream(stream, n + 1))[-1]
    packet = encode(frame)
    _, _, keys, obs = next(
        args
        for op, args, ok in disclosures
        if op == 257 and ok and args[:2] == [packet, name]
    )
    require(len(keys) == 1 and keys[0][0] == name, "one visible Repository")
    seed = keys[0][1]
    sigs = Signatures(tool, temp)
    sigs.enroll(writer.kid, writer.vk)
    sigs.verify("jframe-sig", *frame[:3])
    *_, pub, use = sigs.observed[-1][1]
    node = w.canonical(frame[0])[4].encode()
    prior = w.canonical(changed.frames[-2])[0]
    prev = w.canonical(prior)
    cursor = [n, prev[3], prev[5], named("jframe", prior)]
    anchor = named("jframe", w.canonical(changed.frames[0])[0])
    i = frame[3].index([0, entry])
    live = [[node, writer.kid, encode(writer.vk)]]
    args = [
        packet,
        name,
        seed,
        i,
        anchor,
        prev[4].encode(),
        live,
        cursor,
        [*obs, point, pub],
        use,
        None,
        policy,
    ]
    yield 351, args, [1, len(window[8]), len(window[7])]
    for k, value in (
        (1, b"other"),
        (2, bytes(32)),
        (2, seed[1:]),
        (3, 1 - i),
        (5, b"other"),
        (6, []),
        (7, replace(cursor, 0, n + 1)),
        (7, replace(cursor, 1, cursor[1] + 1)),
        (7, replace(cursor, 2, w.canonical(frame[0])[5] + 1)),
        (7, replace(cursor, 3, anchor)),
        (8, [*obs, pub]),
        (9, replace(use, 5, False)),
        (10, policy),
        (11, policy + b"\x00"),
    ):
        yield 351, replace(args, k, value), None
    wrong = copy.deepcopy(frame)
    wrong[3][i][1][2][1][8] = [] if window[8] else [["other", "main"]]
    header = w.canonical(frame[0])
    for altered in (
        wrong,
        replace(frame, 0, encode(replace(header, 5, header[5] + 1))),
        replace(frame, 3, frame[3][::-1]),
        replace(frame, 3, [frame[3][i]]),
    ):
        yield 351, replace(args, 0, encode(altered)), None


def required_case(sample, runner, tool, temp, policy, policy_obs):
    """Use a real downstream policy, record, signer and co-landing cut."""
    from .receipt_vectors import observations, tree_nodes, swap
    from .content_fixtures import GEAR, observation
    from .log_bytes import Signatures
    from copy import deepcopy

    pair = w.canonical(sample.frames[-1])[3]
    up, down = (e[2][1] for e in pair)
    last = up[5][-1]
    opening = [*up[:2], last[2], last[4]]
    r = down[0]
    event = w.canonical(sample.frames[-2])[3][0]
    sid, origin, _, rid, _, added = event[2]
    packs, members, obs, calls = observations(sample, r)
    service = Signatures(tool, temp)
    service.enroll(runner.kid, runner.vk)
    for k, key, name in ((8, sid, "settlement"), (9, rid, "receipt")):
        body, sig = w.canonical(members[(*key, k)])
        service.verify(name, body, runner.kid, sig)
    (_, signed), (_, receipt) = service.observed
    live = [[m, p] for m, p in packs.items()]
    at_record = [item for item in live if item[0] != encode(added[0])]
    point = [encode(event), signed[1], at_record, [packs[encode(added[0])]], 1, 1250]
    raw = b"wvn-upstream-bind-v1\0" + up[7][0][3] + encode(opening)
    binding = observation(1, raw)
    reader = [
        live,
        [],
        [*obs.values(), signed[4], binding],
        calls,
        GEAR,
        [signed[5], receipt[5]],
    ]
    claim = w.canonical(receipt[3])
    root, scope = claim[8:10]
    cfg = [
        r.encode(),
        claim[3].encode(),
        down[4],
        1290,
        root,
        scope,
        root,
        scope,
        tree_nodes(members, root),
    ]
    row = [len(sample.frames) - 2, 0, point]
    target = [b"payroll", b"main"]

    def trial(
        result=False,
        *,
        slots=pair,
        item=row,
        ctx=cfg,
        dest=target,
        key=rid,
        store=reader,
    ):
        args = [
            sample.frames[:-1],
            [encode(e) for e in slots],
            [b"acme", b"main"],
            None,
            policy,
            [policy_obs],
            ctx,
            item,
            dest,
            key,
            store,
        ]
        return 360, args, result

    yield trial(True)
    yield trial(True, slots=pair[::-1])
    yield trial(slots=pair[:1])
    yield trial(item=swap(row, 0, row[0] - 1))
    yield trial(dest=[b"payroll", b"topic"])
    yield trial(key=sid)
    yield trial(ctx=swap(cfg, 2, up[4]))
    yield trial(ctx=swap(cfg, 4, up[5][-1][4]))
    yield trial(store=swap(reader, 2, reader[2][:-1]))
    for use in reader[-1]:
        yield trial(store=swap(reader, 5, [use]))
    altered = deepcopy(pair)
    altered[0][2][1][7][0][3] = bytes(32)
    yield trial(slots=altered)
    for target_field in (7, 8):
        changed = deepcopy(pair)
        changed[0][2][1][target_field] = []
        yield trial(slots=changed)


def trials(tool, temp, base, disclosure_cases):
    keys = [
        FixtureKey(tool, temp, a, label)
        for a, label in (
            (2, "alice_root"),
            (1, "bob_rotated_mldsa"),
            (1, "node_primary_mldsa"),
        )
    ]
    for mode in (0, 1):
        runner = FixtureKey(tool, temp, 1, "runner_1_rot_mldsa")
        changed = build(base, *keys, mode, runner=runner)
        if mode == 0:
            missing = build(base, *keys, mode)
            rev = w.canonical(missing.frames[-1])[3][0][2][1][5][-1][2]
            for i, reason in enumerate(
                (
                    f"unsatisfied Required consumer check payroll:rust:compile bound to upstream {rev[1].hex()[:8]}",
                    "unsatisfied Required consumer checks for payroll:main in filtered bundle",
                )
            ):
                require(
                    not pinned(temp, missing, i, denial=reason),
                    "missing Required Receipt",
                )
        for i in [0, 1, 2]:
            require(
                pinned(temp, changed, i),
                "filtered consumer verdict",
            )
        from .content_fixtures import preimage, observation
        from .log_bytes import index
        from copy import deepcopy

        from .disclosure_vectors import views

        disclosures = list(disclosure_cases(changed, controls=False))
        yield from disclosures
        yield from views(changed, opt_in=True)
        pair = w.canonical(changed.frames[-1])[3]
        rows = [encode(e) for e in pair]
        members = {
            (meta[1], key): raw
            for pack, meta in zip(changed.packs, changed.catalog, strict=True)
            for key, raw in index(pack)[1].items()
        }
        baseline = w.canonical(base.frames[8])[3][1][2][1][4]
        bootstrap = next(
            index(p)[1][(*baseline, 13)]
            for p, m in zip(base.packs, base.catalog, strict=True)
            if m[1] == "payroll" and m[4] == 1
        )
        for e in pair:
            r = e[0]
            window = e[2][1]
            policy = members[r, (*window[4], 13)]
            point = observation(window[4][0], preimage(13, policy))
            yield from filtered_attestations(
                tool, temp, changed, keys[2], disclosures, e, policy, point
            )
            root = members[r, (*window[5][0][4], 1)]
            child_digest = w.canonical(root)[3][0][1][1][0]
            child = members[r, (*child_digest, 1)]
            facts = [
                point,
                observation(1, policy),
                observation(1, preimage(1, root)),
                observation(1, preimage(1, child)),
            ]
            # Declaring a Check without adding it to a branch is not
            # a monotone addition. Both policy edits need an old owner.
            require(
                not dict(w.canonical(policy)[7].items)["main"][8], "new branch duty"
            )
            for owners in ([[b"usr_alice", 0]], []):
                yield (
                    302,
                    [encode(e), root, child, bootstrap, policy, owners, facts],
                    [True, True, False, bool(owners)],
                )
            args = [[r.encode(), b"main"], None, policy, [point]]

            def verify(es, full, visible, withheld=1, active=True):
                return (
                    311,
                    [[encode(x) for x in es], *args, withheld, active],
                    [full, visible],
                )

            sibling = r == "acme"
            # Op 311 deliberately supplies no full-view Receipt opening.
            # Op 360 below resolves the actual signed evidence.
            abstract_ok = not sibling or mode == 1
            yield verify(pair, abstract_ok, True)
            yield verify(pair[::-1], abstract_ok, True)
            yield verify(pair, abstract_ok, False, active=False)
            yield verify([e], not sibling, True)
            yield verify([e], not sibling, not sibling, withheld=0)
            diff = deepcopy(pair)
            diff[1][2][0] = incarnation(1, 7010)
            yield verify(diff, not sibling, True)
            yield 311, [rows, *args[:-1], [], 1, True], None
            yield 311, [rows, args[0], bootstrap, *args[2:], 1, True], None
            if sibling:
                if mode == 0:
                    yield from required_case(changed, runner, tool, temp, policy, point)
                    no_row = deepcopy(pair)
                    no_row[0][2][1][7] = []
                    yield verify(no_row, False, False)
                for target in (
                    [["payroll", "other"]],
                    [["nothing", "main"]],
                    [["payroll", "main"]] * 2,
                ):
                    other = deepcopy(pair)
                    other[0][2][1][8] = target
                    yield verify(other, False, False, withheld=2)
                single = deepcopy(e)
                single[2][1][8] = []
                single[2][1][7] = []
                yield verify([single], mode == 1, mode == 1)
                yield verify([single, pair[1]], False, mode == 1)
                single[2][1][7] = [["payroll", "main", digest(b"receipt"), bytes(32)]]
                yield verify([single], mode == 1, True, withheld=0)
                single[2][1][7][0][1] = "other"
                yield verify([single], False, False)
