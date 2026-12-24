"""Signed PS-CORE-03 clock cases and independent command verification.

Operation 341 tests the writer, clock, prefix and command quorum. Individual
domain actions (including session or job authorization) have their own tests.
"""

from copy import deepcopy
import json
import os
import subprocess
import sys

from . import core_wire as w
from .log_bytes import Signatures, declared_seeds, header_root, slots_for_history
from .log_fixtures import FixtureKey, components, digest, merkle, named, pinned_env
from .wire import encode, require


def tip(raw):
    return named("jframe", w.canonical(raw)[0])


def long_jump(frames):
    if len(frames) < 2:
        return False
    a, b = (w.canonical(w.canonical(f)[0])[5] for f in frames[-2:])
    return b - a > 43200000


def automatic(e):
    _, tag, body = e
    if tag in (1, 13, 14):
        return True
    if tag == 9:
        return not body[5]
    if tag in (10, 16):
        return body[-1][0] == 2
    if tag == 17:
        return body[6][0] == 2
    if tag == 18:
        return body[0] == 1
    return tag == 21 and body[0] == "sys.packs" and body[7] is None


def ordinary(entries, prior, now, long, admin, advance):
    """Cold clock only. The caller has already checked any non-empty quorum."""
    if prior is None:
        return 0 <= now < 2**63 - 1 - 100000000
    if (
        not 0 <= prior <= now < 2**63 - 1 - 100000000
        or prior + 10000 >= 2**63 - 1 - 100000000
    ):
        return False
    step = now - prior
    if advance:
        return len(entries) == 1 and entries[0][1] == 9 and bool(entries[0][2][5])
    return (
        step <= 86400000
        and (step <= 3600000 or not all(map(automatic, entries)))
        and (step <= 43200000 or not long or admin)
    )


def published(fixture, uses):
    from .log_interop import hash_inputs

    by_body = {r[3]: r for tag, r in uses if tag == 14}
    prev = None
    tips = []
    for i, (current, src, hashes) in enumerate(hash_inputs(fixture.frames)):
        raw = w.canonical(src[1])[0]
        _, _, _, epoch, who, clock, *_ = w.canonical(raw)
        key, vk, _, _, pub, u = by_body[raw]
        if i:
            _, _, _, prior, _, time, *_ = w.canonical(
                w.canonical(fixture.frames[i - 1])[0]
            )
            cursor = [i, prior, time, tips[-1], long_jump(fixture.frames[:i])]
        else:
            cursor = [0, 0, 0, None, False]
        args = [
            src,
            tips[0] if tips else current,
            prev,
            [[who.encode(), key, vk]] if i else [],
            [*hashes, pub],
            [u],
            cursor,
            [[], []],
            [],
            list(tips),
        ]
        yield 341, args, [i + 1, epoch, clock, long_jump(fixture.frames[: i + 1])]
        tips.append(current)
        prev = who.encode()


def probe_store(temp, frames):
    """Run the pinned independent executable on an isolated public fixture."""
    from . import VECTORS
    from .interop import TIPS

    store = temp / "sample" / "store"
    journal = store / "journal"
    require(tip(frames[15])[1].hex() == TIPS["published"], "clock fork")
    files = []
    try:
        for i, payload in enumerate(frames[16:], 16):
            path = journal / f"{i}.cbor"
            with path.open("xb") as f:
                f.write(payload)
            files.append(path)
        res = subprocess.run(
            [
                os.environ.get("WVN_GENERATOR_PYTHON", sys.executable),
                "-I",
                "-B",
                str(temp / VECTORS.name),
                "--verify-store",
                str(store),
                "--trust-genesis",
                tip(frames[0])[1].hex(),
                "--expect-tip",
                tip(frames[-1])[1].hex(),
            ],
            cwd=temp,
            env=pinned_env(temp),
            capture_output=True,
            timeout=120,
            text=True,
        )
        if res.returncode:
            return (res.stderr.rstrip().splitlines() or [f"exit {res.returncode}"])[-1]
        expect = {
            "ok": True,
            "journal_len": len(frames),
            "tip": tip(frames[-1])[1].hex(),
        }
        require(json.loads(res.stdout) == expect, "signed clock probe")
        return "accepted"
    finally:
        for path in files:
            path.unlink()


def signed(fixture, tool, temp, *, probe=False):
    """One exact extension. Additional alternatives exercise the vote cut in isolation."""
    history = list(fixture.frames)
    seeds = declared_seeds(list(slots_for_history(history)), None)
    alice = FixtureKey(tool, temp, 2, "alice_root")
    bob = FixtureKey(tool, temp, 1, "bob_rotated_mldsa")
    writer = FixtureKey(tool, temp, 1, "node_standby_mldsa")
    names = ["usr_alice", "usr_bob"]
    people = [alice, bob]
    crypto = Signatures(tool, temp)
    for k in [writer, *people]:
        crypto.enroll(k.kid, k.vk)
    node, repo = "node_standby", "acme"

    def sign(k, domain, obj):
        z = k.signed(domain, obj)
        crypto.verify(domain, *z)
        return z, crypto.observed[-1][1]

    def make_frame(prior, t, es):
        n = len(prior)
        root = merkle(components(seeds, n, es))
        head = [1, n, tip(prior[-1]), 2, node, t, len(es), root]
        env, witness = sign(writer, "jframe-sig", head)
        return encode([*env, es]), witness

    def build(prior, t, es, commands=(), admins=(True, False), revoked=(False, False)):
        raw, writer_obs = make_frame(prior, t, es)
        h, _, _, slots = next(slots_for_history([raw]))
        old = w.canonical(w.canonical(prior[-1])[0])
        n = len(prior)
        cursor = [n, old[3], old[5], tip(prior[-1]), long_jump(prior)]
        observations = []

        def record(label, data):
            d = named(label, data)
            observations.append([1, b"wvn-" + label.encode() + b"-v1\0" + data, d[1]])
            return d

        require(
            header_root(slots, seeds, n, hash_value=record) == w.canonical(h)[7],
            "clock root",
        )
        record("jframe", h)
        keys = [[node.encode(), writer.kid, encode(writer.vk)]]
        reg = [
            [
                [[0, p.encode()], [k.kid], deny, admin]
                for p, k, admin, deny in zip(
                    names, people, admins, revoked, strict=True
                )
            ],
            [k.kid for k in people],
        ]
        signers = [
            [encode(k.vk), [p.encode(), k.kid, True, admin, [], [], 0]]
            for p, k, admin in zip(names, people, admins, strict=True)
        ]
        sigs = []
        for use in (writer_obs, *commands):
            observations.append(use[4])
            sigs.append(use[5])
        src = [1, raw, [[k.encode(), v] for k, v in sorted(seeds.items())]]
        return [
            src,
            tip(prior[0]),
            node.encode(),
            keys,
            observations,
            sigs,
            cursor,
            reg,
            signers,
            [tip(f) for f in prior],
        ]

    def result(args, want):
        _, _, _, ep, _, now, *_ = w.canonical(w.canonical(args[0][1])[0])
        n, _, then, _, _ = args[6]
        return 341, args, [n + 1, ep, now, now - then > 43200000] if want else None

    def vote(i, target, ep=2, expires=None, seq=0):
        return sign(
            people[i],
            "op-sign",
            [
                1,
                ep,
                names[i],
                f"clock_{i}_{seq}",
                12000,
                target + 1000 if expires is None else expires,
                [9, [target, "planned downtime"]],
            ],
        )

    def checkpoint(prior, t, vs, **kw):
        proof = [
            len(prior),
            tip(prior[-1]),
            digest(b"compressed"),
            digest(b"plain"),
            12000,
            [z[0] for z in vs],
        ]
        return build(prior, t, [[None, 9, proof]], [z[1] for z in vs], **kw)

    for step in (0, 3600000, 3600001, 43200000, 86400000, 86400001):
        yield result(checkpoint(history, 12000 + step, []), step <= 3600000)

    target = 12000 + 3 * 86400000
    a = vote(0, target)
    b = vote(1, target)
    pair = (True, True)
    accepted = checkpoint(history, target, [a])
    yield result(accepted, True)
    yield result(checkpoint(history, target, [a, b], admins=pair), True)
    yield result(checkpoint(history, target, [a], admins=pair), False)
    yield result(
        checkpoint(history, target, [a, vote(0, target, seq=1)], admins=pair), False
    )
    yield result(checkpoint(history, target, [b]), False)
    yield result(
        checkpoint(history, target, [a], admins=pair, revoked=(True, False)), False
    )
    yield result(
        checkpoint(history, target, [a], admins=pair, revoked=(False, True)), True
    )
    for other in (
        vote(0, target, ep=1),
        vote(0, target + 1),
        vote(0, target, expires=target),
    ):
        yield result(checkpoint(history, target, [other]), False)
    for pos in (0, 1):
        changed = deepcopy(accepted)
        changed[5][pos][-1] = False
        yield result(changed, False)
    for pos in (0, -1):
        changed = deepcopy(accepted)
        changed[9][pos] = digest(b"wrong prefix")
        # Only the preceding tip and covered ordinal are opened by the clock.
        yield result(changed, pos == 0)
    proof = w.canonical(accepted[0][1])[3][0]
    for i, v in ((0, len(history) + 1), (1, tip(history[-2]))):
        changed = deepcopy(proof)
        changed[2][i] = v
        yield result(build(history, target, [changed], [a[1]]), False)

    # A legitimate small client action after a long, authorized advance.
    # The next client action can step by exactly 12 hours, never by 12 hours + 1.
    name = "clock/test"
    idem = "clock_seq"
    req = named("req", encode([1, repo, 0, name, idem]))
    call = [names[0], names[0], idem, req]
    (_, k, sig), _ = sign(alice, "caller-auth", [1, repo, 19, *call])
    issue = [repo, 19, [0, [name, 1, *call, [0, [k, sig]]]]]
    prefix = [*history, accepted[0][1]]
    for delta in (1, 43200000, 43200001, 86400000, 86400001):
        args = build(prefix, target + delta, [issue])
        yield result(args, delta <= 43200000)
        if probe and delta in (43200000, 43200001):
            verdict = probe_store(temp, [*prefix, args[0][1]])
            require(
                (
                    verdict == "accepted"
                    if delta == 43200000
                    else "ERR_CONSECUTIVE_CLOCK_JUMP" in verdict
                ),
                f"pinned clock result at +{delta} ms changed ({verdict})",
            )
    for gap in (43200000, 43200001, 86400000, 86400001):
        yield result(build(history, 12000 + gap, [issue]), gap <= 86400000)
    # A GlobalAdmin-signed SetAccessGrant counts even though some tag 7
    # commands can also be issued by a Repository administrator.
    t = target + 43200001
    access = [0, [True, repo, "usr_bob", 3]]
    cmd, proof = sign(
        alice,
        "op-sign",
        [1, 2, "usr_alice", "set_reviewer", target, t + 1, [7, access]],
    )
    control = [repo, 7, [cmd]]
    yield result(build(prefix, t, [control], [proof]), True)
    yield result(build(prefix, t, [control]), False)
    yield result(build(prefix, t, [control], [proof], admins=(False, True)), False)
    first_step = build(history, 12000 + 43200001, [issue])
    alternate = [*history, first_step[0][1]]
    short_t = 12000 + 2 * 43200001
    alt_cmd, actual = sign(
        alice,
        "op-sign",
        [1, 2, "usr_alice", "set_reviewer", 12000, short_t + 1, [7, access]],
    )
    second_step = build(alternate, short_t, [[repo, 7, [alt_cmd]]], [actual])
    yield result(second_step, True)
    if probe:
        verdict = probe_store(temp, [*alternate, second_step[0][1]])
        require(
            verdict == "accepted",
            f"tag 7 clock result changed ({verdict})",
        )


def projected(fixture, *, controls=False):
    """Previous interval and current interval, including fully withheld slots.

    Inputs have separately verified commitments and votes. Open the
    projected entry shape again when determining the autonomous limit.
    """
    from .core_vectors import entries, D

    actions = list(slots_for_history(fixture.frames))
    seeds = declared_seeds(actions, None)
    history = {None: (0, False, False), **{r: (0, False, False) for r in seeds}}
    visible = set()
    for i, (header, _, _, raw) in enumerate(actions):
        now = w.canonical(header)[5]
        es = [e for _, e in raw]
        visible.update(e[0] for e in es if e[1] == 2)
        tags = components(seeds, i, es)
        for repo, (prev, long, hidden) in history.items():
            slots = [
                [0, e] if e[0] in (None, repo) or repo is None else [1, d]
                for e, d in zip(es, tags, strict=True)
            ]
            mask = any(tag for tag, _ in slots)
            jumped = bool(i and now - prev > 43200000)
            # All control votes in these fixtures are from the enrolled
            # genesis administrator. This input is not a signature check.
            admin = any(tag == 0 and (2 <= e[1] <= 8 or e[1] == 20) for tag, e in slots)
            if repo is None or repo in visible:
                yield (
                    367,
                    [i, prev, long, hidden, now, admin, encode(slots)],
                    [i + 1, now, jumped, mask],
                )
            history[repo] = now, jumped, mask
    if not controls:
        return

    def trial(slots, ok, dt=43200001, *, last=True, was=False, admin=False, prev=100):
        new = prev + dt
        return (
            367,
            [5, prev, last, was, new, admin, encode(slots)],
            ([6, new, dt > 43200000, any(s[0] for s in slots)] if ok else None),
        )

    all_entries = list(entries())
    stub = [1, [D, D]]
    checkpoint = next(e for e in all_entries if e[1] == 9 and not e[2][5])
    voted = next(e for e in all_entries if e[1] == 9 and e[2][5])
    signed = next(e for e in all_entries if e[1] == 7)

    client = next(e for e in all_entries if e[1] == 19)
    for was in (False, True):
        for hidden in (False, True):
            for long in (False, True):
                for dt in (0, 3600000, 3600001, 43200000, 43200001, 86400000, 86400001):
                    for e in (client, signed, checkpoint):
                        for admin in (False, True) if e == signed else (False,):
                            slots = [[0, e]] + ([stub] if hidden else [])
                            valid = (
                                dt <= 86400000
                                and (hidden or e != checkpoint or dt <= 3600000)
                                and (
                                    not long or was or hidden or dt <= 43200000 or admin
                                )
                            )
                            yield trial(
                                slots, valid, dt, last=long, was=was, admin=admin
                            )
    for e in all_entries:
        if e[1] in (10, 16, 17):
            e = deepcopy(e)
            if e[1] == 16 and e[2][0][0] == 1:
                continue
            e[2][-1] = [2, []]
        if automatic(e):
            yield trial([[0, e]], True, 3600000)
            yield trial([[0, e]], False, 3600001)
    for dt in (-1, 0, 1, 86400000, 86400001):
        yield trial([stub], 0 <= dt <= 86400000, dt)
    for was in (True, False):
        yield trial([[0, voted]], True, 86400001, was=was, admin=True)
        yield trial([[0, voted]], False, 86400001, was=was)
        yield trial([[0, voted], stub], False, 86400001, was=was, admin=True)
    yield trial([], False)
    yield trial([stub] * 65, False)
    yield trial([[0, client]], False, admin=True)
    yield trial([[0, client]], False, 0, prev=w.M - 100010000)
    yield trial([[0, client]], True, 0, prev=w.M - 100010001)
