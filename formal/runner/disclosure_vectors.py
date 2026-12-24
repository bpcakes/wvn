"""S08 typed references for each disclosed slot and every surviving Pack.

This is a structural judgment after authentication, not a permission to
apply a landing. There is no assumption that the first matching .widx row
is the only copy delivered to the recipient.
"""

from copy import deepcopy

from . import core_wire as w
from .content_fixtures import observation, preimage, witnesses
from .log_bytes import index, read_stream
from .log_fixtures import digest, pack, incarnation
from .wire import encode, require


def typed(repo, kind, body):
    """RepoId positions in decoded member records, excluding consumer opt-in."""
    if kind not in (6, 8, 9):
        return True
    outer = w.canonical(body)
    if kind == 6:
        return outer[1] == repo
    payload = w.canonical(outer[0])
    if kind == 9:
        return payload[1] == repo
    _, origin, lease, (arm, value) = payload
    refs = [origin]
    if lease[7] is not None:
        refs.append(lease[7])
    if arm == 0 and w.canonical(value[0])[1] != repo:
        return False
    if arm == 1 and value[5] is not None:
        refs.append(value[5])
    return all(r[0] == repo for r in refs)


def bundle_parts(f, i, repo):
    catalog = {m[0]: raw for m, raw in zip(f.catalog, f.packs, strict=True)}
    media = []
    for page in f.pages[i]:
        for m in w.canonical(page)[2]:
            require(m[1] == repo, "selected inventory")
            media.append((catalog[m[0]], m))
    slots = [
        e
        for *_, rows in read_stream(f.streams[i], len(f.frames))
        for t, e in rows
        if t == 0
    ]
    return slots, media


def mats(repo, media):
    sources, hashes, codec = [], [], []
    policy = {}
    valid = True
    for raw, meta in media:
        calls = []
        header, members = index(raw, codec=calls)
        require(header == meta[2:] and meta[1] == repo, "package source")
        sources.append([encode(meta), raw])
        hashes.extend(witnesses(raw))
        codec.extend(calls)
        for alg, ident, k in members:
            x = members[alg, ident, k]
            obs = observation(alg, preimage(k, x))
            require(obs[-1] == ident, "local member")
            hashes.append(obs)
            valid &= typed(repo, k, x)
            if k == 13:
                policy[alg, ident] = {(d[0], d[1]) for d in w.canonical(x)[9]}
    return [repo.encode(), sources, hashes, codec], policy, valid


def exposed(repo, e, policies):
    if e[0] not in (repo, None) or not w.entry(e):
        return False
    if e[1] != 17:
        return True
    allowed = set()
    wdw = e[2][1]
    for d in wdw[3:5]:
        if d is not None:
            if tuple(d) not in policies:
                return False
            allowed.update(policies[tuple(d)])
    return all((d[0], d[1]) in allowed for d in wdw[7] + wdw[8])


def sample(repo, source, rows, want):
    physical, policies, ok = source
    result = ok and all(exposed(repo, e, policies) for e in rows)
    require(result == want, "typed disclosure verdict")
    return 319, [*physical, [encode(e) for e in rows]], want


def views(f, *, controls=False, opt_in=False):
    for i, r in enumerate(("acme", "payroll", "web"), 1):
        slots, media = bundle_parts(f, i, r)
        source = mats(r, media)
        yield sample(r, source, slots, True)
        if controls:
            foreign = next(
                e
                for frame in f.frames
                for e in w.canonical(frame)[3]
                if e[0] and e[0] != r
            )
            yield sample(r, source, [foreign], False)
        for e in slots:
            if e[1] != 17:
                continue
            if controls:
                yield sample(r, mats(r, []), [e], False)
            for dst, branch in [
                ("payroll", "main"),
                ("payroll", "undeclared"),
                ("web", "main"),
            ]:
                x = deepcopy(e)
                window = x[2][1]
                window[7] = [[dst, branch, window[4], bytes(32)]]
                # Check name consent only. Receipt validity is independent.
                yield sample(
                    r,
                    source,
                    [x],
                    opt_in and r == "acme" and dst == "payroll" and branch == "main",
                )
                y = deepcopy(e)
                y[2][1][8] = [[dst, branch]]
                yield sample(
                    r,
                    source,
                    [y],
                    opt_in and r == "acme" and dst == "payroll" and branch == "main",
                )


def members(f):
    _, media = bundle_parts(f, 1, "acme")
    for n, (raw, _) in enumerate(media):
        for (_, _, kind), body in index(raw)[1].items():
            if kind not in (6, 8, 9):
                continue

            def probes(bs, expected):
                # Signatures here are opaque. The altered field is explicitly
                # re-encoded and indexed at its resulting canonical Digest.
                d = digest(preimage(kind, bs))
                p = pack("acme", incarnation(1, 4001 + n), [(d, kind, bs)])
                src = mats("acme", [p])
                yield 262, src[0], True
                yield sample("acme", src, [], expected)

            yield from probes(body, True)
            outer = w.canonical(body)
            if kind == 6:
                outer[1] = "foreign"
                yield from probes(encode(outer), False)
                continue
            b = w.canonical(outer[0])

            def value(edited):
                return encode([encode(edited), outer[1]])

            if kind == 9:
                b[1] = "foreign"
                yield from probes(value(b), False)
                continue
            x = deepcopy(b)
            x[1][0] = "foreign"
            yield from probes(value(x), False)
            if b[3][0] == 0:
                x = deepcopy(b)
                receipt = w.canonical(x[3][1][0])
                receipt[1] = "foreign"
                x[3][1][0] = encode(receipt)
                yield from probes(value(x), False)
            for slot in (2, 3):
                x = deepcopy(b)
                q = [
                    "foreign",
                    "main",
                    "change",
                    1,
                    b[2][0],
                    b[2][0],
                    "q:test",
                    b[2][4],
                    b[2][3],
                    None,
                    1,
                ]
                if slot == 2:
                    x[2][7] = q
                elif x[3][0] == 1:
                    x[3][1][5] = q
                else:
                    continue
                yield from probes(value(x), False)
