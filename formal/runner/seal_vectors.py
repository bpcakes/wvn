"""Bundle seals over exact, ordered inventories. All positive signatures
are verified by the primitive before being presented to the Lean oracle.
Role changes below test the cut resolver interface independently.
"""

from copy import deepcopy
from .protocol_vectors import DOMAINS
from . import core_wire as w
from .content_fixtures import observation
from .log_bytes import Signatures
from .log_fixtures import named, FixtureKey
from .wire import encode, require


def seal(envelope, pages, use):
    payload, kid, sig = w.canonical(envelope)
    index, (d, vk, signed, b, key_obs, primitive) = use
    require(
        index == DOMAINS.index("bundle")
        and [d, signed, b] == [kid, encode(sig), payload],
        "bundle primitive observed",
    )
    m = w.canonical(payload)
    scope = m[2].encode() if m[2] is not None else None
    signer = [b"usr_alice", kid, True, True, [], [], 0]
    facts = [key_obs] + [
        observation(d[0], b"wvn-bundle-page-v1\0" + p)
        for d, p in zip(m[-1], pages, strict=True)
    ]
    return [scope, m[4], m[5], signer, vk, envelope, pages, facts, primitive]


def expected(args):
    m = w.canonical(w.canonical(args[5])[0])
    return [len(args[6]), *m[6:9]]


def signed(f, auth):
    samples = [u for u in auth.crypto.observed if u[0] == DOMAINS.index("bundle")]
    for envelope, pages, use in zip(f.manifests, f.pages, samples, strict=True):
        args = seal(envelope, pages, use)
        yield 320, args, expected(args)
        for i in range(13):
            changed = deepcopy(args)
            s = changed[3]
            valid = False
            if i == 0:
                changed[0] = None if args[0] else b"acme"
            elif i == 1:
                changed[1] += 1
            elif i == 2:
                changed[2] = [1, b"0" * 32]
            elif i == 3:
                s[2] = False
            elif i == 4:
                s[6] = 2
            elif i == 5:
                s[3] = False
                s[4] = [changed[0] or b"acme"]
                valid = changed[0] is not None
            elif i == 6:
                s[3] = False
                s[4] = [b"elsewhere"]
            elif i == 7:
                changed[6] = []
            elif i == 8:
                changed[7].pop()
            elif i == 9:
                changed[7].pop(0)
            elif i == 10:
                changed[8][-1] = False
            elif i == 11:
                changed[5] += b"\x00"
            elif i == 12:
                changed[6] = pages + pages
            yield 320, changed, expected(args) if valid else None


def mutations(tool, temp, f):
    signer = FixtureKey(tool, temp, 1, "bundle_admin")
    crypt = Signatures(tool, temp)
    crypt.enroll(signer.kid, signer.vk)
    original = w.canonical(w.canonical(f.manifests[1])[0])
    live = w.canonical(f.pages[1][0])
    other = w.canonical(f.pages[2][0])

    def fresh(tiles, accept, *, totals=None, alg=1):
        m = original.copy()
        m[6:9] = totals or [sum(len(p[i]) for p in tiles) for i in (2, 3, 4)]
        pages = [encode(x) for x in tiles]
        m[9] = [named("bundle-page", p, alg) for p in pages]
        outer = signer.signed("bundle", m)
        crypt.verify("bundle", *outer)
        args = seal(encode(outer), pages, crypt.observed[-1])
        return 320, args, expected(args) if accept else None

    first = [1, 0, live[2][:3], [], live[4]]
    second = [1, 1, live[2][3:], live[3], []]
    for a in range(1, 4):
        yield fresh([live], True, alg=a)
        # Valid signatures and totals do not excuse an early split.
        case = fresh([first, second], False, alg=a)
        yield case
        wrong = deepcopy(case[1])
        wrong[6].reverse()
        yield 320, wrong, None
    for where in range(3):
        totals = original[6:9]
        totals[where] += 1
        yield fresh([first, second], False, totals=totals)
    for i in (0, 2):
        yield fresh([first, [1, i, *second[2:]]], False)
    yield fresh([second, first], False)
    for column in (2, 3, 4):
        x = [1, 1, [], [], []]
        x[column] = [live[column][0]]
        yield fresh([live, x], False)
        x = deepcopy(live)
        x[column][0][int(column == 2)] = "payroll"
        yield fresh([x], False)
    other_member = other[2][0]
    x = deepcopy(live)
    x[2].append(other_member)
    yield fresh([x], False)
    for key in ((2, 0), (4, 1)):
        x = deepcopy(live)
        x[key[0]][0][key[1]] = x[key[0]][0][key[1]].replace("/acme/", "/payroll/")
        yield fresh([x], False)
    x = deepcopy(live)
    x[3][0][2] = original[4]
    yield fresh([x], False)
    # Different physical addresses still cannot share an incarnation.
    for col, pos in ((2, 0), (4, 1)):
        x = deepcopy(live)
        key = x[col][0][pos]
        x[col][0][pos] = key[:-33] + x[2][1][0][-33:-7] + key[-7:]
        yield fresh([x], False)
