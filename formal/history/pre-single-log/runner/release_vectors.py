"""Two Release offers at independent cursors with one allocation namespace.

Only structural and selector facts are asserted. The caller still owes
actual issuance, coverage, the limit checks and a global allocation proof.
"""
from itertools import product

from . import wave3_vectors as w
from .protocol_vectors import change, pack_key, ULID
from .wire import encode


def proposal(repo, identity, past, index):
    caller = [w.ALICE, w.ALICE, b"A"*16, b"I"*32]
    pins = [[pack_key(repo, p[3], p[2], ULID[:-1]+suffix), repo, *p[2:]]
            for p, suffix in zip(w.PINS, ("1", "2") if index == 0 else ("3", "4"), strict=True)]
    payload = change(change(w.PUBLISH, [0], identity), [10], pins)
    payload[-2] += str(index)
    entry = [12, payload]
    prior = bytes([index+1])*32
    cursor = 5+index
    frame = [1, [1, repo], cursor, prior, 1, 1500, [entry]]
    hint = [cursor, True, [8, caller, w.SIGNER]]
    ledger = [[6, identity]] if past else []
    aux = [["ds", "upstream"], cursor, 1, 1, 1600, False, 0, [hint], prior, ledger, False]
    return [encode(frame), encode(aux)]


def cases():
    identity = w.PUBLISH[0]
    for same, same_repo, used_a, used_b in product((False, True), repeat=4):
        next_id = identity if same else ULID[:-1]+"Q"
        left = proposal("ds", identity, used_a, 0)
        right = proposal("ds" if same_repo else "upstream", next_id, used_b, 1)
        for a, b, first, second in ((left, right, used_a, used_b), (right, left, used_b, used_a)):
            yield 201, [*a, *b], [not first, not second, not same_repo, not same]
