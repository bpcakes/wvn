"""Replay a previously qualified negative control after a legal redaction."""

from . import core_wire as w
from .log_bytes import index
from .log_fixtures import FixtureKey, incarnation, pack, signed_branch, directory
from .wire import encode, require


def history(tool, temp, f):
    repo = "acme"
    alice = FixtureKey(tool, temp, 2, "alice_root")
    writer = FixtureKey(tool, temp, 1, "node_primary_mldsa")
    media = {m[0]: p for m, p in zip(f.catalog, f.packs, strict=True)}
    pub = w.canonical(f.frames[4])[3][0][2]
    neg = w.canonical(f.frames[6])[3][2][2]
    qual = w.canonical(f.frames[7])[3][0][2]
    require(neg[2] == 1 and neg[0] == qual[8], "negative control")
    record = index(media[neg[5][0][0]])[1][(*neg[0], 8)]
    msg = w.canonical(w.canonical(record)[0])
    diag = msg[3][1][11]
    original = pub[7][0]
    body = index(media[original[0]])[1]
    diagnostic = body[(*diag, 3)]
    phrase = qual[10].encode()
    require(phrase in diagnostic, "authorized substring before erasure")
    labels = sorted([[a, b], k] for a, b, k in body)
    ref = [repo, original[0], original[4], original[5], original[3]]
    page, keeper = pack(
        repo, incarnation(1, 88), [directory(original, media[original[0]])]
    )
    keep = [(d, k, body[(*d, k)]) for d, k in labels if d != diag]
    payload, meta = pack(repo, incarnation(1, 87), keep)
    fields = [[diag], [meta, keeper], [ref], 2]
    cmd = [1, 1, "usr_alice", "idem_diag", 1280, 20000, [20, [repo, *fields]]]
    slot = [repo, 20, [*fields, [alice.signed("op-sign", cmd)]]]
    result = signed_branch(
        f,
        8,
        [(1300, [slot])],
        {**media, meta[0]: payload, keeper[0]: page},
        f.requests,
        alice,
        writer,
    )
    for i in [0, 1]:
        stream = result.bundle(i)
        require(
            phrase in stream and diagnostic not in stream,
            "ledger and body are distinct",
        )
    return result, diagnostic, diag, record


def cases(tool, temp, f):
    from .consumer_vectors import pinned
    from .content_fixtures import preimage, observation
    from .archive_vectors import at_redaction

    branch, diagnostic, diag, record = history(tool, temp, f)
    for i in [0, 1]:
        require(pinned(temp, branch, i), "diagnostic history")
    yield from at_redaction(branch)
    row = w.canonical(f.frames[7])[3][0]
    qual = encode(row)
    settle = observation(1, preimage(8, record))
    msg = observation(1, diagnostic)
    for stored in (True, False):
        for body in (diagnostic, None, b"", b"unrelated"):
            for cut in (7, 8):
                for erased in (
                    None,
                    [diag, 6],
                    [diag, 7],
                    [diag, 8],
                    [diag, 9],
                    [diag, w.M - 2],
                    [[1, b"x" * 32], 9],
                ):
                    want = 0
                    if stored and body == diagnostic and erased is None:
                        want = 1
                    if (
                        stored
                        and body is None
                        and erased
                        and erased[0] == diag
                        and cut < erased[1] < w.M - 2
                    ):
                        want = 2
                    yield (
                        316,
                        [
                            qual,
                            record,
                            cut,
                            stored,
                            erased,
                            body,
                            [settle, msg] if body else [settle],
                        ],
                        want,
                    )
    yield 316, [qual, record, 7, True, None, diagnostic, [settle]], 0
    yield 316, [qual, record, 7, True, None, diagnostic, [msg]], None
    # Structural controls change no signed fixture bytes on disk.
    row[2][10] = "absent phrase"
    yield 316, [encode(row), record, 7, True, None, diagnostic, [settle, msg]], 0
    row[2][8] = diag
    yield 316, [encode(row), record, 7, True, [diag, 8], None, [settle]], None
    detached = w.canonical(record)
    msg_body = w.canonical(detached[0])
    msg_body[3][1][11] = None
    detached[0] = encode(msg_body)
    datum = encode(detached)
    sample = observation(1, preimage(8, datum))
    row[2][8] = [1, sample[-1]]
    for x in (None, [diag, 8]):
        yield 316, [encode(row), datum, 7, True, x, None, [sample]], 0
