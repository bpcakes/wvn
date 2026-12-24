"""Signed PS-WIRE-LOG-05 MergeConflict histories and matching cold replay."""

from copy import deepcopy

from .core_wire import canonical
from .log_bytes import Signatures
from .log_fixtures import digest
from .queue_exit_vectors import auto
from .retract_histories import TextHistory, branch_evidence, verify
from .wire import encode, require

CLEAN = "EvictToNeedsRepair claims MergeConflict on cleanly mergeable trees"
STALE = "EvictToNeedsRepair conflict_base_rev != current BranchTip"
ADMISSION = "EvictToNeedsRepair on non-queued Change or mismatched qadm_id"


def history(tool, temp, base, mode, lost):
    """Fork the candidate from B, land T, then request eviction against T."""
    b = TextHistory(tool, temp, base)
    path, change = "bands.txt", "chg_candidate"
    old = b.prior
    raw = b.files[path]
    if mode == "chunked":
        # Change only the last region, away from the tip's edit. A
        # line-based merge would be clean if a ChunkManifest were allowed.
        raw = raw.replace(b"back\nback", b"v" * 262145 + b"\nback")
    elif mode in ("clean", "earlier"):
        raw = raw.replace(b"back\nback", b"last\nback")
    else:
        raw = raw.replace(b"left", b"right" if mode == "equal" else b"candidate")
    b.change = change
    pub = b.submit(1321, "candidate", text_snapshot=(b.files, {path: raw}))
    b.vote(*pub[2][1:3], now=1324, suffix="candidate")
    spec = [0, [1, "main", change, pub[2][1], None, None]]
    b.rows.append((1326, [b.client(16, [spec], "join_candidate")]))
    b.append("right", "back", False)

    if mode == "earlier":
        b.erase_files([b.snapshots[0][2:]])
    why = [0, [old if mode == "stale" else b.prior]]
    op = [2, ["main", change, 2 if mode == "admission" else 1, why]]
    evict = auto(b.client(16, [op], "try_evict"))
    ordinal = 9 + len(b.rows)
    b.rows.append((1430 if mode == "earlier" else 1360, [evict]))
    if lost:
        versions = [b.snapshots[0][2:], (pub[2][7][0], digest(raw)), b.snapshots[1][2:]]
        b.erase_files([versions[i] for i in lost])
    signed = b.snapshot()
    require(canonical(signed.frames[ordinal])[3] == [evict], "eviction position")
    return b, signed, ordinal


def cases(tool, temp, base, context, *, probe=True):
    """Hold the eviction prefix fixed while erasing one, two or three versions."""
    stable = None
    signatures = Signatures(tool, temp)
    from .journal_vectors import extend

    for mode, lost, denial in (
        ("overlap", (), None),
        ("overlap", (2,), None),
        ("overlap", (0, 1), None),
        ("overlap", (0, 1, 2), None),
        ("earlier", (), None),
        ("chunked", (), None),
        ("clean", (), CLEAN),
        ("equal", (), CLEAN),
        ("stale", (), STALE),
        ("admission", (), ADMISSION),
    ):
        b, signed, ordinal = history(tool, temp, base, mode, lost)
        if mode == "overlap":
            prefix = signed.frames[:ordinal + 1]
            if stable is None:
                stable = prefix
                for key in (b.writer, b.alice):
                    signatures.enroll(key.kid, key.vk)
            require(prefix == stable, "identical admission and eviction prefix")
        if probe:
            verify(temp, signed, denial)
        if context is None:
            yield mode, lost, denial
            continue
        anchor, frames = extend((*context[:2], signatures), signed)
        evidence = branch_evidence(signed, b.repo, "main")
        require(len(evidence[2][1]) == len(lost) + int(mode == "earlier"),
                "independent erased version count")

        def query(opening, result=None, repo=b"payroll"):
            rows = frames.copy()
            if opening is not None:
                rows[ordinal] = [*frames[ordinal], opening]
            packet = [anchor, rows, repo]
            require(len(encode(packet)) < 4 << 20, "bounded MergeConflict packet")
            return 399, packet, result

        accepted = [True, 1, [1], [], []]
        yield query(evidence, accepted if denial is None else None)
        yield query(evidence, [True, 0, [], [], []] if denial is None else None, b"acme")
        if denial is None:
            yield query(None)
            different = deepcopy(evidence)
            different[-1] = signed.frames[:-1]
            yield query(different)
            omitted = deepcopy(evidence)
            if omitted[2][1]:
                omitted[2][1].pop()
            else:
                omitted[2][0] = []
            yield query(omitted)
