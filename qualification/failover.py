#!/usr/bin/env python3
"""Exercise the local M1 writer against the independent v0.34 signed sample."""

import argparse
import json
import os
import select
import shutil
import sqlite3
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

from interop import GENESIS, PYTHON, ROOT, TIP, frame, invoke, ref, require


def response(proc, reject=None):
    readable, _, _ = select.select([proc.stdout], [], [], 30)
    require(readable, "timed out waiting for wvnd")
    line = proc.stdout.readline().strip()
    if not line:
        raise AssertionError(f"wvnd exited: {proc.stderr.read()}")
    if reject is not None:
        require(line.startswith("ERR ") and reject in line, (reject, line))
        return
    require(line.startswith("OK "), line)
    return dict(word.split("=", 1) for word in line.split()[1:])


def send(proc, text, reject=None):
    proc.stdin.write(text + "\n")
    proc.stdin.flush()
    return response(proc, reject)


@contextmanager
def writer(work, args, store, node, *extra):
    argv = [
        args.wvnd,
        "--node",
        node,
        "--signing-key",
        work / f"{node}_mldsa_1.pem",
        "--store",
        store,
        "--trust-genesis",
        GENESIS,
        *extra,
    ]
    start = time.perf_counter()
    with subprocess.Popen(
        argv,
        env={**os.environ, "TMPDIR": str(work)},
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    ) as proc:
        try:
            first = response(proc)
            yield proc, first, time.perf_counter() - start
        finally:
            if proc.poll() is None:
                proc.stdin.close()
                try:
                    code = proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    raise
                require(code == 0, proc.stderr.read())


def check_readers(args, store, result):
    anchors = ["--trust-genesis", GENESIS, "--expect-tip", result["tip"]]
    for cmd in (
        [args.wvn, "verify-store", store, *anchors, "--json"],
        [*PYTHON, "--verify-store", store, *anchors],
    ):
        report = json.loads(subprocess.check_output(cmd))
        require(
            report["tip"] == result["tip"] and report["journal_len"] == int(result["journal_len"]),
            "standalone verifier and writer disagree",
        )


def check_bootstrap(work, args, sample):
    store = work / "boot"
    store.mkdir()
    entries = frame(sample, 1)[3]
    payload = work / "enroll.cbor"
    payload.write_bytes(ref.cbor_encode(entries))
    cmd = entries[0][2][0][0]
    _, _, actor, idem, *_ = ref.cbor_decode(cmd)
    digest = ref.domain_digest(b"wvn-req-v1\x00", cmd)[1].hex()
    with writer(work, args, store, "node_primary", "--bootstrap", sample / "journal/0.cbor") as (
        proc,
        first,
        _,
    ):
        require(first["tip"] == GENESIS and first["journal_len"] == "1", first)
        # The operator commands are issued ten milliseconds after genesis.
        time.sleep(0.02)
        committed = send(proc, f"append {payload}")
        require(committed["journal_len"] == "2", committed)
        proc.kill()  # abrupt exit immediately after the WAL acknowledgement
        proc.wait(timeout=10)
    with writer(work, args, store, "node_primary", "--rebuild-view") as (proc, first, _):
        require(first["tip"] == committed["tip"] and first["restored_len"] == "0", first)
        replay = send(proc, f"retry acme {actor} {idem} {digest}")
        require(replay["ordinal"] == "1" and replay["slot"] == "0", replay)
        send(proc, f"retry acme {actor} {idem} {GENESIS}", "IDEMPOTENCY_KEY_CONFLICT")
        require(send(proc, "cut 1") == first, "replay modified the journal")
    check_readers(args, store, first)
    print(
        "PASS signed genesis, operator batch, crash after ACK, retry result and conflict",
        flush=True,
    )


def original_pack(store):
    # Rebuild the public test fixture before the redaction. Its exact physical
    # bytes, address, WIDX and catalog metadata must match the signed upload.
    old = frame(store, 4)[3][0][2][7][0]
    new = frame(store, 14)[3][0][2][1][0]
    raw = (store / new[0]).read_bytes()
    data = ref.parse_and_verify_pack(raw, new)
    members = []
    for i, ((digest, kind), body) in enumerate(sorted(data.items())):
        offset = struct.unpack_from("<Q", raw, new[8] + 1024 + new[7] * 32 + 17 * i)[0]
        flags = raw[offset + 1]
        dictionary = [1, raw[offset + 3 : offset + 35]] if flags == 3 else None
        members.append(([1, digest], kind, body, flags, dictionary))
    erased = ref.make_salted_bytes(b"trace_secret_1", b"ACCIDENTAL_SECRET_TRACE_PAYLOAD\n")
    members.append((ref.digest_obj(erased), 3, erased))
    packed, _, meta = ref.build_pack("acme", 2, ref.encode_pack_ulid(1, 1), members)
    require(meta == old, "pre-redaction fixture drift")
    return old[0], packed


def seed_disposable_data(store):
    checkpoint = store / "checkpoints"
    cache = store / "cache"
    encoded = cache.joinpath(
        *ref.encode_nibble_segment("acme"), *ref.encode_nibble_segment("render")
    )
    purge = [
        checkpoint / "1.db.zst",
        checkpoint / "14.db.zst",
        cache / "acme/preview/old",
        encoded / "thumb",
    ]
    retain = [
        checkpoint / "15.db.zst",
        cache / "payroll/preview/old",
        cache.joinpath(*ref.encode_nibble_segment("web"), "thumb"),
    ]
    for file in purge + retain:
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(b"old" if file in purge else b"retained")
    return purge, retain


def check_purge_scope(purge, retain):
    for file in purge:
        require(not file.exists(), f"purge left {file}")
    for file in retain:
        require(file.read_bytes() == b"retained", f"purge changed {file}")


def check_purge(work, args, sample):
    key, packed = original_pack(sample)
    store = shutil.copytree(sample, work / "interrupted")
    retired = store / key
    retired.write_bytes(packed)
    purge, retain = seed_disposable_data(store)
    invoke(
        [args.wvn, "verify-store", store, "--trust-genesis", GENESIS], "ERR_UNPURGED_REDACTED_PACK"
    )
    with writer(work, args, store, "node_standby") as (_, cut, _):
        require(cut["tip"] == TIP and not retired.exists(), "recovery failed to purge")
    check_purge_scope(purge, retain)
    receipts = list((store / "authority").rglob("*.done.cbor"))
    targets = []
    for done in receipts:
        version, target, attempt, outcome, _ = ref.cbor_decode(done.read_bytes())
        require(version == 1 and outcome == 0, "missing Deleted outcome")
        intent = done.with_name(attempt + ".intent.cbor")
        require(ref.cbor_decode(intent.read_bytes())[:3] == [1, target, attempt], "invalid intent")
        targets.append(target)
        done.unlink()  # crash window after deletion, before durable completion
    require(sorted(t[0] for t in targets) == [0, 1, 1, 2, 2], targets)
    require([1, [14, "checkpoints/14.db.zst"]] in targets, "missing boundary checkpoint")
    require(
        [2, ["acme", "render/thumb", "cache/acme/render/thumb"]] in targets,
        "incorrect cache mapping",
    )
    with writer(work, args, store, "node_standby") as (_, cut, _):
        for done in receipts:
            require(ref.cbor_decode(done.read_bytes())[3] == 1, "missing ConfirmedNotFound outcome")
        check_purge_scope(purge, retain)
    invoke(
        [args.wvn, "verify-store", store, "--trust-genesis", GENESIS, "--expect-tip", TIP, "--json"]
    )

    store = shutil.copytree(sample, work / "before")
    (store / key).write_bytes(packed)
    purge, retain = seed_disposable_data(store)
    redaction = work / "redact.cbor"
    redaction.write_bytes(ref.cbor_encode(frame(store, 14)[3]))
    for i in (14, 15):
        (store / "journal" / f"{i}.cbor").unlink()
    with writer(work, args, store, "node_primary") as (proc, first, _):
        require(first["journal_len"] == "14", first)
        require(all(p.exists() for p in purge), "purge started before signed redaction")
        time.sleep(0.06)  # reach the signed vote's issuance time
        cut = send(proc, f"append {redaction}")
        require(
            cut["journal_len"] == "15" and not (store / key).exists(),
            "purge acknowledged too early",
        )
        check_purge_scope(purge, retain)
    check_readers(args, store, cut)
    print("PASS signed RedactContent, pack/cache/checkpoint purge, scoped recovery", flush=True)


def check_image(work, store):
    from compression import zstd

    path = store / "checkpoints/16.db.zst"
    db = work / "snapshot.db"
    db.write_bytes(zstd.decompress(path.read_bytes()))
    with sqlite3.connect(db) as connection:
        count, tip = connection.execute("SELECT applied_log_len, tip FROM cursor").fetchone()
        require((count, tip.hex()) == (16, TIP), "snapshot cut")
        require(
            connection.execute("SELECT count(*) FROM frames").fetchone() == (16,), "snapshot rows"
        )
        require(
            connection.execute("SELECT count(*) FROM packs").fetchone() == (10,), "snapshot packs"
        )
        require(
            connection.execute("SELECT count(*) FROM redacted").fetchone() == (1,), "snapshot purge"
        )
    return path


def check_handover(work, args, sample):
    store = shutil.copytree(sample, work / "active")
    timings = []
    with writer(work, args, store, "node_standby", "--expect-tip", TIP) as (active, initial, _):
        require(initial["restored_len"] == "0", initial)
        send(active, "cut 16", "ERR_MIN_ORDINAL_UNAVAILABLE")
        require(send(active, "read 15") == initial, "ordinary read")
        published = send(active, "checkpoint")
        require(published["journal_len"] == "17", published)
        path = check_image(work, store)
        base = shutil.copytree(store, work / "ready")
        args_claim = ["--expect-tip", published["tip"], "--claim", "M1-handover"]
        with writer(work, args, store, "node_primary", *args_claim) as (next_writer, cut, elapsed):
            timings.append(elapsed)
            require(
                (cut["journal_len"], cut["epoch"], cut["restored_len"]) == ("18", "3", "16"), cut
            )
            require(int(cut["clock_ms"]) - int(published["clock_ms"]) == 10000, "takeover step")
            require(send(next_writer, "cut 17") == cut, "fresh read lost a committed frame")
            if active.poll() is None:
                active.stdin.write("cut\n")
                active.stdin.flush()
            require(
                active.wait(timeout=8) != 0 and "ERR_WRITER_FENCED" in active.stderr.read(),
                "former writer still served an immediate read",
            )
            clock = int(cut["clock_ms"])
            admin = ref.PqcKeypair(2, b"alice_root", work)
            bob = ref.PqcKeypair(2, b"bob_initial_slh", work)
            payload = ref.cbor_encode(
                [
                    1,
                    3,
                    "usr_alice",
                    "end_old_key",
                    clock,
                    clock + 240000,
                    [8, [[0, bob.key_id], "retired"]],
                ]
            )
            signed = [payload, admin.key_id, admin.sign(b"wvn-op-sign-v1\x00", payload, work)]
            revoke = work / "revoke.cbor"
            revoke.write_bytes(ref.cbor_encode([[None, 8, [signed]]]))
            send(next_writer, f"append {revoke}", "ERR_TAKEOVER_DRAIN")
            require(send(next_writer, "cut") == cut, "rejected revocation advanced the log")
            after = time.perf_counter() + 11.01
            for i in range(1, args.runs):
                with tempfile.TemporaryDirectory(dir=work) as td:
                    fresh = shutil.copytree(base, Path(td) / "store")
                    with writer(work, args, fresh, "node_primary", *args_claim) as (
                        _,
                        repeated,
                        duration,
                    ):
                        require(repeated == cut, "handover changed a signed header")
                        timings.append(duration)
            time.sleep(max(0, after - time.perf_counter()))
            final = send(next_writer, f"append {revoke}")
            require(final["journal_len"] == "19", final)
            digest = ref.domain_digest(b"wvn-req-v1\x00", payload)[1].hex()
            retry = f"retry @global usr_alice end_old_key {digest}"
            require(send(next_writer, retry)["ordinal"] == "18", "lost revocation result")
    print(
        "Handover seconds including process startup and first ReadCut",
        " ".join(f"{n:.3f}" for n in timings),
        flush=True,
    )
    check_readers(args, store, final)
    with writer(work, args, store, "node_primary", "--rebuild-view") as (proc, rebuilt, _):
        require(rebuilt == dict(final, restored_len="0"), "from-zero fold diverged")
        send(proc, retry, "ERR_TAKEOVER_DRAIN")
        send(proc, retry.replace("@global", "-"), "request not committed")
        original = frame(store, 1)[3][0][2][0][0]
        _, _, actor, idem, *_ = ref.cbor_decode(original)
        digest = ref.domain_digest(b"wvn-req-v1\x00", original)[1].hex()
        replay = send(proc, f"retry acme {actor} {idem} {digest}")
        require(replay["ordinal"] == "1", "ordinary retry blocked by drain")
    bundle = work / "after-handover.wvnbndl"
    anchors = ["--trust-genesis", GENESIS, "--expect-tip", final["tip"]]
    expected = int(final["journal_len"]), final["tip"]
    invoke(
        [
            args.wvn,
            "bundle",
            "export",
            store,
            "--output",
            bundle,
            "--repo",
            "payroll",
            "--signing-key",
            admin.sk_pem,
            *anchors,
            "--json",
        ],
        expected=expected,
    )
    report = invoke([args.wvn, "bundle", "verify", bundle, *anchors, "--json"], expected=expected)
    require(report["filter_repo"] == "payroll", "post-handover projection has wrong scope")
    invoke([*PYTHON, "--verify-bundle", bundle, *anchors], expected=expected)
    print(
        "PASS takeover retry guard and both readers on the Rust writer's filtered log", flush=True
    )
    path.write_bytes(b"corrupt")
    with writer(work, args, store, "node_primary") as (_, recovered, _):
        require(recovered == rebuilt, "corrupt checkpoint changed the cut")
    path.unlink()
    with writer(work, args, store, "node_primary") as (_, recovered, _):
        require(recovered == rebuilt, "lost checkpoint changed the cut")
    require(max(timings) < 2.0, f"checkpoint handover exceeded 2 s: {timings}")
    print("PASS RPO=0, read fence, takeover drain, missing/corrupt snapshot fallback", flush=True)


def check_longer_history(work, args, sample):
    """Time verified startup with a one-frame tail and a longer fallback tail."""
    size = args.history_length
    latest, older = size - 1, max(16, size - 64)
    store = shutil.copytree(sample, work / "extended")
    images = store / "checkpoints"
    with writer(work, args, store, "node_standby", "--expect-tip", TIP) as (proc, cut, _):
        for ordinal in range(16, size):
            cut = send(proc, "checkpoint")
            require(int(cut["journal_len"]) == ordinal + 1, "missing checkpoint publication")
            # Keep two images in this private fixture and retain the whole signed log.
            if ordinal not in (latest, older):
                (images / f"{ordinal}.db.zst").unlink()
    print(f"Prepared {size} signed frames, checkpoint lengths {latest} and {older}", flush=True)

    def takeover(source, expected):
        with writer(
            work,
            args,
            source,
            "node_primary",
            "--expect-tip",
            cut["tip"],
            "--claim",
            "M1-long-history",
        ) as (proc, result, duration):
            require(result["restored_len"] == str(expected), "wrong snapshot selected")
            require(result["epoch"] == "3" and int(result["journal_len"]) == size + 1, result)
            require(send(proc, f"cut {size}") == result, "handover lost an acknowledged frame")
            print(
                f"Restored {expected} frames, folded {size - expected}, first ReadCut {duration:.3f} s",
                flush=True,
            )
            require(duration < 2, f"extended checkpoint handover exceeded 2 s: {duration}")
            return result

    copy = shutil.copytree(store, work / "latest")
    first = takeover(copy, latest)
    (images / f"{latest}.db.zst").unlink()
    fallback = takeover(store, older)
    require(fallback == dict(first, restored_len=str(older)), "checkpoint fallback diverged")
    with writer(
        work, args, store, "node_primary", "--rebuild-view", "--expect-tip", first["tip"]
    ) as (_, rebuilt, _):
        require(rebuilt == dict(first, restored_len="0"), "from-zero extended history diverged")
    print("PASS longer checkpoint history, fallback and verified rebuild", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wvnd", type=Path, default=ROOT / "crates/wvn-server/target/release/wvnd")
    parser.add_argument("--wvn", type=Path, default=ROOT / "target/release/wvn")
    parser.add_argument("--sample", type=Path, help="Reuse a reference --export-sample directory")
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument(
        "--history-length",
        type=int,
        help="Also test latest and fallback recovery on this many signed frames",
    )
    args = parser.parse_args()
    require(args.runs > 0, "runs must be positive")
    require(
        args.history_length is None or args.history_length >= 18,
        "extended history needs the 16-frame fixture and at least two checkpoints",
    )
    with tempfile.TemporaryDirectory(prefix="wvn-failover-") as directory:
        work = Path(directory)
        sample = args.sample or work / "reference"
        if args.sample is None:
            subprocess.run([*PYTHON, "--export-sample", sample], check=True)
        for node in ("node_primary", "node_standby"):
            ref.PqcKeypair(1, (node + "_mldsa").encode(), work)
        check_bootstrap(work, args, sample / "store")
        check_purge(work, args, sample / "store")
        check_handover(work, args, sample / "store")
        if args.history_length is not None:
            check_longer_history(work, args, sample / "store")


if __name__ == "__main__":
    main()
