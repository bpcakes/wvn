#!/usr/bin/env python3
"""Exercise the local M1 writer against the independent v0.34 signed sample."""

import argparse
import fcntl
import json
import os
import select
import shutil
import sqlite3
import struct
import subprocess
import tempfile
import time
from contextlib import closing, contextmanager
from pathlib import Path

from interop import GENESIS, PYTHON, ROOT, TIP, frame, invoke, ref, repo_seeds, require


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
def writer(work, args, store, node, *extra, signing_key=None, reader=None):
    argv = [
        args.wvnd,
        "--node",
        node,
        "--signing-key",
        signing_key or work / f"{node}_mldsa_1.pem",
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
            if reader is not None:
                # The old cut stays pinned until this process observes the
                # standby closing reader admission. Include the drain in timing.
                with (store / ".wvnd/admission.lock").open("rb") as gate:
                    while True:
                        try:
                            fcntl.flock(gate, fcntl.LOCK_SH | fcntl.LOCK_NB)
                        except BlockingIOError:
                            break
                        fcntl.flock(gate, fcntl.LOCK_UN)
                        require(proc.poll() is None, "standby exited before reader drain")
                        require(time.perf_counter() - start < 2, "standby never closed admission")
                        time.sleep(0.002)
                fcntl.flock(reader, fcntl.LOCK_UN)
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


def operator(work, clock, epoch, idem, tag, body, *, signer=None, actor="usr_alice"):
    key = signer or ref.PqcKeypair(2, b"alice_root", work)
    raw = ref.cbor_encode([1, epoch, actor, idem, clock, clock + 240000, [tag, body]])
    return [raw, key.key_id, key.sign(b"wvn-op-sign-v1\x00", raw, work)]


def advance(work, proc, cut):
    # The published sample starts at Unix time 1000 ms. Exercise a genuine
    # administrative recovery, using the same clock as a production writer.
    clock = time.time_ns() // 1_000_000
    send(proc, "checkpoint", "ERR_CLOCK_JUMP_REQUIRES_ADMIN")
    votes = work / "votes.cbor"
    votes.write_bytes(ref.cbor_encode([]))
    send(proc, f"advance {clock} {votes}", "ERR_CLOCK_JUMP_REQUIRES_ADMIN")
    require(send(proc, "cut") == cut, "unapproved clock advance changed the journal")
    vote = operator(work, clock, int(cut["epoch"]), "catch_up", 9, [clock, "offline sample"])
    votes.write_bytes(ref.cbor_encode([vote]))
    result = send(proc, f"advance {clock} {votes}")
    require(int(result["clock_ms"]) == clock, "signed clock advance failed")
    return result


def check_offline_claim(work, args, sample):
    store = shutil.copytree(sample, work / "offline-claim")
    clock = time.time_ns() // 1_000_000
    votes = work / "offline-claim.cbor"
    claim = ["--expect-tip", TIP, "--claim", "offline"]
    recovery = ["--recovery-clock", str(clock), "--recovery-votes", votes]
    argv = [
        args.wvnd,
        "--node",
        "node_primary",
        "--signing-key",
        work / "node_primary_mldsa_1.pem",
        "--store",
        store,
        "--trust-genesis",
        GENESIS,
        *claim,
    ]
    invoke(argv, "ERR_CLOCK_JUMP_REQUIRES_ADMIN")
    for epoch in (2, 3):
        vote = operator(work, clock, epoch, "new_owner", 9, [clock, "offline takeover"])
        votes.write_bytes(ref.cbor_encode([vote]))
        if epoch == 2:
            invoke([*argv, *recovery], "writer_epoch")
            require(not (store / "journal/16.cbor").exists(), "wrong epoch published a claim")
    with writer(work, args, store, "node_primary", *claim, *recovery) as (_, cut, _):
        require((cut["epoch"], cut["journal_len"], int(cut["clock_ms"])) == ("3", "18", clock), cut)
    previous = ref.cbor_decode(frame(store, 15)[0])[5]
    require(ref.cbor_decode(frame(store, 16)[0])[5] == previous + 10000, "unvoted jump")
    check_readers(args, store, cut)
    # Recreate an exit between the two conditional journal writes.
    resumed = shutil.copytree(store, work / "offline-resume")
    (resumed / "journal/17.cbor").unlink()
    with writer(work, args, resumed, "node_primary") as (proc, first, _):
        require((first["epoch"], first["journal_len"]) == ("3", "17"), first)
        send(proc, "checkpoint", "ERR_CLOCK_JUMP_REQUIRES_ADMIN")
        final = send(proc, f"advance {clock} {votes}")
        require(int(final["clock_ms"]) == clock and final["journal_len"] == "18", final)
    check_readers(args, resumed, final)
    print(
        "PASS extended outage takeover, wrong-epoch rejection and interrupted advance", flush=True
    )


def upload(work, proc, repo, raw):
    source = work / "incoming.pack"
    source.write_bytes(raw)
    reply = send(proc, f"upload {repo} {source}")
    meta = ref.cbor_decode(bytes.fromhex(reply["meta"]))
    require(meta[:2] == [reply["key"], repo], "wrong upload scope")
    return meta


def check_bootstrap(work, args, sample):
    store = work / "boot"
    store.mkdir()
    entries = frame(sample, 1)[3]
    payload = work / "enroll.cbor"
    (store / "journal").mkdir()
    (store / "journal/.wvn-1234-0.tmp").write_bytes(b"interrupted bootstrap")
    with writer(work, args, store, "node_primary", "--bootstrap", sample / "journal/0.cbor") as (
        proc,
        first,
        _,
    ):
        require(first["tip"] == GENESIS and first["journal_len"] == "1", first)
        clock = int(advance(work, proc, first)["clock_ms"])
        for _, tag, body in entries:
            cmd = ref.cbor_decode(body[0][0])
            body[0] = operator(work, clock, 1, cmd[3], tag, cmd[6][1])
        payload.write_bytes(ref.cbor_encode(entries))
        cmd = entries[0][2][0][0]
        _, _, actor, idem, *_ = ref.cbor_decode(cmd)
        digest = ref.domain_digest(b"wvn-req-v1\x00", cmd)[1].hex()
        committed = send(proc, f"append {payload}")
        require(committed["journal_len"] == "3", committed)
        proc.kill()  # abrupt exit immediately after the WAL acknowledgement
        proc.wait(timeout=10)
    with writer(work, args, store, "node_primary", "--rebuild-view") as (
        proc,
        first,
        _,
    ):
        require(first["tip"] == committed["tip"] and first["restored_len"] == "0", first)
        replay = send(proc, f"retry acme {actor} {idem} {digest}")
        require(replay["ordinal"] == "2" and replay["slot"] == "0", replay)
        send(proc, f"retry acme {actor} {idem} {GENESIS}", "IDEMPOTENCY_KEY_CONFLICT")
        require(send(proc, "cut 1") == first, "replay modified the journal")
        old = ref.PqcKeypair(1, b"node_primary_mldsa", work)
        new = ref.PqcKeypair(1, b"replacement", work)
        rotation = operator(
            work,
            clock,
            1,
            "rotate",
            4,
            [[3, "node_primary"], [new.key_id, new.vk], old.key_id],
            signer=old,
            actor="node_primary",
        )
        payload.write_bytes(ref.cbor_encode([[None, 4, [rotation]]]))
        rotated = send(proc, f"append {payload}")
        require(rotated["journal_len"] == "4", "missing final rotation ACK")
        require(proc.wait(timeout=10) == 0, "retired key did not stop after ACK")
    with writer(work, args, store, "node_primary", signing_key=new.sk_pem) as (
        proc,
        first,
        _,
    ):
        require(first["tip"] == rotated["tip"], "replacement writer lost the rotation")
        final = send(proc, "checkpoint")
    check_readers(args, store, final)
    print(
        "PASS bootstrap, signed clock recovery, crash, retry, conflict and self-rotation ACK",
        flush=True,
    )


def replacement_members(store):
    # Rebuild the public test fixture before the redaction. Its exact physical
    # bytes, address, WIDX and catalog metadata must match the signed upload.
    new = frame(store, 14)[3][0][2][1][0]
    raw = (store / new[0]).read_bytes()
    data = ref.parse_and_verify_pack(raw, new)
    members = []
    for i, ((digest, kind), body) in enumerate(sorted(data.items())):
        offset = struct.unpack_from("<Q", raw, new[8] + 1024 + new[7] * 32 + 17 * i)[0]
        flags = raw[offset + 1]
        dictionary = [1, raw[offset + 3 : offset + 35]] if flags == 3 else None
        members.append(([1, digest], kind, body, flags, dictionary))
    return members


def original_pack(store):
    old = frame(store, 4)[3][0][2][7][0]
    members = replacement_members(store)
    erased = ref.make_salted_bytes(b"trace_secret_1", b"ACCIDENTAL_SECRET_TRACE_PAYLOAD\n")
    members.append((ref.digest_obj(erased), 3, erased))
    packed, _, meta = ref.build_pack("acme", 2, ref.encode_pack_ulid(1, 1), members)
    require(meta == old, "pre-redaction fixture drift")
    return old[0], packed


def seed_disposable_data(store, ordinal=14):
    checkpoint = store / "checkpoints"
    cache = store / "cache"
    encoded = cache.joinpath(
        *ref.encode_nibble_segment("acme"), *ref.encode_nibble_segment("render")
    )
    purge = [
        checkpoint / "1.db.zst",
        checkpoint / f"{ordinal}.db.zst",
        cache / "acme/preview/old",
        encoded / "thumb",
    ]
    retain = [
        checkpoint / f"{ordinal + 1}.db.zst",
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


def requalification(work, sample, replacement):
    # Reuse the valid parity and negative evidence, updating the pin and
    # authorizing a distinct request so only the diagnostic can reject it.
    body = frame(sample, 7)[3][0][2]
    body[11][0] = replacement
    body[14:] = ["requalify", None, None]
    preimage = ref.logged_request_preimage("acme", 15, body)
    body[15] = ref.domain_digest(b"wvn-req-v1\x00", ref.cbor_encode(preimage))
    auth = ref.cbor_encode([1, "acme", 15, *body[12:16]])
    admin = ref.PqcKeypair(2, b"alice_root", work)
    body[16] = [0, [admin.key_id, admin.sign(b"wvn-caller-auth-v1\x00", auth, work)]]
    payload = work / "requalify.cbor"
    payload.write_bytes(ref.cbor_encode([["acme", 15, body]]))
    return f"append {payload}"


def check_purge(work, args, sample):
    key, packed = original_pack(sample)
    store = shutil.copytree(sample, work / "interrupted")
    retired = store / key
    retired.write_bytes(packed)
    purge, retain = seed_disposable_data(store)
    invoke(
        [args.wvn, "verify-store", store, "--trust-genesis", GENESIS],
        "ERR_UNPURGED_REDACTED_PACK",
    )
    with writer(work, args, store, "node_standby") as (_, cut, _):
        require(cut["tip"] == TIP and not retired.exists(), "recovery failed to purge")
    check_purge_scope(purge, retain)
    receipts = list((store / "authority").rglob("*.done.cbor"))
    markers = list((store / ".wvnd/purges").rglob("*.cbor"))
    require(len(markers) == 1, "missing completed cache purge")
    markers[0].unlink()  # crash before the entire scan is acknowledged
    targets = []
    for done in receipts:
        version, target, attempt, outcome, _ = ref.cbor_decode(done.read_bytes())
        require(version == 1 and outcome == 0, "missing Deleted outcome")
        intent = done.with_name(attempt + ".intent.cbor")
        require(
            ref.cbor_decode(intent.read_bytes())[:3] == [1, target, attempt],
            "invalid intent",
        )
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
            require(
                ref.cbor_decode(done.read_bytes())[3] == 1,
                "missing ConfirmedNotFound outcome",
            )
        check_purge_scope(purge, retain)
    refills = [purge[2], purge[3], purge[2].with_name("new")]
    for path in refills:
        path.write_bytes(b"clean refill")
    with writer(work, args, store, "node_standby") as (_, cut, _):
        require(all(p.read_bytes() == b"clean refill" for p in refills), "lost clean refill")
    invoke(
        [
            args.wvn,
            "verify-store",
            store,
            "--trust-genesis",
            GENESIS,
            "--expect-tip",
            TIP,
            "--json",
        ]
    )

    store = shutil.copytree(sample, work / "before")
    (store / key).write_bytes(packed)
    purge, retain = seed_disposable_data(store, 15)
    redaction = work / "redact.cbor"
    entries = frame(store, 14)[3]
    body = entries[0][2]
    diagnostic = ref.digest_obj(
        ref.make_salted_text(
            b"diag_neg_1", "error: missing main.rs entry point in candidate root\n"
        )
    )
    members = [m for m in replacement_members(store) if m[0] != diagnostic]
    raw, _, _ = ref.build_pack("acme", 2, ref.encode_pack_ulid(1, 200), members)
    # Both the rewritten DataPack and the TreePack holding RetiredWidx
    # need new reservations before the operator signs their physical keys.
    replacements = [raw, *((store / meta[0]).read_bytes() for meta in body[1][1:])]
    for meta in body[1]:
        (store / meta[0]).unlink()
    body[0].append(diagnostic)
    for i in (14, 15):
        (store / "journal" / f"{i}.cbor").unlink()
    with writer(work, args, store, "node_primary") as (proc, first, _):
        require(first["journal_len"] == "14", first)
        require(all(p.exists() for p in purge), "purge started before signed redaction")
        clock = int(advance(work, proc, first)["clock_ms"])
        body[1] = [upload(work, proc, "acme", data) for data in replacements]
        qualify = requalification(work, sample, body[1][0])
        body[4] = [operator(work, clock, 1, "erase", 20, ["acme", *body[:4]])]
        redaction.write_bytes(ref.cbor_encode(entries))
        cut = send(proc, f"append {redaction}")
        require(
            cut["journal_len"] == "16" and not (store / key).exists(),
            "purge acknowledged too early",
        )
        check_purge_scope(purge, retain)
        (work / "incoming.pack").write_bytes(packed)
        send(proc, f"upload acme {work / 'incoming.pack'}", "ERR_REDACTED_CONTENT_REINTRODUCED")
        send(proc, qualify, "diagnostic_blob already redacted")
        require(send(proc, "cut") == cut, "rejected qualification changed live state")
    with writer(work, args, store, "node_primary", "--rebuild-view") as (
        proc,
        first,
        _,
    ):
        require(first == cut, "cold replay lost the earlier qualification")
        send(proc, qualify, "diagnostic_blob already redacted")
        require(send(proc, "cut") == cut, "rejected qualification changed cold state")
    check_readers(args, store, cut)
    print(
        "PASS scoped purge, cache refill and live/cold diagnostic qualification",
        flush=True,
    )


def check_image(work, store):
    from compression import zstd

    path = store / "checkpoints/16.db.zst"
    db = work / "snapshot.db"
    db.write_bytes(zstd.decompress(path.read_bytes()))
    with sqlite3.connect(db) as connection:
        count, tip = connection.execute("SELECT applied_log_len, tip FROM cursor").fetchone()
        require((count, tip.hex()) == (16, TIP), "snapshot cut")
        require(
            connection.execute("SELECT count(*) FROM frames").fetchone() == (16,),
            "snapshot rows",
        )
        require(
            connection.execute("SELECT count(*) FROM packs").fetchone() == (10,),
            "snapshot packs",
        )
        require(
            connection.execute("SELECT count(*) FROM redacted").fetchone() == (1,),
            "snapshot purge",
        )
    return path


def check_handover(work, args, sample):
    store = shutil.copytree(sample, work / "active")
    timings = []
    with writer(work, args, store, "node_standby", "--expect-tip", TIP) as (
        active,
        initial,
        _,
    ):
        require(initial["restored_len"] == "0", initial)
        send(active, "cut 16", "ERR_MIN_ORDINAL_UNAVAILABLE")
        require(send(active, "read 15") == initial, "ordinary read")
        published = advance(work, active, initial)
        require(published["journal_len"] == "17", published)
        path = check_image(work, store)
        base = shutil.copytree(store, work / "ready")
        args_claim = ["--expect-tip", published["tip"], "--claim", "M1-handover"]
        with writer(work, args, store, "node_primary", *args_claim) as (
            next_writer,
            cut,
            elapsed,
        ):
            timings.append(elapsed)
            require(
                (cut["journal_len"], cut["epoch"], cut["restored_len"]) == ("18", "3", "16"),
                cut,
            )
            require(
                int(cut["clock_ms"]) - int(published["clock_ms"]) == 10000,
                "takeover step",
            )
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
            signed = [
                payload,
                admin.key_id,
                admin.sign(b"wvn-op-sign-v1\x00", payload, work),
            ]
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
    with writer(work, args, store, "node_primary", "--rebuild-view") as (
        proc,
        rebuilt,
        _,
    ):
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
        "PASS takeover retry guard and both readers on the Rust writer's filtered log",
        flush=True,
    )
    path.write_bytes(b"corrupt")
    with writer(work, args, store, "node_primary") as (_, recovered, _):
        require(recovered == rebuilt, "corrupt checkpoint changed the cut")
    path.unlink()
    with writer(work, args, store, "node_primary") as (_, recovered, _):
        require(recovered == rebuilt, "lost checkpoint changed the cut")
    require(max(timings) < 2.0, f"checkpoint handover exceeded 2 s: {timings}")
    print(
        "PASS RPO=0, read fence, takeover drain, missing/corrupt snapshot fallback",
        flush=True,
    )


def measure_appends(work, proc, args):
    """Measure the synchronous append plus WAL ACK, excluding caller signing."""
    signer = ref.PqcKeypair(2, b"alice_root", work)
    payload = work / "sequence.cbor"
    timings = []
    for value in range(1, args.append_count + 1):
        idem = f"issue č. {value}\t"
        fields = ["qualification/issue", value, "usr_alice", "usr_alice", idem, None, None]
        body = [0, fields]
        preimage = ref.logged_request_preimage("acme", 19, body)
        fields[5] = ref.domain_digest(b"wvn-req-v1\x00", ref.cbor_encode(preimage))
        auth = ref.cbor_encode([1, "acme", 19, *fields[2:6]])
        fields[6] = [0, [signer.key_id, signer.sign(b"wvn-caller-auth-v1\x00", auth, work)]]
        payload.write_bytes(ref.cbor_encode([["acme", 19, body]]))
        start = time.perf_counter_ns()
        cut = send(proc, f"append-timed {payload}")
        elapsed = time.perf_counter_ns() - start
        phases = {name: int(cut[name]) for name in ("journal_ns", "sqlite_apply_ns", "sqlite_commit_ns")}
        other = elapsed - sum(phases.values())
        require(other >= 0 and min(phases.values()) >= 0, "inconsistent append timings")
        timings.append(dict(sequence=value, total_ns=elapsed, other_ns=other, **phases))
        require(int(cut["journal_len"]) == 7 + value, "sequence did not advance")
        retry = f"retry-hex acme usr_alice {idem.encode().hex()} {fields[5][1].hex()}"
        require(int(send(proc, retry)["sequence"]) == value, "lost allocated sequence")
    return timings


def report_appends(timings):
    def p95_ms(name):
        return sorted(t[name] for t in timings)[(95 * len(timings) - 1) // 100] / 1e6

    p95 = p95_ms("total_ns")
    worst = max(timings, key=lambda t: t["total_ns"])
    print(f"{len(timings)} signed appends, p95 {p95:.2f} ms, max {worst['total_ns'] / 1e6:.2f} ms", flush=True)
    for phase in ("journal_ns", "sqlite_apply_ns", "sqlite_commit_ns", "other_ns"):
        print(f"{phase[:-3]} p95 {p95_ms(phase):.2f} ms, slowest request {worst[phase] / 1e6:.2f} ms")
    return p95


def check_appends(work, proc, args):
    p95 = report_appends(measure_appends(work, proc, args))
    require(p95 < args.append_budget_ms, f"append p95 exceeded {args.append_budget_ms} ms")


def check_dictionary_bundles(work, wvn, sample, first, second, packs):
    """Build signed views directly so writer rejection cannot mask a reader bug."""
    primary = ref.PqcKeypair(1, b"node_primary_mldsa", work)
    admin = ref.PqcKeypair(2, b"alice_root", work)
    seeds = repo_seeds(sample)
    prefix = []
    for ordinal in range(5):
        raw, _, _, entries = frame(sample, ordinal)
        header = ref.cbor_decode(raw)
        if ordinal == 4:
            # Keep only the original acme publication, before its later redaction.
            entries = entries[:1]
            original = entries[0][2][7]
            key, data = original_pack(sample)
            packs[key] = data
            packs[original[1][0]] = (sample / original[1][0]).read_bytes()
        signed = ref.sign_frame(
            ordinal, header[2], 1, "node_primary", header[5], entries, primary, work, seeds
        )
        prefix.append(signed)
    metas = [*original, *first[2][7], *second[2][7]]
    for pair in ([first, second], [second, first]):
        last = ref.sign_frame(5, prefix[-1]["fdig"], 1, "node_primary", 1220, pair, primary, work, seeds)
        for scope in (None, "acme"):
            bundle = ref.export_portable_bundle(
                [*prefix, last], metas, packs, [], scope, admin, work
            )
            path = work / "sibling-dictionary.wvnbndl"
            path.write_bytes(ref.serialize_portable_bundle_stream(*bundle))
            invoke(
                [wvn, "bundle", "verify", path, "--trust-genesis", GENESIS],
                "missing RawDict0 in isolated cut",
            )


def grow_history(work, proc, sample, args):
    """Reuse the sample tree and intent while adding distinct signed revisions."""
    template = frame(sample, 4)[3][0][2]
    tree_pack = template[7][1]
    members = ref.parse_and_verify_pack((sample / tree_pack[0]).read_bytes(), tree_pack)
    header = ref.cbor_decode(members[(template[1][1], 6)])
    signer = ref.PqcKeypair(1, b"bob_rotated_mldsa", work)
    payload = work / "growth.cbor"
    packs = {}

    def stage(kind, items, dictionaries=None):
        raw, _, _ = ref.build_pack(
            "acme", kind, ref.encode_pack_ulid(1, 1), items, external_dicts=dictionaries
        )
        if dictionaries:
            require(raw[1] == 3, "missing compressed dictionary fixture")
        meta = upload(work, proc, "acme", raw)
        packs[meta[0]] = raw
        return meta

    def publication(index):
        change = f"growth_{index}"
        revision = ref.cbor_encode([*header[:2], change, *header[3:]])
        digest = ref.domain_digest(b"wvn-rev-v1\x00", revision)
        pack = stage(1, [(digest, 6, revision)])
        body = [
            change, digest, *template[2:5], [digest], 1, [pack],
            *template[8:10], change, None, None,
        ]
        message = ref.cbor_encode(ref.logged_request_preimage("acme", 10, body))
        body[11] = ref.domain_digest(b"wvn-req-v1\x00", message)
        auth = ref.cbor_encode([1, "acme", 10, *body[8:12]])
        body[12] = [0, [signer.key_id, signer.sign(b"wvn-caller-auth-v1\x00", auth, work)]]
        return ["acme", 10, body]

    dictionary = b"qualification dictionary for growth\n" * 32
    did = ref.digest_obj(dictionary)
    data = dictionary * 4
    compressed = [(ref.digest_obj(data), 3, data, 3, did)]
    dictionaries = {did[1]: dictionary}
    first, second = publication(0), publication(1)
    first[2][7].append(stage(2, compressed, dictionaries))
    second[2][7].append(stage(2, [(did, 5, dictionary)]))
    before = send(proc, "cut")
    for pair in ([first, second], [second, first]):
        payload.write_bytes(ref.cbor_encode(pair))
        send(proc, f"append {payload}", "missing RawDict0 in isolated cut")
        require(send(proc, "cut") == before, "rejected sibling changed the cut")

    check_dictionary_bundles(work, args.wvn, sample, first, second, packs)

    # The first publication owns its dictionary, listed after the compressed
    # member. The second can then use it from the committed prefix.
    first[2][7].append(second[2][7].pop())
    count = max(2, args.append_count)
    for index in range(count):
        if index == 0:
            entry = first
        elif index == 1:
            entry = second
            entry[2][7].append(stage(2, compressed, dictionaries))
        else:
            entry = publication(index)
        payload.write_bytes(ref.cbor_encode([entry]))
        cut = send(proc, f"append {payload}")
        ordinal = int(before["journal_len"]) + index
        require(int(cut["journal_len"]) == ordinal + 1, "missing revision")
        body = entry[2]
        retry = f"retry acme {body[8]} {body[10]} {body[11][1].hex()}"
        require(send(proc, retry)["ordinal"] == str(ordinal), "lost publication response")
    return count


def compare_projection(work, args, store, node, proc, cut, count):
    """Compare every table at the same tip, before appending either snapshot."""
    from compression import zstd

    length = cut["journal_len"]
    clone = shutil.copytree(store, work / f"rebuild-{length}")
    ready = send(proc, "checkpoint")
    with writer(work, args, clone, node, "--rebuild-view") as (cold, rebuilt, _):
        require(rebuilt == dict(cut, restored_len="0"), "cold replay diverged")
        send(cold, "checkpoint")

    def projection(source):
        path = work / f"{source.name}-{length}.db"
        image = source / f"checkpoints/{length}.db.zst"
        path.write_bytes(zstd.decompress(image.read_bytes()))
        with closing(sqlite3.connect(path)) as db:
            return {
                table: set(db.execute(f"SELECT * FROM {table}"))
                for table in (
                    "frames", "entries", "cursor", "requests", "branches", "packs", "redacted"
                )
            }

    rows = projection(store)
    require(len(rows["packs"]) == count, "wrong pack count")
    require(rows == projection(clone), f"incremental SQLite drift at length {length}")
    return ready


def check_content_handover(work, args, sample, *, measure=check_appends):
    """Grow the active catalog and signed history together before takeover."""

    store = work / "content"
    (store / "journal").mkdir(parents=True)
    for i in range(4):
        shutil.copy(sample / "journal" / f"{i}.cbor", store / "journal")
    key, original = original_pack(sample)
    entries = frame(sample, 4)[3]
    payload = work / "publish.cbor"
    payload.write_bytes(ref.cbor_encode(entries))
    with writer(work, args, store, "node_primary") as (proc, first, _):
        advance(work, proc, first)
        send(proc, f"append {payload}", "ERR_UPLOAD_SESSION_REQUIRED")
        aborted = upload(work, proc, "acme", original)
        send(proc, f"abort {aborted[0]}")
        for repo, _, body in entries:
            for i, meta in enumerate(body[7]):
                raw = original if meta[0] == key else (sample / meta[0]).read_bytes()
                new = upload(work, proc, repo, raw)
                require(new[1:] == meta[1:] and new[0] != aborted[0], "pack metadata or reuse")
                body[7][i] = new
        # The signed request omits upload layout. Exercise a growing catalog.
        for i in range(args.extra_packs):
            data = ref.make_salted_bytes(b"catalog", bytes([i]) * (128 * 1024))
            raw, _, _ = ref.build_pack(
                "acme", 2, ref.encode_pack_ulid(1, 1000 + i), [(ref.digest_obj(data), 3, data)]
            )
            entries[0][2][7].append(upload(work, proc, "acme", raw))
        payload.write_bytes(ref.cbor_encode(entries))
        start = time.perf_counter()
        live = send(proc, f"append {payload}")
        duration = time.perf_counter() - start
        require(duration < 2, f"publication exceeded 2 s: {duration}")
        require(live["journal_len"] == "6", "missing publication")
        send(proc, f"append {payload}", "ERR_UPLOAD_SESSION_REQUIRED")
        initial = 4 + args.extra_packs
        compare_projection(work, args, store, "node_primary", proc, live, initial)
        measure(work, proc, args)
        revisions = grow_history(work, proc, sample, args)
        count = initial + revisions + 3
        tail = send(proc, "cut")
        covered = 7 + args.append_count + revisions
        require(int(tail["journal_len"]) == covered, "wrong content history length")
        ready = compare_projection(work, args, store, "node_primary", proc, tail, count)
    with (store / ".wvnd/storage.lock").open("rb") as reader:
        fcntl.flock(reader, fcntl.LOCK_SH)
        with writer(
            work, args, store, "node_standby", "--expect-tip", ready["tip"],
            "--claim", "M1-content", reader=reader,
        ) as (proc, cut, elapsed):
            require(int(cut["restored_len"]) == covered, cut)
            require(int(cut["journal_len"]) == covered + 2, cut)
            require(elapsed < 2, f"content handover exceeded 2 s: {elapsed}")
            first = entries[0][2]
            retry = f"retry acme {first[8]} {first[10]} {first[11][1].hex()}"
            require(send(proc, retry)["ordinal"] == "5", "takeover lost publication")
            final = compare_projection(work, args, store, "node_standby", proc, cut, count)
    check_readers(args, store, final)
    print(
        f"PASS {count} active packs, {revisions} additional revisions, publication {duration:.3f} s, "
        f"identical SQLite projections, reader drain and handover {elapsed:.3f} s",
        flush=True,
    )


def check_longer_history(work, args, sample):
    """Time verified startup with a one-frame tail and a longer fallback tail."""
    size = args.history_length
    latest, older = size - 1, max(16, size - 64)
    store = shutil.copytree(sample, work / "extended")
    images = store / "checkpoints"
    with writer(work, args, store, "node_standby", "--expect-tip", TIP) as (
        proc,
        cut,
        _,
    ):
        for ordinal in range(16, size):
            cut = advance(work, proc, cut) if ordinal == 16 else send(proc, "checkpoint")
            require(int(cut["journal_len"]) == ordinal + 1, "missing checkpoint publication")
            # Keep two images in this private fixture and retain the whole signed log.
            if ordinal not in (latest, older):
                (images / f"{ordinal}.db.zst").unlink()
    print(
        f"Prepared {size} signed frames, checkpoint lengths {latest} and {older}",
        flush=True,
    )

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
            require(
                result["epoch"] == "3" and int(result["journal_len"]) == size + 1,
                result,
            )
            require(
                send(proc, f"cut {size}") == result,
                "handover lost an acknowledged frame",
            )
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
        work,
        args,
        store,
        "node_primary",
        "--rebuild-view",
        "--expect-tip",
        first["tip"],
    ) as (_, rebuilt, _):
        require(
            rebuilt == dict(first, restored_len="0"),
            "from-zero extended history diverged",
        )
    print("PASS longer checkpoint history, fallback and verified rebuild", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wvnd", type=Path, default=ROOT / "crates/wvn-server/target/release/wvnd")
    parser.add_argument("--wvn", type=Path, default=ROOT / "target/release/wvn")
    parser.add_argument("--sample", type=Path, help="Reuse a reference --export-sample directory")
    parser.add_argument("--runs", type=int, default=10)
    parser.add_argument("--append-count", type=int, default=32)
    parser.add_argument("--append-budget-ms", type=float, default=250)
    parser.add_argument("--extra-packs", type=int, default=64)
    parser.add_argument(
        "--history-length",
        type=int,
        help="Also test latest and fallback recovery on this many signed frames",
    )
    args = parser.parse_args()
    require(args.runs > 0, "runs must be positive")
    require(args.append_count > 0 and args.append_budget_ms > 0, "invalid append workload")
    require(0 <= args.extra_packs <= 254, "expected 0 to 254 extra packs")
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
        check_offline_claim(work, args, sample / "store")
        check_purge(work, args, sample / "store")
        check_handover(work, args, sample / "store")
        check_content_handover(work, args, sample / "store")
        if args.history_length is not None:
            check_longer_history(work, args, sample / "store")


if __name__ == "__main__":
    main()
