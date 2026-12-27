#!/usr/bin/env python3
"""Exercise the two standalone v0.34 readers with both producers and the N18/N19 controls."""

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REFERENCE = ROOT / "docs" / "vectors" / "verify_ring0_vectors.py"
sys.path.insert(0, str(REFERENCE.parent))
import verify_ring0_vectors as ref

# Independent, pinned trust anchors of the published 16-frame sample.
GENESIS = "9b6a6dfdee9e9fd69217458709cef3a0163423c7dbe87b5016ab6a8ba16a724b"
TIP = "64743f14017ae926b529af431ca5cde755e132f0542596e0f43ad73e6bb22adb"
ANCHORS = ["--trust-genesis", GENESIS, "--expect-tip", TIP]
PYTHON = [sys.executable, "-B", REFERENCE]


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def invoke(argv, reject=None, *, expected=(16, TIP)):
    result = subprocess.run(argv, capture_output=True, text=True, check=False)
    label = " ".join(map(str, argv))
    if reject is not None:
        require(
            result.returncode != 0 and reject in result.stderr,
            f"{label} should have rejected for {reject!r}\n{result.stdout}\n{result.stderr}",
        )
        return
    require(result.returncode == 0, f"{label} failed\n{result.stdout}\n{result.stderr}")
    info = json.loads(result.stdout)
    cut = info["journal_len"], info["tip"]
    require(info["ok"] and cut == expected, f"{label} returned {cut}, expected {expected}")
    return info


def frame(directory, ordinal):
    return ref.cbor_decode((directory / "journal" / f"{ordinal}.cbor").read_bytes())


def repo_seeds(store):
    commands = (
        ref.cbor_decode(body[0][0])[6][1] for _, tag, body in frame(store, 1)[3] if tag == 2
    )
    return {cmd[0]: cmd[2] for cmd in commands}


def split_bundle(path):
    raw = path.read_bytes()
    require(raw[:8] == b"WVNBNDL1", "bundle magic")
    start = 12 + int.from_bytes(raw[8:12], "big")
    signed = ref.cbor_decode(raw[12:start])
    manifest = ref.cbor_decode(signed[0])
    # Export id, wall time and signature can change. Every projection, page,
    # ordered record, digest and physical pack byte must be identical.
    return (manifest[0], manifest[2], manifest[4:], signed[1]), raw[start:]


def check_confidentiality(path, selected, seeds):
    raw = path.read_bytes()
    erased = b"ACCIDENTAL_SECRET_TRACE_PAYLOAD\n"
    salt = ref.cbor_decode(ref.make_salted_bytes(b"trace_secret_1", erased))[1]
    require(erased not in raw and salt not in raw, f"{path} contains erased data")
    if selected:
        for repo, seed in seeds.items():
            if repo == selected:
                require(seed in raw, f"{path} missing selected seed")
            else:
                for marker in (ref.cbor_encode(repo), seed, f"packs/{repo}/".encode()):
                    require(marker not in raw, f"{path} exposes {repo}")


def check_controls(wvn, store, work, seeds, admin):
    # Rebuild N18 and N19 with the reference signer. No expected tip is supplied,
    # so the negative tests must fail inside writer / approval authorization.
    bogus = ref.PqcKeypair(1, b"unenrolled_writer", work)
    primary = ref.PqcKeypair(1, b"node_primary_mldsa", work)
    bob = ref.PqcKeypair(1, b"bob_rotated_mldsa", work)
    test_store = shutil.copytree(store, work / "controls")
    journal = test_store / "journal"

    def deny(reason):
        for command in ([wvn, "verify-store"], [*PYTHON, "--verify-store"]):
            invoke([*command, test_store, "--trust-genesis", GENESIS], reason)
        output = work / "rejected.wvnbndl"
        invoke(
            [
                wvn,
                "bundle",
                "export",
                test_store,
                "--trust-genesis",
                GENESIS,
                "--signing-key",
                admin.sk_pem,
                "--output",
                output,
            ],
            reason,
        )
        require(not output.exists(), "published a rejected history")
        print(f"PASS rejected store and export for {reason}", flush=True)

    original = frame(store, 15)
    header = ref.cbor_decode(original[0])
    forged = ref.sign_frame(
        15, header[2], header[3], header[4], header[5], original[3], bogus, work, seeds
    )
    require(forged["hdr_cbor"] == original[0], "writer control changed the signed header")
    (journal / "15.cbor").write_bytes(forged["cbor"])
    deny("writer_key_id")

    f5 = frame(store, 5)
    approval = next(body[0] for repo, tag, body in f5[3] if repo == "payroll" and tag == 12)
    require(approval[1] == [0, bob.key_id], "unexpected approver")
    ref.pqc_verify(bob.vk, b"wvn-approval-v1\x00", approval[0], approval[2], work)
    command = ref.cbor_encode(
        [1, 1, "usr_alice", "revoke_bob", 1214, 5000, [8, [[0, bob.key_id], "retired"]]]
    )
    signed = [command, admin.key_id, admin.sign(b"wvn-op-sign-v1\x00", command, work)]
    revocation = ref.sign_frame(
        5,
        ref.cbor_decode(f5[0])[2],
        1,
        "node_primary",
        1215,
        [[None, 8, [signed]]],
        primary,
        work,
        seeds,
    )
    revoked = ref.sign_frame(
        6, revocation["fdig"], 1, "node_primary", 1220, f5[3], primary, work, seeds
    )
    (journal / "5.cbor").write_bytes(revocation["cbor"])
    (journal / "6.cbor").write_bytes(revoked["cbor"])
    # Keep the retirement evidence for the original, now-purged data pack.
    # Re-sign the suffix at shifted ordinals so both readers see a complete log.
    prior = revoked["fdig"]
    standby = ref.PqcKeypair(1, b"node_standby_mldsa", work)
    for i in range(6, 16):
        source = frame(store, i)
        header = ref.cbor_decode(source[0])
        node = standby if header[4] == "node_standby" else primary
        suffix = ref.sign_frame(
            i + 1, prior, header[3], header[4], header[5], source[3], node, work, seeds
        )
        (journal / f"{i + 1}.cbor").write_bytes(suffix["cbor"])
        prior = suffix["fdig"]
    deny("SignedApproval key revoked")


def qualify(wvn, sample, work):
    store = sample / "store"
    seeds = repo_seeds(store)
    require(set(seeds) == {"acme", "payroll", "web"}, "unexpected sample repository set")
    admin = ref.PqcKeypair(2, b"alice_root", work)
    invoke([wvn, "verify-store", store, *ANCHORS, "--json"])
    invoke([*PYTHON, "--verify-store", store, *ANCHORS])
    print("PASS both raw store readers at the pinned genesis and tip", flush=True)
    for selected in (None, *sorted(seeds)):
        name = f"{selected or 'full'}.wvnbndl"
        reference = sample / name
        output = work / name
        args = [
            wvn,
            "bundle",
            "export",
            store,
            "--output",
            output,
            "--signing-key",
            admin.sk_pem,
            *ANCHORS,
            "--json",
        ]
        if selected:
            args.extend(["--repo", selected])
        report = invoke(args)
        require(report["filter_repo"] == selected, "export scope mismatch")
        for path in (reference, output):
            report = invoke([wvn, "bundle", "verify", path, *ANCHORS, "--json"])
            require(report["filter_repo"] == selected, "verification scope mismatch")
            invoke([*PYTHON, "--verify-bundle", path, *ANCHORS])
            check_confidentiality(path, selected, seeds)
        require(split_bundle(reference) == split_bundle(output), f"{name} projection differs")
        before = output.read_bytes()
        invoke(args, "already exists")
        require(output.read_bytes() == before, "export overwrote an existing file")
        print(f"PASS {name} 2 producers x 2 readers, exact payload, no leaked markers", flush=True)

    lead = ref.PqcKeypair(1, b"bob_rotated_mldsa", work)
    rejected = work / "denied.wvnbndl"
    export = [wvn, "bundle", "export", store, "--output", rejected, *ANCHORS, "--signing-key"]
    invoke([*export, lead.sk_pem, "--repo", "acme"], "lacks GlobalAdmin")
    invoke([*export, admin.sk_pem, "--repo", "absent"], "unknown filter")
    invoke(
        [
            wvn,
            "bundle",
            "export",
            store,
            "--output",
            rejected,
            "--signing-key",
            admin.sk_pem,
            "--trust-genesis",
            GENESIS,
            "--expect-tip",
            GENESIS,
        ],
        "expected_tip",
    )
    require(not rejected.exists(), "failed export published bytes")
    check_controls(wvn, store, work, seeds, admin)
    require(not list(work.glob(".wvn-*.tmp")), "export left a private staging file")
    print("PASS M1 portable bundle interoperability and authorization controls", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wvn", type=Path, default=ROOT / "target/release/wvn")
    parser.add_argument("--sample", type=Path, help="Reuse a reference --export-sample directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="wvn-interop-") as directory:
        work = Path(directory)
        sample = args.sample or work / "reference"
        if args.sample is None:
            subprocess.run([*PYTHON, "--export-sample", sample], check=True)
        qualify(args.wvn.resolve(), sample, work)


if __name__ == "__main__":
    main()
