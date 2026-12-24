"""Construct both PS-WIRE-VEC cases and typed extensions from public inputs.

All values are public, synthetic test inputs. Key material is temporary and
deterministic only for these fixtures. No production key or network access.
Use the caller's supplied OpenSSL and an installed BLAKE3 package.
"""

from copy import deepcopy
from dataclasses import dataclass, replace
import hashlib
import os
from itertools import accumulate
from pathlib import Path
import struct
import subprocess

from .wire import encode, require

SPKI = {
    1: bytes.fromhex("30820a32300b060960864801650304031303820a2100"),
    2: bytes.fromhex("3050300b060960864801650304031e034100"),
}
NAMES = {1: "ML-DSA-87", 2: "SLH-DSA-SHAKE-256s"}
ULID = "01ARZ3NDEKTSV4RRFFQ69G5F"


def pinned_env(temp):
    """Use the same selected executable for generator, store and bundle runs."""
    return {
        **os.environ,
        "PATH": str(temp / "bin") + os.pathsep + os.environ.get("PATH", ""),
    }


def xof(data, length=32):
    from blake3 import blake3

    return blake3(data).digest(length)


def digest(data, alg=1):
    if alg == 1:
        return [1, xof(data)]
    return [alg, {2: hashlib.sha384, 3: hashlib.sha512}[alg](data).digest()]


def named(domain, data, alg=1):
    return digest(f"wvn-{domain}-v1\0".encode("ascii") + data, alg)


class FixtureKey:
    def __init__(self, tool, temp, alg, label):
        self.tool, self.temp, self.alg = tool, temp, alg
        self.key = temp / label
        seed = xof(
            b"wvn-pqc-keygen-v1\0" + label.encode("ascii"), 32 if alg == 1 else 96
        )
        self.call(
            "genpkey",
            "-algorithm",
            NAMES[alg],
            "-pkeyopt",
            "hexseed:" + seed.hex(),
            "-out",
            self.key,
        )
        public = self.call("pkey", "-in", self.key, "-pubout", "-outform", "DER")
        require(public.startswith(SPKI[alg]), "public key encoding")
        self.vk = [alg, public[len(SPKI[alg]) :]]
        self.kid = named("pubkey", encode(self.vk))

    def call(self, *args):
        reply = subprocess.run([self.tool, *args], capture_output=True, timeout=60)
        if reply.returncode != 0:
            raise RuntimeError(
                f"OpenSSL {args[0]} requires deterministic {NAMES[self.alg]} test support"
            )
        return reply.stdout

    def sign(self, domain, body):
        path = self.temp / "message"
        path.write_bytes(f"wvn-{domain}-v1\0".encode("ascii") + body)
        result = self.call(
            "pkeyutl",
            "-sign",
            "-inkey",
            self.key,
            "-rawin",
            "-in",
            path,
            "-pkeyopt",
            "deterministic:1",
        )
        return [self.alg, result]

    def signed(self, domain, record):
        raw = encode(record)
        return [raw, self.kid, self.sign(domain, raw)]


def encoded_frame(kind, raw, codec):
    if codec is None:
        return bytes([1, 0, kind]) + raw
    import zstandard as zstd

    d = (
        zstd.ZstdCompressionDict(codec, dict_type=zstd.DICT_TYPE_RAWCONTENT)
        if codec
        else None
    )
    data = zstd.ZstdCompressor(
        level=3, dict_data=d, write_checksum=False, write_content_size=True
    ).compress(raw)
    payload = (xof(codec) if codec else b"") + data
    require(
        kind != 5 and len(raw) > 64 and len(payload) < len(raw), "fixture compression"
    )
    return bytes([1, 3 if d else 1, kind]) + payload


def pack(repo, suffix, members, *, alg=1, codecs=None):
    """Emit the frames in fixture order and the index in digest order."""
    data = bytearray()
    index = []
    category = 2 if members[0][1] in (3, 4, 5) else 1
    for (algorithm, mid), kind, raw in members:
        require(algorithm == alg, "fixture member hash")
        frame = encoded_frame(kind, raw, (codecs or {}).get(mid))
        index.append((mid, struct.pack("<QIIB", len(data), len(frame), len(raw), kind)))
        data.extend(frame)
    offset = len(data)
    index.sort()
    counts = [0] * 256
    for mid, _ in index:
        counts[mid[0]] += 1
    data.extend(struct.pack("<256I", *accumulate(counts)))
    data.extend(b"".join(k for k, _ in index))
    data.extend(b"".join(v for _, v in index))
    size = len(data) - offset
    checksum = xof(data)
    data.extend(
        struct.pack(
            "<8s4BIQQ32s",
            b"WVNPACK1",
            category,
            1,
            alg,
            0,
            len(index),
            offset,
            size,
            checksum,
        )
    )
    folder, ext = ("trees", "wtpack") if category == 1 else ("data", "wdpack")
    key = f"packs/{repo}/{folder}/{checksum.hex()}-{suffix if len(suffix) == 26 else ULID + suffix}.{ext}"
    return bytes(data), [
        key,
        repo,
        [1, checksum],
        named("widx", data[offset : offset + size], alg),
        category,
        alg,
        len(data),
        len(index),
        offset,
        size,
    ]


BASE32 = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"


def incarnation(epoch, serial):
    require(1 <= epoch < (1 << 63) - 1 and 1 <= serial < 1 << 64, "incarnation bounds")
    value = (epoch << 64) | serial
    return "".join(BASE32[(value >> i) & 31] for i in range(125, -1, -5))


def scope_tag(seeds, repo, ordinal, slot, alg=1):
    index = struct.pack(">QH", ordinal, slot)
    if repo is None:
        return named("jscope-global", index, alg)
    return named("jscope-repo", seeds[repo] + index + encode(repo), alg)


def body_input(seeds, ordinal, slot, entry):
    salt = b"" if entry[0] is None else seeds[entry[0]]
    return salt + struct.pack(">QH", ordinal, slot) + encode(entry)


def commitment(seeds, repo, root, allow, deny, alg=1):
    return named("tok-repo", seeds[repo] + root + encode([repo, allow, deny]), alg)


def directory(meta, raw):
    start, n = meta[-2:]
    return (meta[3], 16, raw[start : start + n])


def components(seeds, ordinal, entries, alg=1):
    return [
        [
            scope_tag(seeds, e[0], ordinal, i, alg),
            named("jbody", body_input(seeds, ordinal, i, e), alg),
        ]
        for i, e in enumerate(entries)
    ]


def merkle(leaves, alg=1):
    layer = [
        named("jentry", i.to_bytes(2, "big") + encode(x), alg)
        for i, x in enumerate(leaves)
    ]
    while len(layer) > 1:
        layer = [
            named("jmerkle", encode([left, right]), alg)
            for left, right in zip(layer[::2], layer[1::2])
        ] + (layer[-1:] if len(layer) % 2 else [])
    return layer[0]


@dataclass
class Fixture:
    frames: list[bytes]
    packs: list[bytes]
    manifests: list[bytes]
    queue: bytes
    check: bytes
    env: bytes
    build_check: bytes
    build_env: bytes
    pages: list[list[bytes]]
    streams: list[bytes]
    catalog: list[list]
    smoke_check: bytes
    smoke_env: bytes
    requests: dict
    extensions: dict

    def bundle(self, i):
        from .wire import decode

        def block(data, width=4):
            return len(data).to_bytes(width, "big") + data

        media = {m[0]: b for m, b in zip(self.catalog, self.packs, strict=True)}
        keys = [m[0] for page in self.pages[i] for m in decode(page, depth_limit=32)[2]]
        return (
            b"WVNBNDL1"
            + block(self.manifests[i])
            + b"".join(map(block, self.pages[i]))
            + self.streams[i]
            + b"".join(block(k.encode()) + block(media[k], 8) for k in keys)
        )


def seed_map():
    return {
        s: xof(b"wvn-repo-seed-vec-v1\0" + s.encode())
        for s in ("acme", "payroll", "web")
    }


def signed_branch(fixture, start, tail, media, requests, alice, primary, standby=None):
    """Keep the original authenticated prefix, sign the suffix and its four projections."""
    seeds = seed_map()
    from .core_wire import canonical

    log = fixture.frames[:start]
    parts = []
    for ordinal, raw in enumerate(log):
        envelope = canonical(raw)
        parts.append(
            (envelope[:3], envelope[3], components(seeds, ordinal, envelope[3]))
        )
    header = named("jframe", parts[-1][0][0])
    for clock, entries in tail:
        ordinal = len(log)
        leaves = components(seeds, ordinal, entries)
        epoch, owner, key = (
            (1, "node_primary", primary)
            if ordinal < 15 or standby is None
            else (2, "node_standby", standby)
        )
        args = key.signed(
            "jframe-sig",
            [1, ordinal, header, epoch, owner, clock, len(entries), merkle(leaves)],
        )
        header = named("jframe", args[0])
        log.append(encode([*args, entries]))
        parts.append((args, entries, leaves))
    added, retired, tomb = {}, {}, []
    for n, (_, entries, _) in enumerate(parts):
        for r, t, b in entries:
            if t in (10, 14, 20, 21):
                for m in b[{10: 7, 14: 5, 20: 1, 21: 4}[t]]:
                    added[m[0]] = m
            if t == 20:
                tomb.extend([r, d, n] for d in b[0])
            if t in (20, 21):
                for st in b[2 if t == 20 else 5]:
                    retired[st[1]] = st
    live = [added[k] for k in sorted(added.keys() - retired.keys())]
    out = replace(
        fixture,
        frames=log,
        catalog=list(added.values()),
        packs=[media[k] for k in added],
        manifests=[],
        pages=[],
        streams=[],
        requests=requests,
        extensions={},
    )
    for repo in (None, *seeds):
        pack_rows = [m for m in live if repo in (None, m[1])]
        reds = [r for r in tomb if repo in (None, r[0])]
        refs = [s for s in retired.values() if repo in (None, s[0])]
        data = encode([1, 0, pack_rows, reds, refs])
        out.pages.append([data])
        summary = [
            1,
            incarnation(1, 9001),
            repo,
            tail[-1][0],
            len(log),
            header,
            len(pack_rows),
            len(reds),
            len(refs),
            [named("bundle-page", data)],
        ]
        out.manifests.append(encode(alice.signed("bundle", summary)))
        buf = bytearray()
        for args, entries, leaves in parts:
            items = [
                [0, e] if repo is None or e[0] in (None, repo) else [1, d]
                for e, d in zip(entries, leaves, strict=True)
            ]
            raw = encode([*args, items])
            buf.extend(struct.pack(">I", len(raw)) + raw)
        out.streams.append(bytes(buf))
    return out


def history(tool: str, temp: Path):
    """Emit the stored bytes independently, including zstd, then sign each record."""
    alice, iss, bob = [
        FixtureKey(tool, temp, 2, s)
        for s in ("alice_root", "issuer_main", "bob_initial_slh")
    ]
    primary, standby, lead, runner, rotated = [
        FixtureKey(tool, temp, 1, s)
        for s in (
            "node_primary_mldsa",
            "node_standby_mldsa",
            "bob_rotated_mldsa",
            "runner_1_mldsa",
            "runner_1_rot_mldsa",
        )
    ]
    user = "usr_alice"
    seeds = seed_map()
    catalog, packs, frames, raw_frames, tips = [], [], [], [], []

    def op(tag, data, key, time, *, signer=alice, who=user):
        return [
            signer.signed(
                "op-sign", [1, 1, who, "idem_" + key, time, 5000, [tag, data]]
            )
        ]

    requests = {}

    def req(code, *fields):
        idem = "idem_" + code
        raw = encode([1, *fields, idem])
        require(idem not in requests, "fixture duplicate request")
        requests[idem] = raw
        return [idem, named("req", raw)]

    def caller(repo, tag, code, *fields, identity=user, signer=alice):
        key, d = req(code, *fields)
        raw = encode([1, repo, tag, identity, identity, key, d])
        return [
            identity,
            identity,
            key,
            d,
            [0, [signer.kid, signer.sign("caller-auth", raw)]],
        ]

    def add(clock, entries):
        o = len(frames)
        parts = components(seeds, o, entries)
        ep, node, key = (
            (2, "node_standby", standby)
            if entries[0][1] == 1
            else (1, "node_primary", primary)
        )
        header = [
            1,
            o,
            tips[-1] if o else None,
            ep,
            node,
            clock,
            len(parts),
            merkle(parts),
        ]
        args = key.signed("jframe-sig", header)
        tips.append(named("jframe", args[0]))
        frames.append(encode([*args, entries]))
        raw_frames.append((args, entries, parts))

    directories = {}
    inventories = {}
    codecs = {}

    def store(repo, serial, *members):
        ordered = sorted(members, key=lambda e: e[0][1])
        raw, meta = pack(repo, incarnation(1, serial), ordered, codecs=codecs)
        packs.append(raw)
        catalog.append(meta)
        inventories[meta[0]] = {row[0][1]: row for row in ordered}
        directories[meta[0]] = [repo, meta[0], meta[4], meta[5], meta[3]]
        return meta

    def member(kind, domain, body):
        raw = encode(body)
        return named(domain, raw), kind, raw

    add(
        1000,
        [
            [
                None,
                0,
                [
                    user,
                    0,
                    alice.kid,
                    alice.vk,
                    "iss_main",
                    iss.kid,
                    iss.vk,
                    "node_primary",
                    primary.kid,
                    primary.vk,
                ],
            ]
        ],
    )
    add(
        1010,
        [
            *[
                [r, 2, op(2, [r, 1, seeds[r]], label, 1005)]
                for r, label in zip(seeds, ["r_acme", "r_pay", "r_web"], strict=True)
            ],
            [
                None,
                3,
                op(3, ["usr_bob", 0, "usr_bob", [bob.kid, bob.vk]], "p_bob", 1005),
            ],
            [
                None,
                5,
                op(5, [1, ["node_standby", standby.kid, standby.vk]], "n_stby", 1005),
            ],
            [
                None,
                6,
                op(6, ["run_1", runner.kid, runner.vk, "linux", 1], "run1", 1005),
            ],
        ],
    )
    add(
        1020,
        [
            [
                r,
                7,
                op(
                    7,
                    [1, [True, r, "run_1"]] if job else [0, [True, r, "usr_bob", 2]],
                    ("rr_" if job else "lead_") + r[0],
                    1015,
                ),
            ]
            for job in (False, True)
            for r in ("acme", "payroll")
        ],
    )
    add(
        1030,
        [
            [
                None,
                4,
                op(
                    4,
                    [[kind, who], [new.kid, new.vk], None],
                    label,
                    1025,
                    signer=old,
                    who=who,
                ),
            ]
            for kind, who, new, label, old in [
                (0, "usr_bob", lead, "rot_bob", bob),
                (2, "run_1", rotated, "rot_run", runner),
            ]
        ],
    )

    def salted(label, *fields):
        return encode([1, xof(b"wvn-erase-salt-vec-v1\0" + label.encode()), *fields])

    trace = salted("trace_secret_1", b"ACCIDENTAL_SECRET_TRACE_PAYLOAD\n")
    main = b"fn main() {}\n"
    blob = digest(main)
    empty = member(1, "tree", [1, False, False, []])
    env_map = salted("env_map_acme_1", {"WVN_CANDIDATE_DIR": "$WVN_RUN_DIR/work"})
    checks, envs = [], []
    names = ["rust:compile", "release:mobile", "smoke:boot"]
    for i, argv in enumerate(
        [
            ["cargo", "check"],
            ["cargo", "build", "--release"],
            ["cargo", "test", "--test", "smoke"],
        ]
    ):
        strict = i != 1
        checks.append(
            member(
                11,
                "check-spec",
                [
                    1,
                    names[i],
                    argv,
                    strict,
                    False,
                    False,
                    strict,
                    {},
                    ["**/*.rs"] if strict else [],
                    1 if i == 2 else None,
                    0,
                ],
            )
        )
        envs.append(
            member(
                12,
                "env-fp",
                [
                    1,
                    argv,
                    digest(env_map),
                    digest(b"rustc-1.92.0"),
                    digest(b"sandbox-linux-v1"),
                    [],
                ],
            )
        )

    # Policy inputs are committed at 4. Never infer the allowed digests
    # or the acceptable platform from the later submitted observations.
    configured = {
        name: [
            check[0],
            "linux",
            1,
            ["default"],
            [env[0]],
            None,
            1 if name == "smoke:boot" else None,
        ]
        for name, check, env in zip(names, checks, envs, strict=True)
    }
    policy = member(
        13,
        "policy",
        [
            1,
            [0],
            1,
            [],
            [],
            configured,
            {},
            {
                "main": [
                    True,
                    True,
                    8,
                    4,
                    1,
                    [0, 1, 2],
                    True,
                    True,
                    ["rust:compile"],
                    ["rust:compile"],
                    ["ast:markdown_docs_only"],
                ]
            },
            {"ios": [["main"], "release:mobile", ["smoke:boot"], 0]},
            [],
            [],
        ],
    )

    def author(thread, task="app-1", who=user):
        return [who, 0, who, None, None, thread, None, task]

    bootstrap = member(
        13,
        "policy",
        [
            1,
            [0],
            1,
            [],
            [],
            {},
            {},
            {"main": [False, False, 8, 4, 0, [0, 1, 2], False, False, [], [], []]},
            {},
            [],
            [],
        ],
    )
    description = salted(
        "desc_acme_1", "init main.rs, lib.rs, .wvn/policy.cbor, and 300k asset"
    )
    diagnostic = salted(
        "diag_neg_1", "error: missing main.rs entry point in candidate root\n"
    )
    prose = salted(
        "prose_acme_1",
        "Initialize Acme entry point and branch policy",
        ["cargo check exits 0"],
        [
            [
                "layout",
                ".wvn/policy.cbor + main.rs + lib.rs + chunked asset.bin",
                "exercises kinds 1..16",
            ]
        ],
        ["zero external deps"],
    )
    line = b"pub fn service_handler(ctx: &Context) -> Result<(), Error> { Ok(()) }\n"
    dictionary, library = 20 * line, 40 * line
    codecs[digest(library)[1]] = dictionary
    codecs[policy[0][1]] = b""
    asset = b"".join(
        xof(b"wvn-cdc-vec-8-" + i.to_bytes(4, "little"), 1024) for i in range(293)
    )[:300000]
    chunks = [asset[:294263], asset[294263:]]
    manifest = member(
        2,
        "chunk-manifest",
        [1, digest(asset), len(asset), [[digest(c), len(c)] for c in chunks]],
    )

    def data_set(whole, kind=3):
        return [(digest(raw), kind, raw) for raw in whole]

    payload = (
        data_set([policy[2], env_map, main, description, prose, diagnostic, library])
        + data_set([dictionary], 5)
        + data_set(chunks, 4)
    )
    payroll = b"band_1=100\n"
    note = salted("prose_pay_1", "Seed payroll bands", ["bands.txt present"], [], [])

    def publish(r, change_id, files, credit):
        acme = r == "acme"
        members = payload + data_set([trace]) if acme else data_set([payroll, note])
        dp = store(r, 1 if acme else 5, *members)
        rows = []
        changes = {}
        for name, value in sorted(files.items()):
            d = digest(value)
            large = len(value) > 262144
            attr = [d, manifest[0] if large else d, large, False, len(value)]
            rows.append([name, [0, attr]])
            changes[name] = [0, [*attr, None, None]]
        if acme:
            attr = [digest(policy[2]), digest(policy[2]), False, False, len(policy[2])]
            changes[".wvn/policy.cbor"] = [0, [*attr, None, None]]
            child = member(1, "tree", [1, False, False, [["policy.cbor", [0, attr]]]])
            rows.insert(0, [".wvn", [2, [child[0], False, False]]])
        t = member(1, "tree", [1, False, False, rows])
        intent_object = (
            [1, digest(prose), [["wvn", "app-1"]], digest(trace)]
            if acme
            else [1, digest(note), [], None]
        )
        intent = member(7, "intent", intent_object)
        page = member(15, "fc-page", [1, 0, changes])
        delta = [1, [page[0]]] if acme else [0, changes]
        desc = digest(description) if acme else None
        rev = member(
            6,
            "rev",
            [
                1,
                r,
                change_id,
                None,
                [],
                delta,
                t[0],
                intent[0],
                True,
                1,
                desc,
                credit,
                1210,
            ],
        )
        tp = store(
            r,
            4 if acme else 6,
            t,
            intent,
            rev,
            *([policy, empty, manifest, page, child] if acme else [bootstrap]),
        )
        sender = caller(
            r,
            10,
            "pub_" + r[0],
            r,
            change_id,
            rev[0],
            t[0],
            intent[0],
            [],
            [rev[0]],
            1,
            identity=credit[0],
            signer=lead if acme else alice,
        )
        return [
            r,
            10,
            [change_id, rev[0], t[0], intent[0], [], [rev[0]], 1, [dp, tp], *sender],
        ]

    a = publish(
        "acme",
        "chg_1",
        {"asset.bin": asset, "lib.rs": library, "main.rs": main},
        author("thr_bob_1", who="usr_bob"),
    )
    p = publish(
        "payroll", "chg_pay_1", {"bands.txt": payroll}, author("thr_pay_1", None)
    )
    add(1210, [a, p])
    _, rev, tree, _ = a[2][:4]
    dp1, tp = a[2][7]

    def approval(pub, n):
        change, rev, t, _ = pub[2][:4]
        who, key = ("usr_bob", lead) if n == 2 else (user, alice)
        msg = encode(
            [
                1,
                pub[0],
                change,
                "main",
                rev,
                t,
                None,
                who,
                who,
                0,
                "thr_bob_2" if n == 2 else "thr_alice_ap",
                1220,
            ]
        )
        return [msg, [0, key.kid], key.sign("approval", msg)]

    approvals = [approval(a, 1), approval(p, 2)]

    def scope(files, whole=False):
        page = member(14, "scope-page", [1, 0, files, [[None, sorted(files)]]])
        sm = member(
            10,
            "scope",
            [1, whole, [tree if whole else page[0]], len(files), 2 if whole else 1],
        )
        return [sm] if whole else [sm, page]

    selected = scope(
        {
            name: [0, [digest(data), False, len(data)]]
            for name, data in {"main.rs": main, "lib.rs": library}.items()
        }
    )
    whole = scope(
        dict.fromkeys([".wvn/policy.cbor", "asset.bin", "lib.rs", "main.rs"]), True
    )
    absence = scope({})
    artifacts = {"app/mobile.ipa": [0, [blob, blob, False, len(main), "ipa", {}]]}

    leases = {}

    def job(n, i, t, scope_id, base=None, target=None):
        kind = 2 if i == 1 else 0
        inputs = [
            t,
            base,
            tree,
            scope_id,
            checks[i][0],
            n not in (2, 4),
            0,
            target,
            None,
            None,
        ]
        leases[n] = inputs
        key = ["acme", kind, names[i]]
        return [
            *key,
            n,
            "run_1",
            rotated.kid,
            named("job-req", encode([1, *key, *inputs])),
            1,
        ]

    def settlement(n, i, scope_members, start=0, end=0):
        s = scope_members[0][0]
        origin = job(n, i, empty[0] if n == 3 else tree, s)
        rid = None
        records = [*scope_members, checks[i]]
        if n == 3:
            outcome = [
                1,
                [
                    1,
                    empty[0],
                    None,
                    checks[i][0],
                    s,
                    None,
                    101,
                    True,
                    True,
                    0,
                    None,
                    digest(diagnostic),
                ],
            ]
        else:
            body = encode(
                [
                    1,
                    "acme",
                    rotated.kid,
                    names[i],
                    checks[i][0],
                    1,
                    "linux",
                    "default",
                    tree,
                    s,
                    None,
                    n not in (2, 4),
                    0,
                    envs[i][0],
                    0,
                    True,
                    True,
                    0 if i == 1 else 1,
                    artifacts if i == 1 else {},
                    None,
                    start,
                    end,
                    None,
                ]
            )
            rid = named("receipt", body)
            outcome = [0, [body, rotated.sign("receipt", body)]]
            records.extend([envs[i], (rid, 9, encode(outcome[1]))])
        msg = encode([1, origin, leases[n], outcome])
        sid = named("settlement", msg)
        evidence = store(
            "acme",
            n + 6,
            *records,
            (sid, 8, encode([msg, rotated.sign("settlement", msg)])),
        )
        return [sid, origin, outcome[0], rid, None, [evidence]]

    strict = settlement(1, 0, selected, 1240, 1255)
    parity = settlement(2, 0, whole, 1242, 1256)
    negative = settlement(3, 0, absence)
    build = settlement(4, 1, whole, 1305, 1318)
    smoke = settlement(5, 2, selected, 1345, 1352)
    add(
        1220,
        [
            [r, 12, [approval, *req("app_" + r[0], r, approval)]]
            for r, approval in zip(("acme", "payroll"), approvals, strict=True)
        ]
        + [["acme", 13, [parity[1], leases[2]]]],
    )
    add(1260, [["acme", 14, b] for b in (strict, parity, negative)])
    controls = [
        "rust:compile",
        checks[0][0],
        "linux",
        1,
        rev,
        tree,
        strict[3],
        parity[3],
        negative[0],
        empty[0],
        "missing main.rs",
    ]
    add(
        1275,
        [
            [
                "acme",
                15,
                [
                    *controls,
                    [dp1, tp, *strict[5], *parity[5], *negative[5]],
                    *caller("acme", 15, "qs", "acme", *controls),
                ],
            ]
        ],
    )
    group = incarnation(1, 7001)
    windows = []
    for pub, approval in zip([a, p], approvals, strict=True):
        r = pub[0]
        c, v, t, intent = pub[2][:4]
        pins = pub[2][7] + (strict[5] if r == "acme" else [])
        item = [c, approval, v, None, t, None, intent, 1290, True]
        window = [
            r,
            "main",
            None,
            None,
            (policy if r == "acme" else bootstrap)[0],
            [item],
            [strict[3]] if r == "acme" else [],
            [],
            [],
            pins,
            None,
            None,
        ]
        windows.append(
            [
                r,
                17,
                [
                    group,
                    window,
                    *caller(
                        r, 17, "land_" + r[0], r, group, *window[1:9], *window[10:]
                    ),
                ],
            ]
        )
    add(1290, windows)
    add(1300, [["acme", 13, [build[1], leases[4]]]])
    add(1320, [["acme", 14, build]])
    release = incarnation(1, 5001)
    bundle = [
        1,
        "acme",
        release,
        "ios",
        rev,
        tree,
        policy[0],
        build[3],
        envs[1][0],
        {"semver": "1.0.0"},
        author("thr_rel_1"),
        artifacts,
        ["smoke:boot"],
    ]
    add(
        1340,
        [
            [
                "acme",
                18,
                [
                    0,
                    [
                        bundle,
                        [dp1, tp, *build[5]],
                        *caller("acme", 18, "rel1", "acme", bundle),
                    ],
                ],
            ]
        ],
    )
    add(1355, [["acme", 14, smoke]])
    add(1365, [["acme", 18, [1, [release, 1, [smoke[3]]]]]])
    dp2 = store("acme", 2, *payload)
    keeper = store("acme", 3, directory(dp1, packs[0]))
    erase = [[digest(trace)], [dp2, keeper], [directories[dp1[0]]], 0]
    add(1410, [["acme", 20, [*erase, op(20, ["acme", *erase], "red1", 1405)]]])
    add(12000, [[None, 1, [2, "node_standby", "planned_rolling_upgrade"]]])

    active = [
        dp2,
        keeper,
        tp,
        *strict[5],
        *parity[5],
        *negative[5],
        *build[5],
        *smoke[5],
        *p[2][7],
    ]
    streams, manifests, pages = [], [], []
    active.sort(key=lambda m: m[0])
    for r in (None, *seeds):
        page = [
            1,
            0,
            [m for m in active if r in (None, m[1])],
            [["acme", digest(trace), 14]] if r in (None, "acme") else [],
            [directories[dp1[0]]] if r in (None, "acme") else [],
        ]
        pages.append([encode(page)])
        info = [
            1,
            incarnation(1, 9001),
            r,
            12000,
            len(frames),
            tips[-1],
            len(page[2]),
            len(page[3]),
            len(page[4]),
            [named("bundle-page", encode(page))],
        ]
        manifests.append(encode(alice.signed("bundle", info)))
        wire = bytearray()
        for args, entries, parts in raw_frames:
            slots = [
                [0, e] if r is None or e[0] in (None, r) else [1, p]
                for e, p in zip(entries, parts, strict=True)
            ]
            raw = encode([*args, slots])
            wire.extend(len(raw).to_bytes(4, "big") + raw)
        streams.append(bytes(wire))

    candidate = [1, b"\x86" * 32]
    s = [1, b"\x87" * 32]
    target = [
        "acme",
        "main",
        "chg_2",
        1,
        [1, b"\x85" * 32],
        candidate,
        "rust:compile",
        checks[0][0],
        s,
        None,
        6,
    ]
    failure = [
        1,
        candidate,
        tree,
        checks[0][0],
        s,
        target,
        101,
        True,
        True,
        0,
        None,
        digest(diagnostic),
    ]
    queue = encode([1, job(6, 0, candidate, s, tree, target), leases[6], [1, failure]])
    fixture = Fixture(
        frames,
        packs,
        manifests,
        queue,
        checks[0][2],
        envs[0][2],
        checks[1][2],
        envs[1][2],
        pages,
        streams,
        catalog,
        checks[2][2],
        envs[2][2],
        requests,
        {},
    )

    # Rebuild from the last shared prefix. All suffix headers and manifest
    # signatures are new. No decision is copied from a published verdict.
    def branch(label, start, tail, media, requests):
        fixture.extensions[label] = signed_branch(
            fixture, start, tail, media, requests, alice, primary, standby
        )

    archive = {m[0]: b for m, b in zip(catalog, packs, strict=True)}
    # Cold delegated access, including both holder public keys.
    head = FixtureKey(tool, temp, 1, "agent_rev_holder")
    holder = FixtureKey(tool, temp, 1, "sub_agent_holder")
    root_id = bytes([32]) * 16

    def grant(
        signer, dest, token, parents, actor, thread, repos, allow, deny, begin, end
    ):
        tags = [commitment(seeds, "acme", root_id, [allow], [deny])]
        if "payroll" in repos:
            tags.append(
                commitment(seeds, "payroll", root_id, [None], ["services/payroll/keys"])
            )
            tags.sort(key=encode)
        raw = encode(
            [
                1,
                token,
                parents,
                signer.kid,
                [dest.kid, dest.vk],
                actor,
                0,
                user,
                "codex",
                thread,
                tags,
                43 if parents else 2047,
                begin,
                end,
            ]
        )
        return [raw, signer.sign("cap-token", raw)]

    chain = [
        grant(
            iss,
            head,
            root_id,
            [],
            "agt_rev",
            "thr_rev_1",
            ["acme", "payroll"],
            "src",
            "src/keys/prod",
            1000,
            100000,
        ),
        grant(
            head,
            holder,
            bytes([33]) * 16,
            [root_id],
            "agt_sub",
            "thr_sub_1",
            ["acme"],
            "src/ui",
            "src/keys",
            1100,
            90000,
        ),
    ]
    claim = encode(
        [
            1,
            "acme",
            "chg_1",
            "main",
            rev,
            tree,
            None,
            "agt_sub",
            user,
            0,
            "thr_sub_1",
            1220,
        ]
    )
    openings = [[["src"], ["src/keys/prod"]], [["src/ui"], ["src/keys"]]]
    vote = [claim, [1, [chain, openings]], holder.sign("approval", claim)]
    rewritten = deepcopy([entries for _, entries, _ in raw_frames[5:9]])
    other = dict(requests)
    other["idem_app_a"] = encode([1, "acme", vote, "idem_app_a"])
    rewritten[0][0][2] = [vote, "idem_app_a", named("req", other["idem_app_a"])]
    fields = rewritten[3][0][2]
    fields[1][5][0][1] = vote
    other["idem_land_a"] = encode(
        [1, "acme", group, *fields[1][1:9], *fields[1][10:], "idem_land_a"]
    )
    fields[2:4] = ["agt_sub", user]
    fields[5] = named("req", other["idem_land_a"])
    fields[6] = [
        1,
        [
            chain,
            openings,
            holder.sign("caller-auth", encode([1, "acme", 17, *fields[2:6]])),
        ],
    ]
    branch(
        "delegated",
        5,
        list(zip((1220, 1260, 1275, 1290), rewritten, strict=True)),
        archive,
        other,
    )

    # Chained erasure. Only the authenticated directory is available in
    # the final bundle for either of the first two DataPack incarnations.
    keep = [x for x in payload if x[2] not in (description, prose)]
    raw3, dp3 = pack(
        "acme", incarnation(2, 12), sorted(keep, key=lambda x: x[0][1]), codecs=codecs
    )
    aux, tp2 = pack("acme", incarnation(2, 13), [directory(dp2, archive[dp2[0]])])
    erasure = [
        [digest(description), digest(prose)],
        [dp3, tp2],
        [directories[dp2[0]]],
        2,
    ]
    signed = alice.signed(
        "op-sign", [1, 2, user, "idem_red2", 12050, 20000, [20, ["acme", *erasure]]]
    )
    branch(
        "erasure",
        16,
        [(12100, [["acme", 20, [*erasure, [signed]]]])],
        {**archive, dp3[0]: raw3, tp2[0]: aux},
        requests,
    )

    # One physical union over all three controls. Sharing a later Pack
    # never grants a settlement access to a sibling's earlier evidence.
    old = [*strict[5], *parity[5], *negative[5]]
    union = {key: item for m in old for key, item in inventories[m[0]].items()}
    for m in old:
        union[m[3][1]] = directory(m, archive[m[0]])
    cb, meta = pack("acme", incarnation(2, 14), [union[k] for k in sorted(union)])
    consolidation = [
        "sys.packs",
        1,
        "consolidate/1",
        b"",
        [meta],
        [directories[m[0]] for m in old],
        "idem_cons_1",
        None,
    ]
    branch(
        "consolidated",
        16,
        [(12100, [["acme", 21, consolidation]])],
        {**archive, meta[0]: cb},
        requests,
    )
    # A logged, signed NeverStarted tombstone precedes every replacement.
    # This fork starts at the same epoch takeover as the other suffixes.
    operation = digest(b"ext-deploy-op-1")
    inputs = [
        tree,
        None,
        tree,
        whole[0][0],
        checks[1][0],
        False,
        0,
        None,
        operation,
        None,
    ]
    key = ["acme", 3, "deploy:prod"]
    first = [
        *key,
        91,
        "run_1",
        rotated.kid,
        named("job-req", encode([1, *key, *inputs])),
        2,
    ]
    retry = [*key, 92, *first[4:]]
    msg = encode([1, first, inputs, [3, [1, 12060, True]]])
    sid = named("settlement", msg)
    members = [
        (sid, 8, encode([msg, rotated.sign("settlement", msg)])),
        whole[0],
        checks[1],
    ]
    data, proof = pack(
        "acme", incarnation(2, 18), sorted(members, key=lambda x: x[0][1])
    )
    branch(
        "retry",
        16,
        [
            (12050, [["acme", 13, [first, inputs]]]),
            (12070, [["acme", 14, [sid, first, 3, None, None, [proof]]]]),
            (12090, [["acme", 13, [retry, inputs]]]),
        ],
        {**archive, proof[0]: data},
        requests,
    )
    return fixture
