"""Cross-reader checks on deterministic PS-WIRE-VEC records.

These checks consume the fixture's bytes without using its constructors,
Pack encoder, Merkle builder, signature generator, or server implementation.
The signature oracle receives only exact OpenSSL observations.
"""

from collections import Counter
import struct
import subprocess
from . import core_wire as w
from .protocol_vectors import DOMAINS
from .log_fixtures import SPKI, xof
from .wire import encode, require


def h(domain, payload):
    """The published histories use algorithm 1 throughout."""
    return [1, xof(b"wvn-" + domain.encode("ascii") + b"-v1\x00" + payload)]


def ih(domain, raw):
    return h(domain, raw)[1]


class Signatures:
    def __init__(self, tool, temp):
        self.tool = tool
        self.key = temp / "verify.der"
        self.payload = temp / "verify.msg"
        self.sig = temp / "verify.sig"
        self.vks = {}
        self.count = Counter()
        self.observed = []

    def enroll(self, kid, vk):
        require(
            w.verifying_key(vk)
            and kid == h("pubkey", encode(vk))
            and kid[1] not in self.vks,
            "key binding",
        )
        self.vks[kid[1]] = vk

    def verify(self, domain, body, kid, sig):
        require(
            w.digest(kid) and kid[0] == 1 and kid[1] in self.vks, "unknown test signer"
        )
        alg, public = self.vks[kid[1]]
        require(w.signature(sig) and sig[0] == alg, "signature family")
        self.key.write_bytes(SPKI[alg] + public)
        self.payload.write_bytes(f"wvn-{domain}-v1\0".encode() + body)
        self.sig.write_bytes(sig[1])
        result = subprocess.run(
            [
                self.tool,
                "pkeyutl",
                "-verify",
                "-pubin",
                "-keyform",
                "DER",
                "-inkey",
                self.key,
                "-rawin",
                "-in",
                self.payload,
                "-sigfile",
                self.sig,
            ],
            capture_output=True,
            timeout=60,
        )
        require(result.returncode == 0, "signature invalid")
        self.count[domain] += 1
        kind = DOMAINS.index(domain)

        vk = encode(self.vks[kid[1]])
        key_input = [1, b"wvn-pubkey-v1\0" + vk, kid[1]]
        actual = [alg, public, b"", self.payload.read_bytes(), sig[1], True]
        self.observed.append((kind, [kid, vk, encode(sig), body, key_input, actual]))


def unpack_frame(frame, kind, plain, width, dictionaries):
    require(len(frame) >= 3 and frame[0] == 1 and frame[2] == kind, "frame prefix")
    flag, payload = frame[1], frame[3:]
    if flag == 0:
        require(len(payload) == plain, "raw span")
        return payload, None
    require(
        flag in (1, 3) and kind != 5 and plain > 64 and len(payload) < plain,
        "codec rule",
    )
    import zstandard as zstd

    raw_dict = None
    if flag == 3:
        raw_dict = dictionaries.get(payload[:width])
        require(raw_dict is not None, "missing RawDict0")
        payload = payload[width:]
    require(
        len(payload) >= 5
        and payload[:4] == bytes.fromhex("28b52ffd")
        and payload[4] >> 6 < 3,
        "zstd width",
    )
    header = zstd.get_frame_parameters(payload)
    require(
        header.content_size == plain and header.window_size <= 8388608, "zstd bounds"
    )
    d = (
        None
        if raw_dict is None
        else zstd.ZstdCompressionDict(raw_dict, dict_type=zstd.DICT_TYPE_RAWCONTENT)
    )
    data = zstd.ZstdDecompressor(dict_data=d, max_window_size=8192).decompress(
        payload, max_output_size=plain, allow_extra_data=False
    )
    require(len(data) == plain, "decoded span")
    return data, [raw_dict, payload, plain, len(payload), data]


def directory_digest(raw, alg):
    # The footer checksum stays algorithm 1 for every repository.
    from .log_fixtures import named

    return named("widx", raw, alg)


def directory_rows(raw, category, alg, count, limit):
    """Parse an active or recovered binary directory. No payload reads."""
    require(alg in w.DIGEST_SIZES and category in (1, 2), "directory type")
    width = w.DIGEST_SIZES[alg]
    require(
        1 <= count <= 262144
        and len(raw) == 1024 + count * (width + 17)
        and limit <= 134217728,
        "directory dimensions",
    )
    fanout = struct.unpack_from("<256I", raw)
    require(fanout[-1] == count and sorted(fanout) == list(fanout), "fanout bounds")
    prior = b""
    rows = []
    for i in range(count):
        off = 1024 + width * i
        mid = raw[off : off + width]
        lower = fanout[mid[0] - 1] if mid[0] else 0
        require(lower <= i < fanout[mid[0]] and prior < mid, "widx order")
        prior = mid
        pos, size, plain, kind = struct.unpack_from(
            "<QIIB", raw, 1024 + count * width + 17 * i
        )
        require(
            (kind in w.MEMBERS or kind == 16) if category == 1 else kind in (3, 4, 5),
            "pack role",
        )
        require(pos <= limit and 3 <= size <= limit - pos, "frame range")
        cap = {
            1: 50 << 20,
            6: 50 << 20,
            14: 32 << 20,
            15: 32 << 20,
            16: 24 << 20,
            3: 262144,
            5: 65536,
        }.get(kind, 4 << 20)
        require(plain <= cap and (kind != 4 or plain > 0), "kind limit")
        rows.append((mid, kind, pos, size, plain))
    cursor = 0
    for _, _, pos, size, _ in sorted(rows, key=lambda row: row[2]):
        require(pos == cursor, "widx gap")
        cursor += size
    require(cursor == limit, "widx tail")
    return rows


def retired_directory(meta, ref, raw):
    name, repo, _, wid, category, alg, _, count, limit, length = meta
    require(
        w.pack(meta)
        and w.retired_ref(ref)
        and ref == [repo, name, category, alg, wid]
        and len(raw) == length
        and directory_digest(raw, alg) == wid,
        "retired index binding",
    )
    return [
        (alg, mid, k) for mid, k, *_ in directory_rows(raw, category, alg, count, limit)
    ]


def index(raw, *, codec=None, dictionaries=None):
    """Decode and check a *raw fixture* Pack independently of its builder."""
    require(len(raw) >= 64, "short pack")
    magic, pk, version, alg, res, n, off, length, checksum = struct.unpack(
        "<8sBBBBIQQ32s", raw[-64:]
    )
    require(
        (magic, version, res) == (b"WVNPACK1", 1, 0)
        and pk in (1, 2)
        and alg in w.DIGEST_SIZES,
        "footer",
    )
    width = w.DIGEST_SIZES[alg]
    require(
        1 <= n <= 262144
        and off <= min(len(raw) - 64, 134217728)
        and len(raw) - 64 - off == length == 1024 + n * (17 + width),
        "widx bounds",
    )
    require(xof(raw[:-64]) == checksum, "pack digest")
    columns = raw[off:-64]
    members = {}
    calls = []
    local = dict(dictionaries or {})
    rows = []
    for mid, kind, pos, size, plain in directory_rows(columns, pk, alg, n, off):
        frame = raw[pos : pos + size]
        if kind == 5:
            require(frame[1] == 0, "raw dictionary")
            local[mid] = frame[3:]
        rows.append((mid, kind, plain, frame))

    for mid, kind, plain, frame in rows:
        data, call = unpack_frame(frame, kind, plain, width, local)
        if call is not None:
            calls.append(call)
        domain = {
            1: "tree",
            2: "chunk-manifest",
            6: "rev",
            7: "intent",
            8: "settlement",
            9: "receipt",
            10: "scope",
            11: "check-spec",
            12: "env-fp",
            13: "policy",
            14: "scope-page",
            15: "fc-page",
            16: "widx",
        }.get(kind)
        preimage = data
        if kind in (8, 9):
            signed = w.canonical(data)
            require(
                (w.signed_settlement if kind == 8 else w.signed_receipt)(signed),
                "signed evidence",
            )
            preimage = signed[0]
        if kind in w.MEMBERS:
            limit = (50 if kind in (1, 6) else 32 if kind in (14, 15) else 4) << 20
            require(plain <= limit, "structural length")
            require(w.MEMBERS[kind](w.canonical(data)), "record kind " + str(kind))
        prefix = b"" if domain is None else f"wvn-{domain}-v1\0".encode()
        target = prefix + preimage
        if alg == 1:
            expected = xof(target)
        else:
            import hashlib

            expected = hashlib.new({2: "sha384", 3: "sha512"}[alg], target).digest()
        require(expected == mid, "member id")
        members[(alg, mid, kind)] = data
    if codec is not None:
        codec.extend(calls)
    return [
        [1, checksum],
        directory_digest(columns, alg),
        pk,
        alg,
        len(raw),
        n,
        off,
        length,
    ], members


def physical(meta):
    key, repo, (_, checksum), _, category = meta[:5]
    folder, ext = ("trees", "wtpack") if category == 1 else ("data", "wdpack")
    prefix = f"packs/{repo}/{folder}/{checksum.hex()}-"
    suffix = "." + ext
    body = key[len(prefix) : -len(suffix)]
    require(
        key == prefix + body + suffix and w.ulid(body) and meta[2][0] == 1,
        "catalog path",
    )
    x = 0
    for ch in body:
        x = x * 32 + "0123456789ABCDEFGHJKMNPQRSTVWXYZ".index(ch)
    return divmod(x, 1 << 64)


def read_stream(raw, count):
    pos = 0
    for _ in range(count):
        require(pos + 4 <= len(raw), "stream prefix")
        n = int.from_bytes(raw[pos : pos + 4], "big")
        pos += 4
        require(0 < n <= len(raw) - pos, "stream length")
        fields = w.canonical(raw[pos : pos + n])
        pos += n
        require(
            w.row(
                w.nested(w.header, 4096),
                w.digest,
                w.signature,
                w.array(w.choice(w.entry, w.row(w.digest, w.digest)), 1, 64),
            )(fields),
            "stream shape",
        )
        yield fields
    require(pos == len(raw), "stream tail")


def read_pages(raw, pages):
    outer = w.canonical(raw)
    require(
        w.row(w.nested(w.manifest, 16 << 20), w.digest, w.signature)(outer),
        "manifest shape",
    )
    info = w.canonical(outer[0])
    _, _, repo, _, _, _, np, nr, ns, ids = info
    packs = {}
    redactions = []
    retired_refs = {}
    require(len(ids) == len(pages), "number of pages")
    for i, buf in enumerate(pages):
        page = w.canonical(buf)
        require(
            w.bundle_page(page) and page[1] == i and h("bundle-page", buf) == ids[i],
            "meta page",
        )
        for m in page[2]:
            require(
                m[0] not in packs and repo in (None, m[1]), "foreign or duplicate Pack"
            )
            packs[m[0]] = m
        for r in page[3]:
            require(repo in (None, r[0]), "foreign redaction")
            redactions.append(r)
        for s in page[4]:
            require(
                repo in (None, s[0]) and s[1] not in retired_refs and s[1] not in packs,
                "retired key",
            )
            retired_refs[s[1]] = s
    require(
        packs.keys().isdisjoint(retired_refs)
        and (np, nr, ns) == (len(packs), len(redactions), len(retired_refs)),
        "bundle totals",
    )
    return info, packs, redactions, retired_refs, outer


def header_root(slots, seeds, ordinal, repo=None, hash_value=h):
    """Use the verified repository seed for *every* slot, including pre-creation slots."""
    leaves = []
    for i, (tag, value) in enumerate(slots):
        location = ordinal.to_bytes(8, "big") + i.to_bytes(2, "big")

        def scoped(name):
            if name is None:
                return hash_value("jscope-global", location)
            return hash_value("jscope-repo", seeds[name] + location + encode(name))

        if tag == 1:
            require(repo is not None, "foreign stub in full history")
            scope, body = value
            require(scope != scoped(None), "global stub")
            require(scope != scoped(repo), "local stub")
        else:
            require(
                tag == 0 and (repo is None or value[0] in (None, repo)),
                "outside filter",
            )
            scope = scoped(value[0])
            salt = b"" if value[0] is None else seeds[value[0]]
            body = hash_value("jbody", salt + location + encode(value))
        leaves.append(hash_value("jentry", location[-2:] + encode([scope, body])))
    require(0 < len(leaves) <= 64, "slot count")
    while len(leaves) > 1:
        leaves = [
            hash_value("jmerkle", encode(leaves[i : i + 2]))
            if i + 1 < len(leaves)
            else leaves[i]
            for i in range(0, len(leaves), 2)
        ]
    return leaves[0]


def declared_seeds(frames, repo):
    seeds = {}
    for *_, slots in frames:
        for tag, e in slots:
            if tag == 0 and e[1] == 2:
                r, _, seed = w.canonical(e[2][0][0])[-1][1]
                require(
                    r == e[0] and r not in seeds and repo in (None, r),
                    "creation disclosure",
                )
                seeds[r] = seed
    require(repo is None or repo in seeds, "absent creation")
    return seeds


def slots_for_history(frames):
    for raw in frames:
        f = w.canonical(raw)
        require(w.shape(f), "signed frame")
        yield [*f[:3], [[0, e] for e in f[3]]]


def disclose(slots):
    return [v for tag, v in slots if tag == 0]


def inspect_stream(fixture, i, authority, tips, actions):
    """Check all four streams against both an anchor and a raw-store projection."""
    info, packs, redactions, retired_refs, signed = read_pages(
        fixture.manifests[i], fixture.pages[i]
    )
    repo = (None, "acme", "payroll", "web")[i]
    require(info[2] == repo and info[4:6] == [len(tips), tips[-1]], "bundle cut")
    require(signed[1] == authority.admin, "test manifest signer")
    authority.crypto.verify("bundle", signed[0], signed[1], signed[2])
    frames = list(read_stream(fixture.streams[i], info[4]))
    seeds = declared_seeds(frames, repo)
    for n, (raw, kid, sig, slots) in enumerate(frames):
        head = w.canonical(raw)
        require(
            h("jframe", raw) == tips[n] and head[1] == n and head[6] == len(slots),
            "disclosed header",
        )
        require([raw, kid, sig] == actions[n][:3], "same verified signature")
        require(header_root(slots, seeds, n, repo) == head[7], "bundle root")
        for (flag, original), (tag, value) in zip(actions[n][-1], slots, strict=True):
            shown = repo is None or original[0] in (None, repo)
            require(flag == 0 and tag == int(not shown), "disclosure mask")
            if shown:
                require(encode(original) == encode(value), "disclosed entry")
    wanted = {k: m for k, m in authority.catalog.items() if repo in (None, m[1])}
    require(packs == wanted, "active catalog projection")
    require(
        retired_refs
        == {k: s for k, s in authority.retired_refs.items() if repo in (None, s[0])},
        "retired catalog projection",
    )
    require(
        redactions == [r for r in authority.redactions if repo in (None, r[0])],
        "redaction projection",
    )
    return frames, seeds
