"""Executable checks for the declared Ring 0 tuple shapes.

Only fields specified in the companion are checked. A missing definition is
reported explicitly. These predicates do not authorize actions or replace the
Lean transition proofs. Unicode conformance is checked separately in Lean.
"""

from functools import partial
import re

from .unicode_data import normalized17, simple17 as simple
from .wire import Map, decode, encode, require

M = (1 << 63) - 1
MAX32 = (1 << 32) - 1
DIGEST_SIZES = {1: 32, 2: 48, 3: 64}
PUBLIC_SIZES = {1: 2592, 2: 64}
SIGNATURE_SIZES = {1: 4627, 2: 29792}


def canonical(raw):
    obj = decode(
        raw,
        depth_limit=32,
        array_limit=65536,
        byte_limit=len(raw),
    )

    def walk(v):
        if type(v) is str:
            require(normalized17(v), "ERR_NFC")
        if type(v) is list:
            for a in v:
                walk(a)
        if isinstance(v, Map):
            for k, val in v.items:
                walk(k)
                walk(val)

    walk(obj)
    return obj


def num(low, high):
    return lambda v: type(v) is int and low <= v <= high


def blob(low=0, high=1 << 24):
    return lambda v: type(v) is bytes and low <= len(v) <= high


def text(low=1, high=65536):
    return lambda v: (
        type(v) is str
        and low <= len(v.encode()) <= high
        and normalized17(v)
    )


def label(pattern, limit=128):
    return lambda v: text(1, limit)(v) and re.fullmatch(pattern, v) is not None


def opt(test):
    return lambda v: v is None or test(v)


def row(*tests):
    return lambda v: (
        type(v) is list
        and len(v) == len(tests)
        and all(t(f) for t, f in zip(tests, v, strict=True))
    )


def array(test, n=0, m=65536):
    return lambda v: type(v) is list and n <= len(v) <= m and all(map(test, v))


def mapping(key, val):
    return lambda v: (
        isinstance(v, Map)
        and len(v.items) <= 65536
        and all(key(k) and val(x) for k, x in v.items)
    )


def choice(*tests):
    return lambda v: (
        row(num(0, len(tests) - 1), lambda _: True)(v) and tests[v[0]](v[1])
    )


def tagged(sizes, v):
    return (
        row(lambda x: type(x) is int and x in sizes, blob())(v)
        and len(v[1]) == sizes[v[0]]
    )


def flag(v):
    return type(v) is bool


def path(v):
    return (
        text(1, 4096)(v)
        and "\0" not in v
        and all(
            s not in ("", ".", "..") and len(s.encode()) <= 255 for s in v.split("/")
        )
    )


def path_set(names):
    """Check all paths together in semantic order. Lean pins the Unicode tables."""
    aliases = {}
    leaves = set()
    for name in sorted(names):
        parts = name.split("/")
        parent = ""
        for word in parts:
            if parent in leaves:
                return False
            key = parent, "".join(map(simple, word))
            if aliases.setdefault(key, word) != word:
                return False
            parent = word if not parent else parent + "/" + word
        if name in leaves:
            return False
        leaves.add(name)
    return True


def rules(v):
    return v == [None] or (array(path, 0, 256)(v) and sorted(v) == v and path_set(v))


def drivers(v):
    return mapping(path, row(digest, flag))(v) and path_set(key for key, _ in v.items)


def nested(test, limit):
    def ok(v):
        if not blob(1, limit)(v):
            return False
        try:
            return test(canonical(v))
        except ValueError:
            return False

    return ok


digest = partial(tagged, DIGEST_SIZES)
signature = partial(tagged, SIGNATURE_SIZES)
verifying_key = partial(tagged, PUBLIC_SIZES)
integer = num(0, M - 1)
positive = num(1, M - 1)
version = num(1, 1)
bit = num(0, 1)
u32 = num(0, MAX32)
role = num(0, 5)
word = r"(?!\.{1,2}(?:[/:]|$))[A-Za-z0-9._-]+"
segment = label(word)
slash = label(word + rf"(?:/{word})*")
scoped = label(word + rf"(?::{word})?(?:/{word})*")
ulid = label(r"[0-3][0-9A-HJKMNP-TV-Z]{25}")
idem = text(1, 256)
hash_alg = num(1, 3)
repo = opt(segment)
maybe = opt(digest)
token_id = blob(16, 16)
public_pair = row(digest, verifying_key)
pack = row(
    text(),
    segment,
    digest,
    digest,
    num(1, 2),
    hash_alg,
    integer,
    num(1, 262144),
    integer,
    integer,
)
pins = array(pack, 1, 512)
origin = row(segment, num(0, 3), scoped, positive, segment, digest, digest, positive)
target = row(
    segment,
    slash,
    segment,
    positive,
    digest,
    digest,
    scoped,
    digest,
    digest,
    maybe,
    positive,
)
irreversible = row(segment, repo, num(0, 4), slash)
artifact_meta = mapping(segment, text(0, 4096))
artifact = choice(
    row(digest, digest, flag, integer, segment, artifact_meta),
    row(text(1, 4096), digest, segment, artifact_meta),
)
upstream = maybe
receipt_shape = row(
    version,
    segment,
    digest,
    scoped,
    digest,
    bit,
    segment,
    segment,
    digest,
    digest,
    maybe,
    flag,
    integer,
    digest,
    num(0, 0),
    flag,
    flag,
    u32,
    mapping(path, artifact),
    maybe,
    integer,
    integer,
    upstream,
)


def receipt(v):
    return receipt_shape(v) and v[15] and v[16] and v[20] <= v[21]


signed_receipt = row(nested(receipt, 262144), signature)
failure = row(
    version,
    digest,
    maybe,
    digest,
    digest,
    opt(target),
    num(1, MAX32),
    flag,
    flag,
    bit,
    maybe,
    maybe,
)
lease_inputs = row(
    digest, maybe, digest, digest, digest, flag, integer, opt(target), maybe, upstream
)
settlement = row(
    version,
    origin,
    lease_inputs,
    choice(
        signed_receipt,
        failure,
        row(version, flag, text(0, 4096)),
        row(version, integer, lambda x: x is True),
    ),
)
recover = row(
    version,
    origin,
    integer,
    choice(row(), row(lambda x: x is True), row(num(0, 2), u32, flag)),
)
signed_recover = row(nested(recover, 8192), signature)
signed_settlement = row(nested(settlement, 524288), signature)
approval = row(
    version,
    segment,
    segment,
    slash,
    digest,
    digest,
    maybe,
    segment,
    segment,
    bit,
    segment,
    positive,
)
claims_shape = row(
    version,
    token_id,
    array(token_id, 0, 8),
    digest,
    opt(public_pair),
    segment,
    bit,
    segment,
    repo,
    segment,
    array(digest, 1, 64),
    num(0, 2047),
    integer,
    integer,
)


def claims(v):
    return (
        claims_shape(v)
        and len(set([*v[2], v[1]])) == len(v[2]) + 1
        and sorted_by(encode, v[10])
        and v[-2] < v[-1]
    )


token = row(nested(claims, 16384), signature)
chain = array(token, 1, 9)
openings = array(row(rules, rules), 1, 9)
signed_approval = row(
    nested(approval, 8192), choice(digest, row(chain, openings)), signature
)
caller = choice(row(digest, signature), row(chain, openings, signature), row())
retired_ref = row(segment, text(), num(1, 2), hash_alg, digest)
redaction = (
    array(digest, 1, 256),
    array(pack, 1, 64),
    array(retired_ref, 1, 256),
    num(0, 3),
)
enroll_key = row(segment, digest, verifying_key)
consumer_waiver = row(segment, slash, scoped)


def waiver_count(fields, first):
    return 1 <= len(fields[first]) + len(fields[first + 1]) <= 128


def override_command(v):
    return row(
        segment, slash, maybe, digest, digest, digest,
        array(scoped, 0, 128), array(consumer_waiver, 0, 128), text(1, 4096),
    )(v) and waiver_count(v, 6)


COMMANDS = {
    2: row(segment, hash_alg, blob(32, 32)),
    3: row(segment, num(0, 2), segment, opt(public_pair)),
    4: row(row(num(0, 3), segment), opt(public_pair), maybe),
    5: choice(enroll_key, enroll_key),
    6: row(segment, digest, verifying_key, segment, bit),
    7: choice(row(flag, repo, segment, role), row(flag, segment, segment), row(segment, slash)),
    8: row(
        choice(digest, segment, row(segment, flag), token_id, segment, segment),
        text(1, 1024),
    ),
    9: row(integer, text(1, 1024)),
    17: override_command,
    20: row(segment, *redaction),
}


def command(tag):
    return row(
        version,
        positive,
        segment,
        idem,
        integer,
        integer,
        row(num(tag, tag), COMMANDS[tag]),
    )


def operator(tag):
    return row(nested(command(tag), 262144), digest, signature)


item = row(
    segment, signed_approval, digest, maybe, digest, maybe, digest, positive, flag
)


def override(v):
    return row(
        array(scoped, 0, 128), array(consumer_waiver, 0, 128),
        array(operator(17), 1, 64), text(1, 4096),
    )(v) and waiver_count(v, 0)



retract = row(digest, array(digest, 1), array(digest, 0, 4096), flag)
window = row(
    segment,
    slash,
    maybe,
    maybe,
    digest,
    array(item, 1, 64),
    array(digest, 0, 256),
    array(row(segment, slash, digest, blob(32, 32)), 0, 256),
    array(row(segment, slash), 0, 64),
    pins,
    opt(override),
    opt(retract),
)
eviction = choice(row(digest), row(scoped, digest, digest, maybe, array(digest, 1, 9)))
queue = choice(
    row(positive, slash, segment, digest, repo, opt(row(ulid, blob(32, 32), num(2, 16), digest))),
    row(slash, segment),
    row(slash, segment, positive, eviction),
)
auth = opt(row(chain, openings, signature))
provenance = row(segment, bit, segment, repo, repo, segment, repo, opt(slash))

release = row(
    version,
    segment,
    ulid,
    segment,
    digest,
    digest,
    digest,
    digest,
    digest,
    mapping(segment, text(0, 4096)),
    provenance,
    mapping(path, artifact),
    array(scoped, 0, 128),
)
request_hash = digest
actor = (segment, segment, idem, request_hash, caller)
BODIES = {
    0: row(
        segment,
        bit,
        digest,
        verifying_key,
        segment,
        digest,
        verifying_key,
        segment,
        digest,
        verifying_key,
    ),
    1: row(positive, segment, text(1, 512)),
    **{tag: row(operator(tag)) for tag in range(2, 9)},
    9: row(positive, digest, digest, digest, integer, array(operator(9), 0, 64)),
    10: row(
        segment,
        digest,
        digest,
        digest,
        array(digest, 0, 16),
        array(digest, 1, 16),
        num(0, 2),
        array(pack, 1, 256),
        *actor,
    ),
    11: row(segment, num(0, 2), *actor),
    12: row(signed_approval, idem, request_hash),
    13: row(origin, lease_inputs),
    14: row(digest, origin, num(0, 3), maybe, opt(target), array(pack, 0, 256)),
    15: row(
        scoped,
        digest,
        segment,
        bit,
        *([digest] * 6),
        text(1, 1024),
        array(pack, 1, 256),
        *actor,
    ),
    16: row(queue, *actor),
    17: row(ulid, window, *actor),
    18: choice(row(release, pins, *actor), row(ulid, num(1, 2), array(digest, 0, 128))),
    19: choice(
        row(slash, positive, *actor),
        row(irreversible, digest, opt(ulid), maybe, *actor),
    ),
    20: row(*redaction, array(operator(20), 1, 64)),
    21: row(
        segment,
        num(0, 65535),
        slash,
        blob(0, 65536),
        array(pack, 0, 128),
        array(retired_ref, 0, 256),
        idem,
        auth,
    ),
}
header = row(
    version,
    num(0, M - 3),
    maybe,
    positive,
    segment,
    num(0, M - 100000001),
    num(1, 64),
    digest,
)
manifest = row(
    version,
    ulid,
    repo,
    integer,
    num(1, M - 2),
    digest,
    integer,
    integer,
    integer,
    array(digest, 1),
)
bundle_page = row(
    version, u32, array(pack), array(row(segment, digest, integer)), array(retired_ref)
)
intent = row(version, digest, array(row(segment, slash), 0, 64), maybe)
salt = blob(32, 32)
salted_text = row(version, salt, text(0, 65536))
salted_bytes = row(version, salt, blob(0, 16384 * 4194304))
prose = row(
    version,
    salt,
    text(1, 16384),
    array(text(1, 4096), 0, 128),
    array(row(text(1, 512), text(1, 4096), text(1, 8192)), 0, 64),
    array(text(1, 4096), 0, 64),
)
check = row(
    version,
    scoped,
    array(text(1, 4096), 1, 256),
    flag,
    flag,
    flag,
    flag,
    drivers,
    array(text(1, 1024), 0, 1024),
    opt(u32),
    num(0, 8),
)
salted_env_map = row(version, salt, mapping(text(1, 256), text(0, 4096)))
env = row(
    version,
    array(text(1, 4096), 1, 256),
    maybe,
    digest,
    digest,
    array(row(segment, digest), 0, 64),
)
delete_target = choice(
    row(segment, num(1, 2), text(), ulid),
    row(positive, text()),
    row(segment, slash, text()),
)
delete_intent = row(version, delete_target, ulid, integer, integer)
delete_done = row(version, delete_target, ulid, bit, integer)
policy = row(
    version,
    array(role, 1, 6),
    num(1, 64),
    array(path, 0, 64),
    array(path, 0, 64),
    mapping(
        scoped,
        row(
            digest,
            segment,
            bit,
            array(segment, 1, 64),
            array(digest, 1, 64),
            opt(positive),
            opt(u32),
        ),
    ),
    mapping(scoped, row(num(1, 2), scoped, array(text(1, 512), 1, 64), opt(bit))),
    mapping(
        slash,
        row(
            flag,
            flag,
            num(1, 64),
            num(1, 16),
            bit,
            array(role, 1, 6),
            flag,
            flag,
            array(scoped, 0, 128),
            array(scoped, 0, 128),
            array(scoped, 0, 32),
        ),
    ),
    mapping(segment, row(array(slash, 1, 32), scoped, array(scoped, 0, 128), bit)),
    array(row(segment, slash, array(scoped, 1, 128), bit), 0, 64),
    array(row(text(1, 512), bit), 0, 256),
)


def same_repo(repo, metas):
    return all(row[1] == repo for row in metas)


def window_links(target):
    r, branch, tip, bp, cp, landed, _, _, _, packs, override, _ = target
    if (
        (tip is not None and bp is None)
        or (tip is None and landed[0][3] is None and bp is not None)
        or not same_repo(r, packs)
    ):
        return False
    for change, signed, *_rest in landed:
        if canonical(signed[0])[1:4] != [r, change, branch]:
            return False
    if override is not None:
        waived, consumers, votes, reason = override
        for vote in votes:
            fields = canonical(vote[0])[6][1]
            if fields[:5] != [r, branch, tip, bp, cp] or fields[-3:] != [
                waived,
                consumers,
                reason,
            ]:
                return False
    return True


def entry(v):
    if not row(repo, num(0, 21), lambda _: True)(v):
        return False
    scope, tag, body = v
    if not BODIES[tag](body):
        return False
    if tag in (2, 7):
        fields = canonical(body[0][0])[-1][1]
        if tag == 2:
            return scope == fields[0]
        variant, grant = fields
        if variant == 2:
            return scope == grant[0]
        return scope == grant[1] and (
            variant == 1 or ((scope is None) == (grant[3] == 0))
        )
    if tag in (0, 1, 3, 4, 5, 6, 8, 9):
        return scope is None
    if tag == 17:
        return scope == body[1][0] and window_links(body[1])
    if tag == 21:
        return (
            all(s[0] == scope for s in body[5])
            and (scope is not None or not (body[4] or body[5]))
            and same_repo(scope, body[4])
        )
    if scope is None:
        return False
    if tag in (10, 14, 15, 20) and not same_repo(
        scope, body[{10: 7, 14: 5, 15: 11, 20: 1}[tag]]
    ):
        return False
    if tag == 12:
        return canonical(body[0][0])[1] == scope
    if tag == 13:
        requested = body[1][7]
        return (
            body[0][0] == scope
            and (requested is None or requested[0] == scope)
            and (body[0][1] != 3 or body[1][8] is not None)
        )
    if tag == 14:
        return (
            body[1][0] == scope
            and ((body[2] == 0) == (body[3] is not None))
            and (body[4] is None or body[4][0] == scope)
        )
    if tag == 18 and body[0] == 0:
        return body[1][0][1] == scope and same_repo(scope, body[1][1])
    if tag == 18 and body[0] == 1:
        return body[1][1] == 1 or bool(body[1][2])
    if tag == 19:
        a, s, _, _, ca = body[1][-5:]
        return (body[0] == 0 or body[1][0][0] == scope) and (
            ca[0] == 1 or (ca[0] == 0 and a == s)
        )
    if tag == 20:
        return all(s[0] == scope for s in body[2]) and all(
            canonical(vote[0])[6][1] == [scope] + body[:4] for vote in body[4]
        )
    return True


def shape(v):
    """Signed frame envelope, encoded header, entry forms and cardinalities."""
    if not row(nested(header, 4096), digest, signature, array(entry, 1, 64))(v):
        return False
    h = canonical(v[0])
    if len(encode(v)) > (16 << 20):
        return False
    return (
        (h[1] == 0) == (h[2] is None)
        and h[6] == len(v[3])
        and (
            h[6] == 1
            or all(t not in (0, 1, 20) and not (t == 9 and b[5]) for _, t, b in v[3])
        )
    )


def paths(test):
    def accept(x):
        return mapping(path, test)(x) and path_set(k for k, _ in x.items)

    return accept


def name(v):
    return path(v) and "/" not in v


def sorted_by(key, xs):
    a = [key(x) for x in xs]
    return a == sorted(set(a))


def names(v):
    return (
        array(name)(v)
        and sorted_by(str, v)
        and len({"".join(map(simple, k)) for k in v}) == len(v)
    )


def sides(v):
    return array(side, 2, 16)(v) and list(map(encode, v)) == sorted(map(encode, v))


git_oid = choice(blob(20, 20), blob(32, 32))
symlink = blob(1, 4096)
file_fields = digest, digest, flag, flag, integer
term = choice(row(*file_fields), row(symlink), row(git_oid))
side = row(term, row(segment, digest, u32, text(0, 256)))
conflict = row(opt(term), sides)
tree_entry = choice(
    row(*file_fields), row(symlink), row(digest, flag, flag), row(git_oid), conflict
)
copy_info = row(digest, path)
file_change = choice(
    row(*file_fields, opt(copy_info), maybe),
    row(symlink, opt(copy_info)),
    row(git_oid),
    conflict,
    row(),
)
changes = choice(paths(file_change), array(digest, 1, 64))


def bounded_page(*fields):
    syntax = row(version, num(0, 63), *fields)
    return lambda v: syntax(v) and len(encode(v)) <= 25165824


file_change_page = bounded_page(paths(file_change))
revision = row(
    version,
    segment,
    segment,
    maybe,
    array(digest, 0, 64),
    changes,
    digest,
    digest,
    flag,
    num(0, 6),
    maybe,
    provenance,
    positive,
)
scope_entry = choice(row(digest, flag, integer), row(symlink), row(git_oid))
page = bounded_page(paths(scope_entry), array(row(opt(path), names)))


def scope(v):
    return row(version, flag, array(digest, 1, 64), num(0, 1048576), num(1, 1048576))(
        v
    ) and (not v[1] or len(v[2]) == 1)


chunks = row(
    version, digest, num(262145, M - 1), array(row(digest, num(1, 4194304)), 1, 16384)
)
tree_shape = row(version, flag, flag, array(row(name, tree_entry)))


def tree(v):
    if not tree_shape(v) or not names([k for k, _ in v[3]]):
        return False
    conflicts = submodules = False
    for _, (kind, fields) in v[3]:
        if kind == 2:
            conflicts |= fields[1]
            submodules |= fields[2]
            continue
        if kind == 4:
            conflicts = True
            terms = ([fields[0]] if fields[0] else []) + [s[0] for s in fields[1]]
            submodules |= any(term[0] == 2 for term in terms)
        else:
            submodules |= kind == 3
            terms = [(kind, fields)]
        for t, f in terms:
            if t == 0 and f[4] <= 262144 and (f[2] or f[0] != f[1]):
                return False
    return (conflicts, submodules) == (v[1], v[2])


# Structural checks only. The reconstructing reader checks referenced IDs separately.
MEMBERS = {
    1: tree,
    2: chunks,
    6: revision,
    7: intent,
    8: signed_settlement,
    9: signed_receipt,
    10: scope,
    11: check,
    12: env,
    13: policy,
    14: page,
    15: file_change_page,
}
publish_request = row(
    version,
    segment,
    segment,
    digest,
    digest,
    digest,
    array(digest, 0, 16),
    array(digest, 1, 16),
    num(0, 2),
    idem,
)
submit = row(version, ulid, publish_request, caller)
RPC = (
    (
        row(version, segment, digest, segment, bit, array(segment, 1, 64), u32, u32),
        opt(
            row(
                version,
                origin,
                opt(integer),
                lease_inputs,
                check,
                integer,
                opt(row(segment, slash, digest, digest, blob(32, 32))),
                opt(row(maybe, digest, digest)),
            )
        ),
    ),
    (
        row(version, segment, bit, array(digest, 1, 4096)),
        row(version, array(row(digest, num(0, 255), blob(0, 1 << 27)), 0, 4096)),
    ),
    (row(version, origin, integer), row(version, flag, integer)),
    (row(version, origin), signed_recover),
    (
        row(version, signed_settlement, opt(target), array(pack, 0, 256)),
        row(version, integer, digest),
    ),
)
lock_id = text(1, 512)
lock_node = choice(
    row(text(1, 256), text(1, 256), path),
    row(text(1, 256), text(1, 256), text(1, 2048), text(1, 256)),
)
lock_graph = row(
    version,
    bit,
    maybe,
    array(lock_node),
    array(row(lock_id, lock_id, num(0, 2))),
    array(lock_id),
)
skeleton = row(version, digest, array(row(name, bit, maybe)))
dag_segment = row(version, num(0, 255), integer, integer, array(integer, 0, 64), digest)
fastlog = row(version, digest, path, opt(copy_info))
blame = row(version, u32, u32, digest, segment, digest, opt(slash), provenance)
trigram = row(
    version,
    digest,
    num(0, 255),
    num(0, 65535),
    array(path),
    array(row(blob(3, 3), array(u32, 1))),
)
symbols = row(
    version, digest, u32, array(row(path, text(1, 1024), num(0, 7), integer, integer))
)
bisect_session = row(
    version,
    ulid,
    segment,
    slash,
    scoped,
    digest,
    flag,
    array(digest, 2),
    array(u32, 2),
    array(opt(flag), 2),
    num(0, 2),
    u32,
    u32,
    u32,
)
verdict = choice(
    row(u32, digest, segment, flag), row(u32, u32, array(digest, 2, 65535))
)
