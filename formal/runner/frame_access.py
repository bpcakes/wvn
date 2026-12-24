"""Independent PS-MUT-00 observations for the signed replay histories.

Direct selectors and references to prior effects come from the signed
prefix. Permission comes from the operation-specific Role keys. Each
child that names an unenrolled parent holder inherits the chain's last
enrolled TokenIssuer owner.
See STORAGE.md for projection and locality obligations.
"""

from .wire import decode, encode, require


def reads(ctx, entry):
    """Return canonical key bytes. Digest algorithm and Repository stay in the key."""
    r, t, b = entry
    R, W = set(), set()

    def read(*k):
        R.add(encode(k))

    def write(*k):
        W.add(encode(k))

    def key(d):
        read("GlobalKey", d)

    def actor(p):
        read("Principal", p)
        read("KeyOwner", 0, p)

    def roles(p, applicable=range(6)):
        read("Role", None, p, 0)
        if r is not None:
            for role in applicable:
                read("Role", r, p, role)

    def tokens(chain):
        issuer = None
        for body, _ in chain:
            x = decode(body)
            actor(x[7])
            read("Principal", x[5])
            read("GlobalId", x[5])
            key(x[3])
            issuer = ctx.issuers.get(encode(x[3]), issuer)
            if issuer is not None:
                read("KeyOwner", 1, issuer)
            for tid in [*x[2], x[1]]:
                read("TokenChain", tid)
            if x[4] is not None:
                key(x[4][0])

    def vote(signed):
        msg, (which, auth), _ = signed
        q = decode(msg)
        actor(q[8])
        roles(q[8], range(5) if t == 12 else range(6))
        if which:
            tokens(auth[0])
        else:
            key(auth)
        return q

    def pinned(xs):
        for m in xs:
            read("RepoPack", r, m[0])

    def runner(origin):
        read("Runner", origin[4])
        read("KeyOwner", 2, origin[4])
        read("RunnerRepo", origin[0], origin[4])
        key(origin[5])

    def evidence(scope, d, failure=False):
        read("RepoTaint", scope, None)
        read("RepoSettlement" if failure else "RepoReceipt", scope, d)
        item = ctx.origins.get((scope, encode(d)))
        if item:
            runner(item)

    def active(scope):
        read("RepoTaint", scope, None)
        for (repo, row), evidence_ids in ctx.qualifications.items():
            if repo == scope:
                R.add(row)
                for i, digest in enumerate(evidence_ids):
                    evidence(scope, digest, i == 2)

    def operator(row):
        msg, k, _ = row
        c = decode(msg, depth_limit=32)
        actor(c[2])
        roles(c[2])
        key(k)
        write("Idem", r, c[2], c[3])
        return c[-1][1]

    if t in (0, 1, 20) or (t == 9 and b[-1]):
        read("EpochFenceAll")
        write("EpochFenceAll")
        return [sorted(R), sorted(W)]
    read("GlobalAdminSet")
    if t in (15, 17, 18) or (t == 16 and b[0][0] == 2):
        active(r)
    if t in (10, 11, 15, 16, 17, 19) or t == 18 and b[0] == 0:
        a, s, idem, _, (variant, auth) = (b[1] if t in (18, 19) else b)[-5:]
        if variant in (0, 1):
            required = {
                10: (0, 1, 2),
                11: (0, 1, 2),
                15: (0, 1, 2, 4),
                16: (0, 1, 2),
                17: (0, 1, 2),
                18: (0, 1, 2, 5),
                19: (0, 1, 2, 5),
            }
            roles(
                a if variant == 0 else s,
                range(5) if t == 11 and b[1] == 2 else required[t],
            )
        if variant == 0:
            actor(a)
            key(auth[0])
        if variant == 1:
            actor(s)
            tokens(auth[0])
        write("Idem", r, a, idem)
    if r is not None and t != 2:
        read("RepoRoster", r)
    if 2 <= t <= 8:
        x = operator(b[0])
        if t == 2:
            write("GlobalId", x[0])
            write("RepoRoster", x[0])
        if t == 3:
            write("GlobalId", x[0])
            write("Principal", x[0])
            write("KeyOwner", 0, x[0])
            if x[0] != x[2]:
                read("Principal", x[2])
            if x[3]:
                write("GlobalKey", x[3][0])
        if t == 4:
            write("KeyOwner", *x[0])
            if x[1] is not None:
                write("GlobalKey", x[1][0])
            if x[2] is not None:
                write("GlobalKey", x[2])
        if t in (5, 6):
            owner, d = x[1][:2] if t == 5 else x[:2]
            write("GlobalId", owner)
            write("GlobalKey", d)
            write("KeyOwner", (3 if x[0] else 1) if t == 5 else 2, owner)
            if t == 6:
                write("Runner", owner)
        if t == 7:
            if x[0] == 2:
                read("RepoBranchTip", r, x[1][1])
                write("RepoBranchTip", r, None)
            elif x[0] == 1:
                read("Runner", x[1][2])
                write("RunnerRepo", r, x[1][2])
            else:
                read("Principal", x[1][2])
                write("Role", *x[1][1:])
                if x[1][3] == 0:
                    write("GlobalAdminSet")
        if t == 8:
            typ, name = x[0]
            if typ == 0:
                write("GlobalKey", name)
            if typ == 1:
                write("Principal", name)
                write("GlobalAdminSet")
            if typ == 2:
                write("Runner", name[0])
                write("KeyOwner", 2, name[0])
            if typ == 3:
                write("TokenChain", name)
            if typ >= 4:
                write("KeyOwner", 1 if typ == 4 else 3, name)
    elif t == 9:
        write("Checkpoint", b[0])
    elif t in (10, 11):
        if t == 10 or b[1] in (1, 2):
            read("RepoQueueSeq", r)
        write("RepoChange", r, b[0])
        if t == 11 and b[1] == 2:
            write("RepoApproval", r, b[0])
    elif t == 12:
        q = vote(b[0])
        read("RepoChange", r, q[2])
        write("RepoApproval", r, q[2])
        write("Idem", r, q[7], b[1])
    elif t in (13, 14):
        job = b[t - 13]
        runner(job)
        write("RepoJob", r, *job[1:4])
        if job[1] == 3:
            op = b[1][8] if t == 13 else ctx.external.get((r, job[2], job[3]))
            require(op is not None, "missing prior external operation")
            write("RepoExternalOp", r, op)
        if t == 14:
            write("RepoSettlement", r, b[0])
            if b[3] is not None:
                write("RepoReceipt", r, b[3])
    elif t == 15:
        for i in (6, 7, 8):
            evidence(r, b[i], i == 8)
        pinned(b[11])
        write("RepoScopeQual", r, *b[:4])
    elif t == 16:
        k, x = b[0]
        branch, change = x[1:3] if k == 0 else x[:2]
        (read if k == 1 else write)("RepoQueue", r, branch)
        if k != 0:
            read("RepoQueueSeq", r)
        write("RepoChange", r, change)
        if k == 0:
            write("RepoQueueSeq", r)
            read("RepoApproval", r, change)
            if x[4] is not None:
                read("RepoChange", r, x[4])
        if k == 2:
            read("RepoBranchTip", r, branch)
            read("RepoTaint", r, None)
            if x[3][0]:
                read("RepoReceipt", r, None)
                for (owner, k), record in ctx.receipts.items():
                    if owner == r:
                        read("RepoReceipt", r, decode(k))
                        runner(record)
                for d in x[3][1][-1]:
                    evidence(r, d, True)
    elif t == 17:
        _, branch, _, _, _, items, ids, consumers, paired, pins, override, retract = b[
            1
        ]
        if b[1][2] is None:
            read("RepoBranchTip", r, None)
        read("RepoQueueSeq", r)
        write("RepoBranchTip", r, branch)
        write("RepoQueue", r, branch)
        for x in items:
            read("RepoApproval", r, x[0])
            if b[-1][0] == 2:
                R.update(ctx.queue.get((r, branch, x[0]), (None, ()))[1])
            vote(x[1])
            if x[5] is not None:
                read("RepoTier3Wildcard", r)
            write("RepoChange", r, x[0])
        for d in ids:
            evidence(r, d)
        for other, branch, d, _nonce in consumers:
            if [other, branch] not in paired:
                read("RepoBranchTip", other, branch)
            evidence(other, d)
            active(other)
        pinned(pins)
        if override:
            for ballot in override[2]:
                operator(ballot)
        if retract:
            # This predicate includes Release eligibility independently
            # of the number of scope counters that actually increase.
            write("RepoTaint", r, None)
            for d in retract[2]:
                write("RepoTaint", r, d)
    elif t == 18:
        if b[0] == 0:
            release = b[1][0]
            evidence(r, release[7])
            pinned(b[1][1])
            write("RepoRelease", r, release[2])
        else:
            rel, st, ids = b[1]
            for d in ids:
                evidence(r, d, st == 2)
            write("RepoRelease", r, rel)
            track = ctx.tracks.get((r, rel))
            if st == 1 and track:
                write("RepoTrackVerified", r, track)
    elif t == 19:
        if b[0] == 0:
            write("RepoSeq", r, b[1][0])
        else:
            write("RepoIrreversible", *b[1][0])
            if b[1][2] is not None:
                read("RepoRelease", r, b[1][2])
    elif t == 21:
        write("RepoModule", r, b[0], b[2])
        if b[-1] is not None:
            leaf = decode(b[-1][0][-1][0])
            roles(leaf[7], (0, 1, 2, 5))
            tokens(b[-1][0])
            write("Idem", r, leaf[5], b[6])
        else:
            require(ctx.writer is not None, "missing writer identity")
            write("Idem", r, ctx.writer, b[6])
        for stamp in b[5]:
            write("RepoPack", r, stamp[1])
    else:
        raise ValueError("unmapped frame slot")
    if t in (10, 14, 21):
        for m in b[{10: 7, 14: 5, 21: 4}[t]]:
            write("RepoPack", r, m[0])
    return [sorted(R), sorted(W)]


def stable(entries):
    read_set = {
        r for r, t, b in entries if t == 16 and b[0][0] == 2 and b[0][1][3][0] == 1
    }
    inserted = {r for r, t, b in entries if t == 14 and b[2] == 0}
    effects = [(r, encode(b[1][8])) for r, t, b in entries if t == 13 and b[0][1] == 3]
    return read_set.isdisjoint(inserted) and len(effects) == len(set(effects))


def independent(rows):
    for i, (_, writes) in enumerate(rows):
        for j, (other, updated) in enumerate(rows):
            if i == j:
                continue
            if (
                encode(["EpochFenceAll"]) in writes
                or encode(["EpochFenceAll"]) in other + updated
                or set(writes).intersection(other + updated)
                or any(
                    (
                        k[0] in ("RepoReceipt", "RepoBranchTip")
                        and encode([k[0], k[1], None]) in other + updated
                    )
                    or (
                        k[0] in ("RepoExternalOp", "RepoIrreversible")
                        and encode(["RepoTier3Wildcard", k[1]]) in other + updated
                    )
                    for k in map(decode, writes)
                )
            ):
                return False
    return True


class Footprints:
    def __init__(self):
        self.qualifications = {}
        self.issuers = {}
        self.writer = None
        self.origins = {}
        self.receipts = {}
        self.tracks = {}
        self.external = {}
        self.queue = {}

    def credentials(self, repo, sponsor, auth):
        variant, value = auth
        if variant == 2:
            return set()
        keys = {encode(["Principal", sponsor]), encode(["Role", None, sponsor, 0])}
        keys.update(encode(["Role", repo, sponsor, k]) for k in (0, 1, 2))
        if variant == 0:
            keys.add(encode(["GlobalKey", value[0]]))
        else:
            chain = [decode(m) for m, _ in value[0]]
            root = chain[0][3]
            keys.add(encode(["GlobalKey", root]))
            issuer = self.issuers.get(encode(root))
            if issuer is not None:
                keys.add(encode(["KeyOwner", 1, issuer]))
            for link in chain:
                keys.add(encode(["Principal", link[5]]))
                keys.add(encode(["TokenChain", link[1]]))
                if link[4] is not None:
                    keys.add(encode(["GlobalKey", link[4][0]]))
        return keys

    def unspent(self, entries):
        consumed = {
            self.queue.get((r, b[1][1], x[0]), (None, ()))[0]
            for r, t, b in entries if t == 17 for x in b[1][5]
        }
        return all(
            b[0][1][5][0] not in consumed
            for _, t, b in entries if t == 16 and b[0][0] == 0 and b[0][1][5]
        )

    def project_queue(self, r, t, b):
        if t == 16:
            op, fields = b[0]
            if op == 0:
                _, branch, c, _, _, spec = fields
                self.queue[r, branch, c] = (
                    spec[0] if spec else None, self.credentials(r, b[2], b[-1])
                )
            else:
                self.queue.pop((r, *fields[:2]), None)
        elif t == 17:
            for x in b[1][5]:
                self.queue.pop((r, b[1][1], x[0]), None)
        elif (t == 10 and b[-1][0] != 2) or (t == 11 and b[1] in (1, 2)):
            self.queue = {k: v for k, v in self.queue.items() if (k[0], k[2]) != (r, b[0])}

    def apply(self, entries):
        keys = [reads(self, e) for e in entries]
        require(independent(keys) and stable(entries), "overlapping signed frame")
        require(self.unspent(entries), "same-frame group reuse")
        for r, t, b in entries:
            self.project_queue(r, t, b)
            if t in (0, 1):
                self.writer = b[7] if t == 0 else b[1]
            if t == 0:
                self.issuers[encode(b[5])] = b[4]
            if t in (4, 5):
                x = decode(b[0][0])[-1][1]
                if t == 5 and x[0] == 0:
                    self.issuers[encode(x[1][1])] = x[1][0]
                if t == 4 and x[0][0] == 1 and x[1] is not None:
                    self.issuers[encode(x[1][0])] = x[0][1]
            if t == 15:
                self.qualifications[r, encode(["RepoScopeQual", r, *b[:4]])] = b[6:9]
            if t == 13 and b[0][1] == 3:
                self.external[r, b[0][2], b[0][3]] = b[1][8]
            if t == 14:
                if b[3] is not None:
                    self.receipts[r, encode(b[3])] = b[1]
                for d in (b[0], b[3]):
                    if d is not None:
                        self.origins[r, encode(d)] = b[1]
            if t == 18 and b[0] == 0:
                self.tracks[r, b[1][0][2]] = b[1][0][3]
        return keys
