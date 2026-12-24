"""Independent checks for the PS-WIRE-VEC-02 history, including after erasure.

This is a finite fixture checker. It accepts just the transitions exercised
by the example. It records unresolved policy, dispatch and history facts
separately. No authority is inferred from a green signature alone.
"""

from . import core_wire as w, runner_prefix
from .log_bytes import (
    Signatures,
    declared_seeds,
    disclose,
    h,
    header_root,
    index,
    inspect_stream,
    retired_directory,
    physical,
    slots_for_history,
)
from .wire import encode, require, rejects


def logged_preimage(entry):
    """Cold request input, including exactly the transmitted client fields."""
    repo, t, body = entry
    if t == 12:
        return [1, repo, *body[:2]]
    row = body[1] if t in (18, 19) else body
    if t in (10, 11, 15):
        fields = body[: {10: 7, 11: 2, 15: 11}[t]]
    elif t == 16:
        variant, args = body[0]
        fields = [[variant, args[1:] if variant == 0 else args]]
    elif t == 17:
        group, window = body[:2]
        require(window[0] == repo, "landing Repository")
        fields = [group, *window[1:9], *window[10:]]
    elif t == 18 and body[0] == 0:
        fields = row[:1]
    elif t == 19:
        fields = [body[0], *row[: 1 if body[0] == 0 else 4]]
    else:
        raise ValueError("unlogged request")
    return [1, repo, *fields, row[-3]]


def flatten(allowed, root):
    """Iterative occurrence walk. Count a shared subtree at every mount."""
    pending = [("", root)]
    files = {}
    expanded = 0
    while pending:
        parent, d = pending.pop()
        _, _, _, items = resolve(allowed, d, 1)
        expanded += len(items)
        require(expanded <= 1048576 and (not parent or items), "tree expansion")
        for name, (mode, fields) in items:
            path = parent + name
            require(w.path(path), "expanded path")
            if mode == 2:
                pending.append((path + "/", fields[0]))
            else:
                require(path not in files, "leaf reuse")
                files[path] = [mode, fields]
    return files


def exposed(ref, historical, current):
    """A retired member list must come from the surviving same-Repository index."""
    raw = current.get(key(ref[-1], 16))
    require(raw is not None, "missing retired widx")
    return retired_directory(historical, ref, raw)


def key(d, kind):
    return (*d, kind)


def pools(entry):
    _, tag, body = entry
    if tag == 10:
        return body[7]
    if tag == 14:
        return body[5]
    if tag == 20:
        return body[1]
    if tag == 21:
        return body[4]
    return []


def resolve(pool, mid, kind):
    k = key(mid, kind)
    require(k in pool, f"missing kind {kind} at local cut")
    return w.canonical(pool[k])


def member_union(sources):
    values = {}
    for s in sources:
        for k, raw in s.items():
            require(values.setdefault(k, raw) == raw, "different copies")
    return values


def queue_bytes(raw, tree):
    version, origin, inputs, (kind, failure) = w.canonical(raw)
    require(version == 1 and kind == 1 and w.failure(failure), "queue settlement")
    q = failure[5]
    require(
        q[0] == origin[0]
        and q[5:9] == [failure[1], origin[2], failure[3], failure[4]]
        and q[10] == origin[3],
        "failure target",
    )

    require(
        inputs
        == [
            failure[1],
            failure[2],
            tree,
            failure[4],
            failure[3],
            True,
            0,
            q,
            None,
            None,
        ],
        "job inputs",
    )

    def binds(base):
        return (
            h("job-req", encode([1, *origin[:3], inputs[0], base, *inputs[2:]]))
            == origin[6]
        )

    return binds(failure[2]), binds(None)


class Authority:
    def __init__(self, tool, temp, requests):
        self.requests = requests
        self.retired_refs = {}
        self.presented = {}
        self.retired_at = {}
        self.crypto = Signatures(tool, temp)
        self.commands = []
        self.live = {}
        self.roles = set()
        self.admin = None
        self.catalog = {}
        self.added = {}
        self.redactions = []
        self.ordinals = []
        self.idem = set()
        self.approved = {}
        self.dispatch_required = set()
        self.seeds = {}
        self.tips = []
        self.previous_long = False

    def bind(self, owner, kid, vk):
        self.crypto.enroll(kid, vk)
        keys = self.live.setdefault(tuple(owner), set())
        keys.add(tuple(kid))
        require(1 <= len(keys) <= 8, "active key count")

    def verify_action(self, signed, tag, scope, epoch, clock):
        cmd, kid, sig = signed
        self.crypto.verify("op-sign", cmd, kid, sig)
        _, e, actor, idem, issued, expires, (t, args) = w.canonical(cmd)
        call = scope, actor, idem
        require(
            call not in self.idem
            and t == tag
            and e == epoch
            and issued <= clock < expires,
            "command cut",
        )
        self.idem.add(call)
        root = kid == self.admin and actor == self.user
        require(
            root
            or (
                tag == 4
                and args[0][0] in (0, 2, 3)
                and args[0][1] == actor
                and tuple(kid) in self.live[tuple(args[0])]
            ),
            "operator",
        )
        signer = [actor.encode(), kid, True, root, [], [], 0 if root else args[0][0]]
        self.commands.append([self.crypto.observed[-1][1], signer, epoch, clock, tag])
        return args

    def roles_at(self, scope, sponsor):
        return {
            k
            for r, p, k in self.roles
            if p == sponsor and (r == scope or (r is None and k == 0))
        }

    def delegated(self, scope, source, verb, actor, sponsor):
        """Check each grant opening for the current Repository only."""

        def covers(rules, item):
            return rules == [None] or (
                item is not None
                and any(item == p or item.startswith(p + "/") for p in rules)
            )

        chain, openings = source
        require(
            w.chain(chain) and w.openings(openings) and len(chain) == len(openings),
            "token syntax",
        )
        ancestor = []
        prior = None
        prev_allow, prev_deny = [], []
        for (raw, sig), (allow, deny) in zip(chain, openings, strict=True):
            claims = w.canonical(raw)
            (
                _,
                token,
                ancestors,
                issuer,
                holder,
                _,
                kind,
                who,
                _,
                _,
                names,
                mask,
                start,
                end,
            ) = claims
            require(
                holder
                and ancestors == ancestor
                and token not in ancestor
                and who == sponsor
                and kind == 0
                and start <= self.clock < end
                and mask < 2048
                and names == sorted(names, key=encode)
                and len({tuple(d) for d in names}) == len(names),
                "identity interval",
            )
            require(self.presented.setdefault(token, raw) == raw, "token identity")
            if prior is None:
                require(tuple(issuer) in self.live[1, "iss_main"], "root issuer")
            else:
                require(
                    issuer == prior[4][0]
                    and prior[12] <= start
                    and end <= prior[13]
                    and mask & ~prior[11] == 0
                    and all(covers(prev_allow, p) for p in allow)
                    and all(covers(deny, p) for p in prev_deny),
                    "sample attenuation",
                )
            tag = h(
                "tok-repo",
                self.seeds[scope]
                + (ancestor or [token])[0]
                + encode([scope, allow, deny]),
            )
            require(tag in names and mask & (1 << verb), "token authority")
            self.crypto.verify("cap-token", raw, issuer, sig)
            kid, vk = holder
            if kid[1] not in self.crypto.vks:
                self.crypto.enroll(kid, vk)
            require(
                self.crypto.vks[kid[1]] == vk and kid == h("pubkey", encode(vk)),
                "holder key",
            )
            prior, prev_allow, prev_deny = claims, allow, deny
            ancestor.append(token)
        require(prior[5] == actor, "actor")
        return prior

    def approval(self, scope, signed):
        raw, (t, source), sig = signed
        v = w.canonical(raw)
        require(
            v[1] == scope
            and self.roles_at(scope, v[8]) & {0, 1, 2, 3, 4}
            and v[-1] <= self.clock,
            "approval role",
        )
        if t == 0:
            kid = source
            require(
                v[7] == v[8] and tuple(kid) in self.live[0, v[8]], "direct approval"
            )
        else:
            token = self.delegated(scope, source, 3, v[7], v[8])
            require(v[10] == token[9], "delegation thread")
            kid = token[4][0]
        self.crypto.verify("approval", raw, kid, sig)
        return v

    def caller(self, scope, t, body):
        fields = body if t != 18 else body[1]
        actor, sponsor, idem, req, (mode, proof) = fields[-5:]
        require(
            self.roles_at(scope, sponsor)
            & {10: {0, 1, 2}, 15: {0, 1, 2, 4}, 17: {0, 1, 2}, 18: {0, 1, 2, 5}}[t],
            "caller role",
        )
        if mode == 0:
            kid, sig = proof
            require(
                actor == sponsor and tuple(kid) in self.live[0, actor],
                "sample principal",
            )
        else:
            require(
                mode == 1 and t == 17,
                "sample delegation",
            )
            chain, opened, sig = proof
            kid = self.delegated(scope, (chain, opened), 5, actor, sponsor)[4][0]
        self.crypto.verify(
            "caller-auth", encode([1, scope, t, actor, sponsor, idem, req]), kid, sig
        )
        require((scope, actor, idem) not in self.idem, "actor idempotency")
        self.idem.add((scope, actor, idem))
        observed = logged_preimage([scope, t, body])
        encoded = encode(observed)
        require(
            h("req", encoded) == req and self.requests[idem] == encoded,
            "cold canonical request",
        )

    def retire(self, scope, rows, n):
        for reference in rows:
            repo, k, category, alg, wid = reference
            require(
                repo == scope and k in self.catalog and k not in self.retired_refs,
                "retirement replay",
            )
            meta = self.catalog.pop(k)
            require(
                meta[1] == scope and meta[3:6] == [wid, category, alg],
                "retired scope",
            )
            self.retired_refs[k] = reference
            self.retired_at[k] = n

    def check_frame(self, n, fields):
        raw, kid, sig, slots = fields
        header = w.canonical(raw)
        _, ordinal, prev, epoch, node, clock, count, root = header
        require(
            w.header(header)
            and ordinal == n
            and count == len(slots)
            and prev == (self.tips[-1] if n else None),
            "header order",
        )
        from .clock_vectors import ordinary

        old_clock = self.clock if n else None
        command_start = len(self.commands)
        entries = disclose(slots)
        require(all(w.entry(e) for e in entries), "scoped entry")
        require(header_root(slots, self.seeds, n) == root, "frame root")
        if n == 0:
            [(_, tag, b)] = entries
            require(tag == 0 and epoch == 1 and node == b[7] and kid == b[8], "genesis")
            self.user, self.admin = b[0], b[2]
            self.roles.add((None, self.user, 0))
            for role, who, k in [(0, b[0], 2), (1, b[4], 5), (3, b[7], 8)]:
                self.bind((role, who), b[k], b[k + 1])
        else:
            require(
                all(t != 0 for _, t, _ in entries)
                and self.clock <= clock <= self.clock + 86400000,
                "journal monotone",
            )
            if entries[0][1] == 1:
                require(
                    count == 1
                    and epoch == self.epoch + 1
                    and 10000 <= clock - self.clock <= 3600000
                    and entries[0][2][:2] == [epoch, node],
                    "takeover",
                )
            else:
                require((epoch, node) == (self.epoch, self.node), "writer")
        require(tuple(kid) in self.live[3, node], "writer key")
        self.crypto.verify("jframe-sig", raw, kid, sig)
        self.tips.append(h("jframe", raw))
        self.epoch, self.node, self.clock = epoch, node, clock
        self.ordinals.append((header, entries))
        commands = []
        for scope, t, b in entries:
            if t in (10, 15, 17) or (t == 18 and b[0] == 0):
                self.caller(scope, t, b)
            if 2 <= t <= 8:
                fields = self.verify_action(b[0], t, scope, epoch, clock)
                commands.append((scope, t, fields))
            elif t == 12:
                app = self.approval(scope, b[0])
                require(
                    h("req", encode([1, scope, b[0], b[1]])) == b[2]
                    and (scope, app[7], b[1]) not in self.idem,
                    "approval request",
                )
                self.idem.add((scope, app[7], b[1]))
                self.approved[scope, app[2]] = b[0]
            elif t == 17:
                for c, a, *_ in b[1][5]:
                    require(a == self.approved[scope, c], "approved predecessor")
                    require(self.approval(scope, a)[3] == b[1][1], "landing branch")
            elif t == 20:
                voters = set()
                for v in b[4]:
                    action = self.verify_action(v, t, scope, epoch, clock)
                    require(action == [scope, *b[:4]], "redaction vote")
                    voters.add(w.canonical(v[0])[2])
                require(voters == {self.user} and count == 1, "singleton quorum")
                self.retire(scope, b[2], n)
                self.redactions.extend([[scope, d, n] for d in b[0]])
            elif t == 21:
                require(
                    b[:2] == ["sys.packs", 1] and b[3] == b"" and b[7] is None and b[5],
                    "sample consolidation",
                )
                identity = scope, node, b[6]
                require(identity not in self.idem, "consolidation replay")
                self.idem.add(identity)
                self.retire(scope, b[5], n)
            else:
                require(t in (0, 1, 10, 13, 14, 15, 18), "outside example")
        # The signed histories have no voted checkpoints.
        # Evaluate against the pre-frame authorities and preserve a long
        # interval even when the frame included an operator command.
        admin = any(rec[1][3] for rec in self.commands[command_start:])
        require(
            ordinary(entries, old_clock, clock, self.previous_long, admin, False),
            "clock cuts",
        )
        self.previous_long = old_clock is not None and clock - old_clock > 43200000
        # No action in this group gains authority from its sibling.
        for scope, t, f in commands:
            if t == 2:
                require(f[2] == self.seeds[scope], "scope seed")
            elif t == 3:
                require(f[0] == f[2] and f[1] < 2, "root sponsor")
                self.bind((0, f[0]), *f[3])
            elif t == 4:
                require(tuple(f[0]) in self.live and f[2] is None, "rotation subject")
                self.bind(f[0], *f[1])
            elif t == 5:
                self.bind((3 if f[0] else 1, f[1][0]), *f[1][1:])
            elif t == 6:
                self.bind((2, f[0]), *f[1:3])
            elif t == 7:
                require(f[1][0] is True and scope in self.seeds, "grant")
                if f[0] == 0:
                    require((0, f[1][2]) in self.live, "principal")
                    self.roles.add((scope, *f[1][2:]))
                else:
                    require((2, f[1][2]) in self.live, "runner")
            else:
                raise ValueError("outside example")
        for entry in entries:
            for m in pools(entry):
                issued, serial = physical(m)
                require(m[0] not in self.added and serial > 0, "physical identity")
                require(epoch == issued, "writer epoch")
                self.added[m[0]] = m
                self.catalog[m[0]] = m


def check_packs(fixture, state):
    catalog = fixture.catalog
    by_name = {m[0]: m for m in catalog}
    require(
        by_name == state.added and len(by_name) == len(catalog),
        "all physical names",
    )
    pairs = list(map(physical, catalog))
    require(len(set(pairs)) == len(pairs), "unique incarnation")
    require(
        set(pairs) == {physical(m) for m in state.added.values()}, "epoch allocation"
    )
    values = {}
    for raw, meta in zip(fixture.packs, catalog, strict=True):
        info, items = index(raw)
        require(meta[2:] == info, "CatalogedPackMeta")
        values[meta[0]] = items
    return values


def original_pins(entries, active, directories, scope):
    names = set()
    for m in entries:
        name = m[0]
        require(m[1] == scope and active.get(name) == m, "unrelated or unknown pin")
        require(name not in names and name in directories, "pin identity")
        names.add(name)
    return {ref for name in names for ref in directories[name]}


def verify_pins(e, active, directories, media):
    """Check links in the three sampled pin records without borrowing from active Packs."""
    repo, t, body = e
    if t == 15:
        need = {
            key(body[j], kind)
            for j, kind in ((1, 11), (4, 6), (5, 1), (6, 9), (7, 9), (8, 8), (9, 1))
        }
        for rid in body[6:8]:
            rec = w.canonical(resolve(media, rid, 9)[0])
            need.update([key(rec[9], 10), key(rec[13], 12)])
        failed = w.canonical(resolve(media, body[8], 8)[0])[3][1]
        if failed[-1] is not None:
            need.add(key(failed[-1], 3))
        need.add(key(failed[4], 10))
        for a, b, kind in list(need):
            if kind == 10:
                scope = resolve(media, [a, b], 10)
                if not scope[1]:
                    need.update(key(d, 14) for d in scope[2])
        pins = body[11]
    elif t == 17:
        pins = body[1][9]
        need = {
            key(item[i], kind)
            for item in body[1][5]
            for i, kind in ((2, 6), (4, 1), (6, 7))
        }
        need.add(key(body[1][4], 13))
        need.update(key(rid, 9) for rid in body[1][6])
    elif t == 18 and body[0] == 0:
        bundle, pins = body[1][:2]
        record = w.canonical(resolve(media, bundle[7], 9)[0])
        rev = resolve(media, bundle[4], 6)
        need = {
            key(bundle[4], 6),
            key(bundle[5], 1),
            key(rev[7], 7),
            key(bundle[6], 13),
            key(bundle[7], 9),
            key(record[4], 11),
            key(bundle[8], 12),
        }
        for _, (kind, artifact) in bundle[11].items:
            require(kind == 0 and not artifact[2], "sample InternalBlob")
            need.add(key(artifact[0], 3))
    else:
        return 0
    require(need <= original_pins(pins, active, directories, repo), "pin closure")
    # The sample has no redundant Packs in the release. Removing even one
    # pointer must break this check even though the bytes exist globally.
    if t == 18:
        for i in range(len(pins)):
            fewer = pins[:i] + pins[i + 1 :]
            require(
                not need <= original_pins(fewer, active, directories, repo),
                "missing release pin",
            )
    return 1


def directory_witness(history, online, media, surviving, state):
    """Compare every signed reference to its original sorted directory during admission."""
    directory = {name: frozenset(rows) for name, rows in surviving.items()}
    latest = {
        r: member_union(
            rows for k, rows in surviving.items() if state.catalog[k][1] == r
        )
        for r in state.seeds
    }
    for name, reference in state.retired_refs.items():
        labels = exposed(reference, state.added[name], latest[reference[0]])
        require(labels == list(media[name]), "original ordered directory")
        directory[name] = frozenset(labels)
    require(directory.keys() == media.keys(), "directory total")
    active = {}
    index = pin_count = 0
    tomb = {(repo, *d) for repo, d, _ in state.redactions}
    lookup = latest
    for _, entries in history:
        add = {}
        remove = set()
        for e in entries:
            r, t, body = e
            head, declared, actual = online[index]
            index += 1
            require(e == declared, "entry order")
            if r is None:
                continue
            local = [*active.values(), *pools(e)]
            refs = {ref for m in local if m[1] == r for ref in directory[m[0]]}
            # The oracle receives prior and own origins only, before any
            # sibling added_packs become visible on the next iteration.
            require(refs == actual.keys(), "authenticated historical membership")
            for ref in refs:
                if (r, *ref[:2]) in tomb:
                    require(
                        ref not in lookup[r] and ref[2] in (3, 4, 5), "surviving target"
                    )
                else:
                    require(lookup[r].get(ref) == actual[ref], "surviving role")
            pin_count += verify_pins(e, active, directory, actual)
            if t == 14 and head[1] == 6:
                siblings = [peer[2][0] for peer in entries if peer is not e]
                require(
                    len(siblings) == 2 and all(key(d, 8) not in refs for d in siblings),
                    "sibling visibility",
                )
            if t in (20, 21):
                remove.update(st[1] for st in retired_rows(t, body))
                require(
                    all(name not in surviving for name in remove),
                    "incomplete retirement",
                )
                # The actual surviving directory has no slot for this retired key.
                rejects(
                    lambda v: original_pins([active[v]], active, surviving, r),
                    retired_rows(t, body)[0][1],
                    "pin identity",
                )
            add.update({m[0]: m for m in pools(e)})
        active.update(add)
        for name in remove:
            del active[name]
    require(
        active == state.catalog
        and pin_count == (4 if len(history) > 11 else 3)
        and index == len(online),
        "pin replay",
    )


def check_catalog(history, physical_members):
    """Online visibility. Inspect before adding siblings. Require a role as well as a digest."""
    active = {}
    accesses = []
    erased_at = set()
    for head, entries in history:
        pending, retired = {}, set()
        for e in entries:
            r, tag, b = e
            adds = pools(e)
            local = [*active.values(), *adds]
            allowed = member_union(physical_members[m[0]] for m in local if m[1] == r)
            pending.update({m[0]: m for m in adds})
            require(
                all((r, *k[:2]) not in erased_at for k in allowed),
                "reintroduced payload",
            )
            if tag in (20, 21):
                retired.update(st[1] for st in retired_rows(tag, b))
                old = member_union(
                    physical_members[k] for k, m in active.items() if m[1] == r
                )
                new = member_union(
                    physical_members[m[0]]
                    for m in local
                    if m[1] == r and m[0] not in retired
                )
                erased = {tuple(d) for d in b[0]} if tag == 20 else set()
                erased_at.update((r, *d) for d in erased)
                dropped = {k for k in old if k[:2] in erased}
                require(
                    {k[:2] for k in dropped} == erased
                    and all(k[2] in (3, 4, 5) for k in dropped),
                    "erasable roles",
                )
                expected = {k: v for k, v in old.items() if k not in dropped}
                for ref in retired_rows(tag, b):
                    labels = exposed(ref, active[ref[1]], new)
                    require(
                        labels == list(physical_members[ref[1]]),
                        "retired index contents",
                    )
                    wid = key(ref[-1], 16)
                    expected[wid] = new[wid]
                require(
                    new == expected,
                    "retained union",
                )
            accesses.append((head, e, allowed))
        active.update(pending)
        for k in retired:
            del active[k]
    return accesses


class HistoricalMembers(dict):
    """Surviving bytes and later tombstones supported by this slot's own cut."""

    def __init__(self):
        super().__init__()
        self.erased = set()


def check_after_purge(state, frames, media, repo):
    """Use only the disclosed log and surviving Pack bytes for historical member lookup."""
    available = {k: m for k, m in state.catalog.items() if repo in (None, m[1])}
    require(available.keys() == media.keys(), "offline input")
    retired, tombstones = {}, {}
    bootstrap = None
    for raw, _, _, slots in frames:
        n = w.canonical(raw)[1]
        for r, t, b in disclose(slots):
            if t == 0:
                bootstrap = b[0]
            if t == 20:
                for mid in b[0]:
                    require((r, *mid) not in tombstones, "duplicate erasure")
                    tombstones[r, *mid] = n
            for reference in retired_rows(t, b):
                name = reference[1]
                require(
                    name not in retired
                    and name not in media
                    and w.retired_ref(reference)
                    and reference[0] == r,
                    "retired directory",
                )
                retired[name] = (n, reference)
    require(bootstrap == state.user, "disclosed genesis")
    final = {
        r: member_union(media[k] for k, m in available.items() if m[1] == r)
        for r in state.seeds
        if repo in (None, r)
    }
    for r, rows in final.items():
        require(
            all((r, *label[:2]) not in tombstones for label in rows),
            "erased physical copy",
        )
    active = {}
    accesses = []
    for raw, _, _, slots in frames:
        head = w.canonical(raw)
        n = head[1]
        entries = disclose(slots)
        for e in entries:
            r, t, b = e
            access = HistoricalMembers()
            if r is not None:
                for m in [*active.values(), *pools(e)]:
                    name = m[0]
                    if m[1] != r:
                        continue
                    if name in media:
                        refs = media[name].keys()
                    else:
                        require(name in retired, "missing prior directory")
                        at, reference = retired[name]
                        # At the rewrite itself the retired directory proves
                        # pre-state membership for the survival check only.
                        require(
                            (n < at or (n == at and reference in retired_rows(t, b)))
                            and reference == [r, name, m[4], m[5], m[3]],
                            "retirement cut",
                        )
                        refs = exposed(reference, m, final[r])
                    for label in refs:
                        red = tombstones.get((r, *label[:2]))
                        if red is not None:
                            require(
                                label[2] in (3, 4, 5)
                                and (
                                    n < red
                                    or (
                                        n == red and t == 20 and list(label[:2]) in b[0]
                                    )
                                ),
                                "redaction cut",
                            )
                            if n < red:
                                access.erased.add(label)
                            continue
                        require(label in final[r], "surviving closure")
                        access[label] = final[r][label]
            accesses.append((head, e, access))
        for e in entries:
            for reference in retired_rows(e[1], e[2]):
                require(active.pop(reference[1])[1] == reference[0], "retired origin")
            active.update({m[0]: m for m in pools(e)})
    require(active == available, "projected catalog")
    return accesses


def retired_rows(tag, body):
    return body[{20: 2, 21: 5}[tag]] if tag in (20, 21) else []


def attached(pool, rep, future):
    """Single-Digest pointer at this cut, including verified later erasure.

    Only previously certified directory membership can put a missing
    DataPack member in future. A missing manifest never qualifies.
    """
    from .log_fixtures import digest

    cm = key(rep, 2)
    raw = key(rep, 3)
    require(
        (cm in pool) != (raw in pool or raw in future), "ambiguous or absent attachment"
    )
    if cm not in pool:
        value = pool.get(raw)
        require(value is None or len(value) <= 262144, "oversize WholeBlob")
        return value, {raw}
    manifest = resolve(pool, rep, 2)
    require(w.chunks(manifest), "ChunkManifest shape")
    _, blob, size, pieces = manifest
    require(blob[0] == rep[0] and sum(n for _, n in pieces) == size, "manifest size")
    found = {cm}
    parts = []
    for d, length in pieces:
        k = key(d, 4)
        require(d[0] == rep[0] and (k in pool or k in future), "chunk scope")
        found.add(k)
        if k in pool:
            part = pool[k]
            require(len(part) == length and digest(part, d[0]) == d, "chunk binding")
            parts.append(part)
    if len(parts) != len(pieces):
        return None, found
    joined = b"".join(parts)
    require(digest(joined, blob[0]) == blob, "attachment identity")
    return joined, found


def published_content(allowed, file):
    blob, rep, chunked, _, size = file
    if not chunked:
        require(size <= 262144 and rep == blob, "whole reference")
        data = allowed[key(blob, 3)]
    else:
        _, target, total, chunks = resolve(allowed, rep, 2)
        require(target == blob and total == size, "manifest reference")
        parts = [allowed[key(d, 4)] for d, n in chunks]
        require([len(p) for p in parts] == [n for d, n in chunks], "chunk lengths")
        data = b"".join(parts)
    from .log_fixtures import digest

    require(len(data) == size and digest(data, blob[0]) == blob, "file binding")


def configured(allowed, policy, record, now):
    checks = dict(policy[5].items)
    cfg = checks[record[3]]
    spec = resolve(allowed, cfg[0], 11)
    require(
        record[4] == cfg[0]
        and record[5:7] == [cfg[2], cfg[1]]
        and record[7] in cfg[3]
        and record[11] == spec[3]
        and record[13] in cfg[4]
        and record[21] <= now
        and (cfg[5] is None or now - record[21] <= cfg[5])
        and record[12] == 0
        and record[14:17] == [0, True, True]
        and record[17] >= max(cfg[6] or 0, spec[9] or 0)
        and not spec[4]
        and record[10] is None,
        "configured check",
    )


def check_evidence(state, accesses, *, replaying=False):
    """Signed example at the declaring cut. No speculative execution on replay."""
    changes, branches, dispatch, reports, receipts, releases = {}, {}, {}, {}, {}, {}
    approvals = set()
    prior_ids = set()
    effects = {}
    checked = set()
    active_policy = {}
    signers = {}
    cuts = runner_prefix.snapshots(
        runner_prefix.commands(accesses), (h[1] for h, _, _ in accesses)
    )
    for head, e, allowed in accesses:
        r, t, b = e
        n, clock = head[1], head[5]
        future = allowed.erased if replaying else set()
        if t == 10:
            c, v, tree, intent = b[:4]
            rev = resolve(allowed, v, 6)
            files = flatten(allowed, tree)
            why = resolve(allowed, intent, 7)
            require(
                rev[1:3] == [r, c]
                and rev[6:8] == [tree, intent]
                and rev[11][0] == b[8]
                and rev[11][2] == b[9]
                and b[4] == []
                and b[5] == [v],
                "publication",
            )
            delta = rev[5]
            if delta[0] == 0:
                edits = dict(delta[1].items)
            else:
                edits = {}
                for j, d in enumerate(delta[1]):
                    _, idx, fc = resolve(allowed, d, 15)
                    require(
                        j == idx and edits.keys().isdisjoint(dict(fc.items)),
                        "file changes",
                    )
                    edits.update(fc.items)
            require(set(edits) == set(files), "exact empty-base splice")
            for d, kind in [
                (why[1], "prose"),
                (why[3], "trace"),
                (rev[10], "description"),
            ]:
                if d is None:
                    continue
                if kind == "trace":
                    raw, _ = attached(allowed, d, future)
                else:
                    require(
                        key(d, 3) in allowed or key(d, 3) in future, "missing prose"
                    )
                    raw = allowed.get(key(d, 3))
                if raw is None:
                    require(replaying, "unverified earlier attachment")
                elif kind == "prose":
                    require(w.prose(w.canonical(raw)), "IntentProse")
                else:
                    require(
                        (w.salted_text if kind == "description" else w.salted_bytes)(
                            w.canonical(raw)
                        ),
                        "salted description or trace",
                    )
            require(
                h("req", encode(logged_preimage(e))) == b[-2], "publish hash at cut"
            )
            for path, (mode, file) in files.items():
                require(
                    mode == 0 and edits[path] == [0, [*file, None, None]],
                    "file change",
                )
                published_content(allowed, file)
            changes[r, c] = rev
        if t == 12:
            record = w.canonical(b[0][0])
            rev = changes[r, record[2]]
            require(
                record[5] == rev[6]
                and record[7] != rev[11][0]
                and record[8] != rev[11][2]
                and record[10] != rev[11][5],
                "independent approval",
            )
            approvals.add((r, record[2]))
        if t == 13:
            runner_prefix.eligible(cuts[n], r, b[0])
            require(encode(b[0]) not in dispatch, "single dispatch")
            require(
                b[0][-1] == head[3]
                and h("job-req", encode([1, *b[0][:3], *b[1]])) == b[0][6],
                "dispatch binding",
            )
            if b[0][1] == 3:
                effect = r, tuple(b[1][8])
                prior = effects.get(effect)
                if prior is not None:
                    require(
                        prior[1] and prior[2] < n and prior[0][3] < b[0][3],
                        "prior durable NeverStarted",
                    )
                effects[effect] = b[0], False, n
            dispatch[encode(b[0])] = (n, b[1])
        if t == 14:
            sid, job, status, rid, _, added = b
            identity = runner_prefix.eligible(cuts[n], r, job)
            signers[8, tuple(sid)] = job
            require(
                tuple(job[:4]) not in prior_ids and tuple(sid) not in reports,
                "unique job",
            )
            prior_ids.add(tuple(job[:4]))
            msg, sig = resolve(allowed, sid, 8)
            if not replaying:
                state.crypto.verify("settlement", msg, job[5], sig)
            _, origin, inputs, (result, outcome) = w.canonical(msg)
            require(job[-1] <= head[3] and b[4] == inputs[7], "settled origin")
            require(origin == job and result == status, "settlement row")
            reports[tuple(sid)] = (outcome, status, inputs[5], n)
            if status == 3:
                require(
                    w.settlement(w.canonical(msg))
                    and outcome[1] <= clock + 60000
                    and outcome[2] is True,
                    "signed tombstone",
                )
                if job[1] == 3:
                    effect = r, tuple(inputs[8])
                    issued, done, when = effects[effect]
                    require(
                        issued == job and not done and when < n,
                        "external settlement order",
                    )
                    effects[effect] = job, True, n
            if status == 0:
                require(resolve(allowed, rid, 9) == outcome, "byte-exact Receipt")
                rec = w.canonical(outcome[0])
                if not replaying:
                    state.crypto.verify("receipt", outcome[0], job[5], outcome[1])
                require(
                    rec[1:4] == [r, job[5], job[2]]
                    and rec[21] <= clock + 60000
                    and rec[22] == inputs[9]
                    and rec[5:7] == list(reversed(identity)),
                    "receipt identity",
                )
                signers[9, tuple(rid)] = job
                receipts[tuple(rid)] = (rec, n)
                env = resolve(allowed, rec[13], 12)
                require(w.env(env), "environment fingerprint")
                if rec[19] is not None:
                    _, members = attached(allowed, rec[19], future)
                    require(len(members) <= 4096, "log membership")
                if env[2] is not None and key(env[2], 3) not in future:
                    values = resolve(allowed, env[2], 3)
                    require(
                        w.salted_env_map(values)
                        and values[2].items
                        and dict(values[2].items)
                        == {"WVN_CANDIDATE_DIR": "$WVN_RUN_DIR/work"},
                        "normalized salted fixture environment",
                    )
                candidate, base, scope_id, cs, strict = (
                    rec[8],
                    None,
                    rec[9],
                    rec[4],
                    rec[11],
                )
            elif status == 3:
                candidate, base, _, scope_id, cs, strict = inputs[:6]
            else:
                require(status == 1 and w.failure(outcome), "negative evidence")
                if outcome[10] is not None:
                    _, members = attached(allowed, outcome[10], future)
                    require(len(members) <= 4096, "failed log membership")
                if outcome[11] is not None and key(outcome[11], 3) not in future:
                    diagnostic = resolve(allowed, outcome[11], 3)
                    require(
                        w.salted_text(diagnostic)
                        and len(diagnostic[2].encode()) <= 16384,
                        "failed diagnostic",
                    )
                candidate, base, cs, scope_id = outcome[1:5]
                strict = True
            spec = resolve(allowed, cs, 11)
            require(
                (job[1] == 3 or spec[1] == job[2])
                and (status != 0 or spec[2] == env[1]),
                "job spec and environment",
            )
            scope = resolve(allowed, scope_id, 10)
            if scope[1]:
                require(scope[2] == [candidate], "whole scope")
            else:
                pages = [resolve(allowed, d, 14) for d in scope[2]]
                require(
                    [p[1] for p in pages] == list(range(len(pages)))
                    and sum(len(p[2].items) for p in pages) == scope[3]
                    and sum(len(p[3]) for p in pages) == scope[4],
                    "page closure",
                )
                # The example selects .rs files from the expanded candidate.
                files = flatten(allowed, candidate)
                require(len(pages) == 1 and spec[8] == ["**/*.rs"], "known scope")
                selected = {
                    p: [0, [v[0], v[3], v[4]]]
                    for p, (m, v) in files.items()
                    if m == 0 and p.endswith(".rs")
                }
                require(
                    encode(pages[0])
                    == encode([1, 0, selected, [[None, sorted(selected)]]]),
                    "scope expansion",
                )
            if job[1] != 0 or not strict or not spec[3] or not spec[6]:
                at, issued = dispatch[encode(job)]
                require(at < n and issued == inputs, "prior dispatch")
                if not replaying:
                    state.dispatch_required.add(encode(job))
            driver = changes[r, "chg_1"][6]
            require(
                inputs
                == [
                    candidate,
                    base,
                    driver,
                    scope_id,
                    cs,
                    strict,
                    0,
                    None,
                    inputs[8] if job[1] == 3 else None,
                    None,
                ]
                and job[6] == h("job-req", encode([1, *job[:3], *inputs])),
                "job request",
            )
        if t == 15:
            for kind, mid in zip((9, 9, 8), b[6:9], strict=True):
                require(
                    runner_prefix.eligible(cuts[n], r, signers[kind, tuple(mid)])
                    == tuple(b[2:4]),
                    "qualification platform or assurance",
                )
            strict, parity = [receipts[tuple(d)] for d in b[6:8]]
            require(
                strict[1] < n
                and parity[1] < n
                and strict[0][8] == parity[0][8] == b[5]
                and strict[0][11]
                and not parity[0][11],
                "parity",
            )
            failure, status, narrow, earlier = reports[tuple(b[8])]
            require(
                narrow and earlier < n and b[9] != b[5],
                "distinct strict negative control",
            )
            require(failure[11] is not None, "missing negative evidence")
            diagnostic = allowed.get(key(failure[11], 3))
            if diagnostic is None:
                require(
                    replaying and key(failure[11], 3) in future,
                    "unavailable qualification evidence",
                )
            else:
                text = w.canonical(diagnostic)
                require(w.salted_text(text) and b[10] in text[2], "diagnostic text")
            require(
                status == 1
                and failure[1] == b[9]
                and failure[3] == b[1]
                and failure[9] == 0,
                "qualification",
            )
        if t == 17:
            target = b[1]
            require(target[2] == branches.get((r, target[1])), "branch expected tip")
            require(target[3] == active_policy.get((r, target[1])), "base policy")
            policy = resolve(allowed, target[4], 13)
            for change, approval, rev, base, tree, projected, intent, _, _ in target[5]:
                require(projected is None and base is None, "first direct landing")
                require(
                    (r, change) in approvals
                    and w.canonical(approval[0])[3:6] == [target[1], rev, tree],
                    "approved head",
                )
                require(
                    resolve(allowed, rev, 6)[6:8] == [tree, intent]
                    and not resolve(allowed, tree, 1)[1],
                    "landing evidence",
                )
            files = flatten(allowed, target[5][-1][4])
            if ".wvn/policy.cbor" in files:
                mode, attrs = files[".wvn/policy.cbor"]
                require(
                    mode == 0
                    and not attrs[2]
                    and allowed[key(attrs[0], 3)] == encode(policy),
                    "policy in Tree",
                )
                require(
                    0 in state.roles_at(r, w.canonical(target[5][0][1][0])[8]),
                    "sample BootstrapPolicy owner",
                )
            else:
                require(not policy[5].items and not policy[8].items, "sample bootstrap")
            demand = dict(policy[7].items)[target[1]][9]
            require(len(demand) == len(target[6]), "landing checks")
            for name, d in zip(demand, target[6], strict=True):
                runner_prefix.eligible(cuts[n], r, signers[9, tuple(d)])
                rec, pos = receipts[tuple(d)]
                require(
                    pos < n and rec[3] == name and rec[8] == target[5][-1][4],
                    "landing row",
                )
                configured(allowed, policy, rec, clock)
                checked.add((n, name))
            branches[r, target[1]] = target[5][-1][2]
            active_policy[r, target[1]] = target[4]
        if t == 18:
            op, fields = b
            if op == 0:
                bundle = fields[0]
                runner_prefix.eligible(cuts[n], r, signers[9, tuple(bundle[7])])
                record, at = receipts[tuple(bundle[7])]
                policy = resolve(allowed, bundle[6], 13)
                track = dict(policy[8].items)[bundle[3]]
                require(
                    at < n
                    and record[3] == track[1]
                    and "main" in track[0]
                    and bundle[12] == track[2]
                    and active_policy[r, "main"] == bundle[6],
                    "prior build",
                )
                configured(allowed, policy, record, clock)
                checked.add((n, record[3]))
                require(
                    branches[r, "main"] == bundle[4]
                    and record[8] == bundle[5]
                    and record[13] == bundle[8]
                    and record[18] == bundle[11],
                    "build binding",
                )
                for _, (kind, artifact) in record[18].items:
                    require(
                        kind == 0
                        and not artifact[2]
                        and key(artifact[0], 3) in allowed,
                        "build member",
                    )
                for d, kind in [
                    (bundle[4], 6),
                    (bundle[5], 1),
                    (bundle[6], 13),
                    (bundle[7], 9),
                    (record[4], 11),
                    (record[13], 12),
                ]:
                    resolve(allowed, d, kind)
                require((r, bundle[2]) not in releases, "publish once")
                releases[r, bundle[2]] = (0, bundle)
            else:
                rel, verdict, ids = fields
                current, bundle = releases[r, rel]
                require(
                    current == 0 and verdict == 1 and len(ids) == len(bundle[-1]),
                    "release progression",
                )
                for d, check in zip(ids, bundle[-1], strict=True):
                    runner_prefix.eligible(cuts[n], r, signers[9, tuple(d)])
                    row, settled = receipts[tuple(d)]
                    require(
                        settled < n
                        and row[3] == check
                        and row[8] == bundle[5]
                        and row[21] <= clock,
                        "prior check",
                    )
                    policy = resolve(allowed, bundle[6], 13)
                    configured(allowed, policy, row, clock)
                    checked.add((n, check))
                releases[r, rel] = (verdict, bundle)
    return branches, releases, checked


def check(fixture, tool, temp):
    auth = Authority(tool, temp, fixture.requests)
    actions = list(slots_for_history(fixture.frames))
    auth.seeds = declared_seeds(actions, None)
    for n, f in enumerate(actions):
        auth.check_frame(n, f)
    media = check_packs(fixture, auth)
    online = check_catalog(auth.ordinals, media)
    result = check_evidence(auth, online)
    wanted = {(8, "rust:compile")}
    if len(actions) > 11:
        wanted.update({(11, "release:mobile"), (13, "smoke:boot")})
    require(result[-1] == wanted, "smoke policy coverage")
    require(
        queue_bytes(fixture.queue, w.canonical(fixture.frames[4])[3][0][2][2])
        == (True, False),
        "independent queue base check",
    )
    survivors = {k: v for k, v in media.items() if k in auth.catalog}
    if auth.retired_refs:
        rejects(
            lambda _: check_after_purge(auth, actions, media, None),
            None,
            "offline input",
        )
    directory_witness(auth.ordinals, online, media, survivors, auth)
    offline = check_after_purge(auth, actions, survivors, None)
    require(
        check_evidence(auth, offline, replaying=True) == result, "two-pass projection"
    )
    for i, repo in enumerate((None, "acme", "payroll", "web")):
        frames, seeds = inspect_stream(fixture, i, auth, auth.tips, actions)
        visible = {
            k: v for k, v in survivors.items() if repo in (None, auth.catalog[k][1])
        }
        views = check_after_purge(auth, frames, visible, repo)
        projected = check_evidence(auth, views, replaying=True)
        require(
            projected[-1] == (wanted if repo in (None, "acme") else set()),
            "scoped smoke policy",
        )
        for actual, whole in zip(projected[:2], result[:2], strict=True):
            require(
                actual == {k: v for k, v in whole.items() if repo in (None, k[0])},
                "visible history",
            )
        require(
            set(seeds) == (set(auth.seeds) if repo is None else {repo}),
            "seed disclosure",
        )
        for r in auth.seeds:
            if repo in (None, r):
                continue
            visible_bytes = (
                fixture.streams[i]
                + fixture.manifests[i]
                + b"".join(fixture.pages[i])
                + b"".join(
                    raw
                    for m, raw in zip(fixture.catalog, fixture.packs, strict=True)
                    if m[0] in visible
                )
            )
            require(
                # A signature can contain any three-byte substring. Check actual
                # encoded names, Pack keys and all 32 bytes of the seed instead.
                auth.seeds[r] not in visible_bytes
                and encode(r) not in visible_bytes
                and b"packs/" + r.encode() + b"/" not in visible_bytes,
                "sample disclosure",
            )
    return auth
