"""PS-PROJ-08 on each prefix of the five independent signed histories.

The fixture histories have one GlobalAdmin and no change of that key.
Use a fresh manifest for every distinct cut and filter, including the
genesis-only prefix. Prefix media represents the Store at that instant.
After a purge we use only the surviving inventory for *that* cut.
"""

from types import SimpleNamespace
import struct
from .sqlite_core import inventory_order
from .wire import encode, decode, require
from .log_fixtures import FixtureKey, components, incarnation, named
from .log_bytes import Signatures, declared_seeds, inspect_stream, slots_for_history
from .history_fold import check_after_purge, check_evidence, check_packs


class PrefixBundles:
    def __init__(self, tool, temp):
        self.signer = FixtureKey(tool, temp, 2, "alice_root")
        self.crypto = Signatures(tool, temp)
        self.crypto.enroll(self.signer.kid, self.signer.vk)
        self.observed = {}
        self.filters = 0
        self.seals = []

    def project(self, fixture, authority, images):
        require(self.signer.kid == authority.admin, "canonical test signer")
        source = check_packs(fixture, authority)
        actions = list(slots_for_history(fixture.frames))
        results = [None]
        self.seals.clear()
        for n in range(1, len(actions) + 1):
            prefix = actions[:n]
            state, rebuilt = images[n]
            require(rebuilt, "incomplete prefix projection")
            _, cursor, epoch, clock, _ = state[0][0]
            tips = authority.tips[:n]
            require(cursor == n, "wrong prefix")
            seeds = declared_seeds(prefix, None)
            require(set(seeds) == {r for (r,) in state[7]}, "creation roster")

            def roles_at(repo, actor):
                granted = {
                    role
                    for r, p, kind, role in state[11]
                    if (r, p, kind) == (repo, actor, 0)
                }
                # The sample's genesis administrator holds the sole global role.
                return granted | ({0} if actor == authority.user else set())

            reds_at_cut, refs_at_cut = inventory_order(state[1], state[3], state[16])
            view = SimpleNamespace(
                roles_at=roles_at,
                catalog={name: decode(raw) for name, _, raw in state[2]},
                redactions=reds_at_cut,
                retired_refs={r[1]: r for r in refs_at_cut},
                admin=self.signer.kid,
                crypto=self.crypto,
                user=authority.user,
                seeds=seeds,
            )
            require(
                all(
                    view.retired_refs[k] == authority.retired_refs[k]
                    for k in view.retired_refs
                ),
                "signed RetiredPackRefs",
            )
            require(
                view.user == prefix[0][3][0][1][2][0]
                and (encode(view.admin), view.user) in state[6],
                "genesis admin",
            )
            prefix_rows = [
                (frame, components(seeds, j, [e for _, e in frame[-1]]))
                for j, frame in enumerate(prefix)
            ]
            full = None
            values = []
            for i, scope in enumerate((None, "acme", "payroll", "web")):
                if scope is not None and scope not in seeds:
                    continue

                def keep(repo, target=scope):
                    return target is None or repo == target

                media = {k: source[k] for k, v in view.catalog.items() if keep(v[1])}
                coverage = [view.catalog[k] for k in sorted(media)]
                reds = [r for r in view.redactions if keep(r[0])]
                retired_refs = [v for v in refs_at_cut if keep(v[0])]
                # Each emitted prefix stream has its own page and terminal digest.
                data = encode([1, 0, coverage, reds, retired_refs])
                info = [
                    1,
                    incarnation(epoch, n),
                    scope,
                    clock,
                    n,
                    tips[-1],
                    len(coverage),
                    len(reds),
                    len(retired_refs),
                    [named("bundle-page", data)],
                ]
                raw = encode(info)
                if raw not in self.observed:
                    self.observed[raw] = encode(self.signer.signed("bundle", info))
                envelope = self.observed[raw]
                stream = bytearray()
                for frame, leaves in prefix_rows:
                    slots = [
                        [0, e] if e[0] is None or keep(e[0]) else [1, d]
                        for (_, e), d in zip(frame[3], leaves, strict=True)
                    ]
                    body = encode([*frame[:3], slots])
                    stream.extend(struct.pack(">I", len(body)))
                    stream.extend(body)
                demo = SimpleNamespace(
                    manifests={i: envelope},
                    pages={i: [data]},
                    streams={i: bytes(stream)},
                )
                disclosed, visible_seeds = inspect_stream(demo, i, view, tips, prefix)
                require(
                    visible_seeds == {r: s for r, s in seeds.items() if keep(r)},
                    "visibility",
                )
                self.seals.append((envelope, [data], self.crypto.observed[-1]))
                # Frame signatures were verified before this run. inspect_stream
                # matches each header and slot to that signed source, rechecks
                # the commitment and authenticates this new manifest.
                visible = check_after_purge(view, disclosed, media, scope)
                result = check_evidence(view, visible, replaying=True)
                if i == 0:
                    full = result
                for scoped, whole in zip(result[:2], full[:2], strict=True):
                    require(
                        scoped == {k: v for k, v in whole.items() if keep(k[0])},
                        "prefix projection",
                    )
                require(
                    result[2] == (full[2] if keep("acme") else set()), "policy evidence"
                )
                values.append(
                    [
                        scope,
                        [
                            tips[0],
                            tips[-1],
                            n,
                            len(coverage),
                            len(reds),
                            len(retired_refs),
                            sorted(result[2]),
                        ],
                    ]
                )
                self.filters += 1
            require(len(values) == 1 + len(seeds), "partial filter map")
            results.append(values)
        return results
