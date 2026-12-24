"""Mutation tests for the independent companion inventory, links and published examples."""

from copy import deepcopy
from pathlib import Path
import re
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from formal.runner import (
    GLOSSARY,
    PROTOCOL,
    RFC,
    catalog,
    oracle,
    protocol,
    core_wire,
    core_vectors,
    rings,
)
from formal.runner import (
    protocol_vectors as vectors,
    review,
    wire,
)


class CompanionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = PROTOCOL.read_text(encoding="utf-8")
        cls.rfc = RFC.read_text(encoding="utf-8")
        cls.gloss = GLOSSARY.read_text(encoding="utf-8")
        cls.register = review.REGISTER.read_text(encoding="utf-8")
        cls.pins = review.load()
        cls.suite = catalog.load()

    def inspect(self, source, rfc=None):
        return protocol.inspect(
            source, self.rfc if rfc is None else rfc, self.gloss, self.pins["version"]
        )

    def check(self, register, pins=None):
        protocol.check_map(
            self.suite, pins or self.pins, register, review.evidence_links, review.LINK
        )

    def test_operations_require_a_typed_fixture(self):
        operations = set(oracle.SINGLE_LOG)
        oracle.check_operations(operations)
        with self.assertRaisesRegex(RuntimeError, r"Missing \[216\]"):
            oracle.check_operations(operations - {216})
        with self.assertRaisesRegex(RuntimeError, "unexpected"):
            oracle.check_operations(operations | {oracle.SINGLE_LOG.stop})

    def test_single_log_operation_guide(self):
        path = Path(oracle.__file__).with_name("ORACLE.md")
        guide = path.read_text(encoding="utf-8")
        rows = [line for line in guide.splitlines() if re.match(r"^\| \d+ \|", line)]
        links = []
        for line in rows:
            match = re.fullmatch(
                r"\| (\d+) \| .+ \| .+ \| \[(\w+)\]\(([^)#]+)#L(\d+)\) \|",
                line,
            )
            self.assertIsNotNone(match, line)
            op, module, target, number = match.groups()
            proof = self.suite.proofs[module].path
            self.assertEqual((path.parent / target).resolve(), proof)
            branch = proof.read_text(encoding="utf-8").splitlines()[int(number) - 1]
            self.assertRegex(branch, rf"^\s*\| {op},")
            links.append(int(op))
        self.assertEqual(links, [131, 132, 133, *oracle.SINGLE_LOG])

    def test_denominators(self):
        actual = self.inspect(self.doc)
        self.assertEqual(len(actual), 48)
        self.assertEqual(set(actual), self.pins["protocol"].keys())
        self.assertEqual(len(protocol.TAGS), 22)
        self.assertEqual((len(rings.RING0), len(rings.RING1)), (21, 8))
        self.assertEqual(len(vectors.DOMAINS), 37)
        self.assertNotIn("S07", rings.GROUPS)
        self.assertEqual(set(self.pins["obligations"]), set(rings.GROUPS))
        self.assertIn((PROTOCOL, "protocol_sha256"), catalog.DOCUMENTS)
        self.assertIn(
            (PROTOCOL.parent / "vectors/verify_ring0_vectors.py", "vectors_sha256"),
            catalog.DOCUMENTS,
        )
        self.check(self.register)

    def test_retraction_priority_and_eviction_inputs(self):
        for fragment in (
            "from `dep_landed_on_branch` whenever Shape 3 does not hold",
            "strictly on immutable Merkle `Tree` metadata",
            "conflict_base_rev == BranchTip", "vt != vb && va != vb && va != vt",
            "absent, non-regular, chunked", "has mismatched", "unavailable/erased blob bytes",
        ):
            with self.subTest(fragment=fragment):
                self.assertIn(fragment, self.doc)
                with self.assertRaisesRegex(RuntimeError, "Missing reviewed"):
                    self.inspect(self.doc.replace(fragment, "obsolete"))

    def test_generator_citations(self):
        source = (PROTOCOL.parent / "vectors/verify_ring0_vectors.py").read_text()
        self.assertIn("PS-WIRE-LOG-05", protocol.references(source))
        with self.assertRaisesRegex(RuntimeError, "Unresolved"):
            protocol.references(source + "\n# PS-MUT-UNKNOWN-01")

    def test_missing_or_duplicate_clause(self):
        src = self.doc.splitlines()
        for name, n in protocol.clauses(self.doc).items():
            with self.subTest(name=name):
                with self.assertRaisesRegex(RuntimeError, "Duplicate primary"):
                    self.inspect(self.doc + "\n" + src[n - 1])
                with self.assertRaisesRegex(
                    RuntimeError, "Missing or unexpected primary"
                ):
                    self.inspect("\n".join(src[: n - 1] + src[n:]))
        with self.assertRaisesRegex(RuntimeError, "does not match"):
            self.inspect(self.doc.replace(self.pins["version"], "v99.99", 1))
        pins = deepcopy(self.pins["protocol"])
        del pins["PS-PROJ-06"]
        with self.assertRaisesRegex(RuntimeError, "missing fields"):
            protocol.validate(pins)

    def test_ranges_and_backlinks(self):
        for ref in (
            "PS-MUT-QUE-04",
            "PS-MUT-LAND-01..04",
            "PS-FOO-*",
            "PS-CORE-03..01",
            "PS-WIRE-LOG-07",
        ):
            with (
                self.subTest(ref=ref),
                self.assertRaisesRegex(RuntimeError, "Unresolved"),
            ):
                self.inspect(self.doc + "\n" + ref)
        with self.assertRaisesRegex(RuntimeError, "reference all"):
            self.inspect(self.doc, protocol.REF.sub("", self.rfc))
        with self.assertRaisesRegex(RuntimeError, "backlink"):
            self.inspect(self.doc, self.rfc.replace("./protocol-spec.md", "./none"))
        for leaf in (
            "./architecture-rfc.md",
            "../GLOSSARY.md",
            "../formal/check.py",
            "../formal/runner/review.toml",
            "./vectors/verify_ring0_vectors.py",
        ):
            with (
                self.subTest(leaf=leaf),
                self.assertRaisesRegex(RuntimeError, "backlink"),
            ):
                self.inspect(self.doc.replace(leaf, "./none"))

    def test_portable(self):
        for name in (
            "./protocol-spec.md",
            "./architecture-rfc.md#L4",
            "../GLOSSARY.md",
            "../formal/README.md",
        ):
            path, frag = review.resolve_link(PROTOCOL, name)
            self.assertTrue(path.is_file())
        for target in (
            "file:" + "/" * 3 + "sys/x",
            "%2Ftmp/file",
            "/" + PROTOCOL.name,
            "~me/x",
            "../.git/HEAD",
            "../.GiT/x",
            "../../outside",
            "%2e%2e/%2e%2e/x",
            "C:%5Ctmp%5Cx",
            "file%3A/x",
            "%00name",
        ):
            with self.subTest(target=target), self.assertRaises(RuntimeError):
                self.inspect(self.doc + "\n[extra](" + target + ")")
        self.assertIsNone(
            review.resolve_link(PROTOCOL, "https://www.rfc-editor.org/rfc/rfc8949")
        )

    def test_discriminants(self):
        self.assertEqual(set(core_wire.BODIES), set(range(22)))
        self.assertEqual(set(core_wire.COMMANDS), {2, 3, 4, 5, 6, 7, 8, 9, 17, 20})
        for n, name in enumerate(protocol.TAGS):
            text = (
                f"`{n}` (`{name}`)"
                if 2 <= n <= 8
                else (
                    "`PublishCheckpoint` / `AdvanceClock` (`9`)"
                    if n == 9
                    else f"`{name}` (`{n}`)"
                )
            )
            with self.subTest(tag=n):
                self.assertIn(text, self.doc)
                with self.assertRaises(RuntimeError):
                    self.inspect(self.doc.replace(text, "Unknown"))
        for i in (0, 1):
            self.assertNotEqual(core_wire.entry([None, 1, [i, None, 1]]), True)

    def test_core_limits_and_repeated_tags(self):
        for item in (
            "MAX_LOG_FRAME_ENTRIES = 64",
            "MAX_PACK_PAYLOAD_BYTES = 134_217_728",
            "MAX_ARTIFACT_MEMBERS = 4_096",
            "FASTCDC_NORMAL = 1_048_576",
            "MAX_PACK_ENTRIES = 262_144",
            "WRITER_READ_LEASE_MS = 10_000",
            "MAX_UPLOAD_SESSION_LIFETIME_MS = 1_800_000",
            "M = i64::MAX = 9_223_372_036_854_775_807",
            "4 = PolicyOwner",
            "10=ModuleMutate",
            "2_592",
            "4_627",
            "29_792",
            "wvn-jentry-v1",
            "wvn-coland-v1",
            "wvn-recover-job-v1",
            "0x003f_d90f_0353_0000",
            "0x0007_d90f_0353_0000",
            "10=ScopeManifest",
            "16=RetiredWidx",
            "MAX_HOST_MONO_DRIFT_MS = 500",
            "retired_refs: [RetiredPackRef; 1..256]",
            "replacement_packs: [CatalogedPackMeta; 1..64]",
            "wvn-upstream-bind-v1",
            "upstream_binding: ?Digest",
            "MAX_JOURNAL_FRAME_BYTES = 16_777_216",
            "MAX_BUNDLE_META_PAGE_BYTES = 16_777_216",
            "MAX_BUNDLE_META_PAGES = 65_536",
            "MAX_BUNDLE_META_PAGE_ROWS = 65_536",
            "MAX_MYERS_WORK_UNITS = 262_144",
            ">= 11_001 ms",
            "InventoryPlan.allScopes",
            "InventoryCut.unchanged",
            "Filter::Full",
            "Filter::Other",
            "ProjectionBudget.allFit",
            "2=WithdrawApprovals",
            "actor_id != sponsor_id",
            "target_branch: SlashId",
            "approvals_cleared_ordinal",
            "ERR_TIER3_UNLINKED_EXTERNAL_EFFECT",
            "MyersBudget.merge",
            "landed_co_land_groups",
            "Idem(scope_repo, actor_or_node, idem_key)",
            "RepoExternalOp(SegmentId, Digest)",
            "upstream_candidate: ?[SegmentId, SlashId, Digest, Digest, bstr(32)]",
            "regen_context: ?[approved_base_tree: ?Digest, approved_tree: Digest, target_base_tree: Digest]",
            "co_land_group: ?CoLandGroupSpec",
            "ERR_COLAND_GROUP_ALREADY_LANDED",
            "ERR_INCOMPLETE_COLAND_GROUP",
            "ERR_WRITER_AUTO_NOT_QUEUED",
            "member_nonce: bstr(32)",
            "sorted_by_cbor([MemberTag_1 .. MemberTag_k])",
            "SetAccessGrant::SetPrimaryBranch",
            "QueueAdmissionFence.consumed",
            "ERR_AUTO_ENQUEUE_BLOCKED",
            "ERR_AUTO_ENQUEUE_UNLANDED_BASE",
            "ERR_QUEUE_CALLER_REVOKED",
            "T_i.actor_id",
            "h ∈ ch.landed_revs",
            "bad_touched != ∅",
            "CleanAutoRestack3Way(bad[p], pre_bad[p], tip[p])",
            "r > ord_idx",
            "expected_tip != revert_rev_id",
            "Principal(a)",
            "Role(null, sponsor, 0)",
            "caller-authenticated unconstrained solo `Enqueue`",
            "View.queue_entries",
            "View.dep_landed_on_branch",
            "View.constrained_auto_enq_blocked",
            "lo <= len(utf8(s)) <= hi",
            "ERR_COLAND_GROUP_DUPLICATE_REPO",
            "ERR_COLAND_GROUP_MISMATCH",
            "Principal(T_i.actor_id), GlobalId(T_i.actor_id)",
            "RepoBranchTip(repo_id, null)",
            "waived_consumers: [[SegmentId, SlashId, ScopedId]; 0..128]",
            "repo_primary_branch",
            "ERR_BRANCH_PROTECTION_DOWNGRADE",
            "lockfile_blob_id: ?Digest",
            "LockReach.closed",
            "ERR_BUNDLE_META_CAPACITY_EXCEEDED",
            "ERR_JOURNAL_FRAME_TOO_LARGE",
            "wvn-widx-v1",
            "`QueueTransition` (`16`)",
            "tag: u8(0..21)",
            "`S07` folded into `S06`",
        ):
            with self.subTest(item=item):
                self.assertIn(item, self.doc)
                with self.assertRaises(RuntimeError):
                    self.inspect(self.doc.replace(item, "wrong"))

    def test_scoped_restack_and_admission_guards(self):
        # Alter one clause while leaving the second occurrence intact.
        for term in (
            "MAX_MYERS_WORK_UNITS = 262_144",
            "MAX_PATIENCE_WORK_UNITS = 1_048_576",
            "len(ma) + len(mb) > 128",
            "ERR_CHANGE_ALREADY_QUEUED",
        ):
            matches = list(re.finditer(re.escape(term), self.doc))
            self.assertGreaterEqual(len(matches), 2)
            for match in matches:
                i = match.start()
                with self.subTest(term=term, index=i):
                    with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
                        self.inspect(self.doc[:i] + self.doc[i:].replace(term, "wrong", 1))
        for before, after in (
            ("immediately before every", "immediately after every"),
            ("all Patience partitions and both merge alignments", "one merge alignment"),
            ("segments matching", "basenames matching"),
            ('".md"', '".bad"'),
            ("across every Branch", "on the current Branch"),
            ("`7` if `Abandoned`, `2` if", "`7` if `Abandoned`, `4` if queued elsewhere, `2` if"),
        ):
            with self.subTest(before=before):
                self.assertIn(before, self.doc)
                with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
                    self.inspect(self.doc.replace(before, after))

    def test_queue_summaries(self):
        for phrase in ("ERR_CHANGE_ALREADY_QUEUED", "last queued with a declared"):
            for index in (0, 1):
                texts = [self.rfc, self.gloss]
                with self.subTest(term=phrase, document=index):
                    self.assertIn(phrase, texts[index])
                    texts[index] = texts[index].replace(phrase, "wrong")
                    with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
                        protocol.inspect(self.doc, *texts, self.pins["version"])

    def test_queue_constraint_lifetime(self):
        # Break each end of the rule on its own. The same words elsewhere
        # in the companion must never suffice for a missing clause.
        mutations = (
            (r"co_land_group != null \|\| depends_on_change != null", "co_land_group != null"),
            (r"co_land_group != null \|\| depends_on_change != null", "depends_on_change != null"),
            (r"co_land_group != null \|\| depends_on_change != null",
             "co_land_group != null && depends_on_change != null"),
            ("co_land_group == null && depends_on_change == null", "co_land_group == null"),
            ("declared `depends_on_change != null` or inside", "declared dependency and inside"),
            ("—never by `PublishRevision`", " or `PublishRevision`"),
            ("View.constrained_auto_enq_blocked", "View.auto_enq_blocked"),
            ("auto_enq_blocked, constrained_auto_enq_blocked, landed_co_land_groups",
             "auto_enq_blocked, landed_co_land_groups"),
        )
        self.inspect(self.doc)
        for before, after in mutations:
            with self.subTest(before=before, after=after):
                self.assertIn(before, self.doc)
                with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
                    self.inspect(self.doc.replace(before, after))
        # PS-WIRE-TOK-01 and PS-MUT-QUE-01 both require the union.
        union = "auto_enq_blocked ∪ constrained_auto_enq_blocked"
        self.assertEqual(self.doc.count(union), 2)
        for start in (self.doc.index(union), self.doc.rindex(union)):
            with self.subTest(start=start):
                with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
                    self.inspect(self.doc[:start] + self.doc[start:].replace(union, "auto_enq_blocked", 1))
        with self.assertRaisesRegex(RuntimeError, "Missing reviewed protocol term"):
            self.inspect(self.doc, self.rfc.replace("non-paired/non-dependent", "non-paired"))

    def test_projection_and_ring_assignment(self):
        for text in (
            *rings.MACHINES,
            "[0, SegmentId]",
            "[1, SegmentId]",
            "abstract_projection: cbor",
        ):
            with self.subTest(item=text), self.assertRaises(RuntimeError):
                self.inspect(self.doc.replace(text, "wrong"))
        for id in rings.GROUPS:
            with self.subTest(group=id):
                rows = deepcopy(self.pins["obligations"])
                rows[id]["ring"] = 1 - rows[id]["ring"]
                with self.assertRaisesRegex(RuntimeError, "ring assignment"):
                    review.decisions(rows)

    def test_one_way_and_incorrect_links(self):
        first = next(
            line
            for line in self.register.splitlines()
            if line.startswith("| [PS-CORE-01]")
        )
        evidence = re.search(r"\[\w+\.\w+\]\([^)]+#L\d+\)", first)[0]
        marker = re.search(
            r"\*\*Conflict [A-Z]\d\d(?:, [A-Z]\d\d)*\*\* ",
            self.register[self.register.index(first) :],
        )
        for old, new in (
            (
                "[PS-CORE-01](../docs/protocol-spec.md#L10)",
                "[PS-CORE-01](../docs/protocol-spec.md#L3)",
            ),
            ("[A01](#L", "[A02](#L"),
            ("[PS-CORE-01](#L", "[PS-CORE-02](#L"),
            (evidence, ""),
            (marker[0], "") if marker else (first, first + "\n" + first),
        ):
            with self.subTest(old=old):
                self.assertIn(old, self.register)
                start = (
                    0
                    if old.startswith("[PS-CORE-01](#L")
                    else self.register.index(first)
                )
                text = self.register[:start] + self.register[start:].replace(
                    old, new, 1
                )
                with self.assertRaises(RuntimeError):
                    self.check(text)

    def test_git_widths(self):
        for item in ("[0, bstr(20)]", "[1, bstr(32)]"):
            with (
                self.subTest(item=item),
                self.assertRaisesRegex(RuntimeError, "protocol term"),
            ):
                self.inspect(self.doc.replace(item, "wrong"))

    def test_cross_ring_reference(self):
        self.assertEqual(protocol.MAPPED - protocol.SCOPE, set(rings.RING1))
        for key, groups in protocol.CROSSINGS.items():
            for group in groups:
                with self.subTest(key=key, group=group):
                    pins = deepcopy(self.pins["protocol"])
                    row = pins[key]
                    self.assertIn(group, row["groups"])
                    row["groups"].remove(group)
                    row.pop("blocks", None)
                    with self.assertRaisesRegex(RuntimeError, "cross-ring"):
                        protocol.validate(pins)
        pins = deepcopy(self.pins["protocol"])
        pins["PS-WIRE-LOG-03"]["groups"].append("E02")
        with self.assertRaisesRegex(RuntimeError, "cross-ring"):
            protocol.validate(pins)

    def test_conflict_projection(self):
        pins = deepcopy(self.pins)
        choice = pins["obligations"]["S02"]
        choice["spec"] = "Partial" if choice["spec"] == "Conflict" else "Conflict"
        with self.assertRaisesRegex(RuntimeError, "blocker list"):
            self.check(self.register, pins)
        pins = deepcopy(self.pins["protocol"])
        pins["PS-WIRE-LOG-01"]["blocks"] = ["V01"]
        with self.assertRaisesRegex(RuntimeError, "conflict assignment"):
            protocol.validate(pins)

    def test_published_vectors(self):
        import re

        def values(n):
            return [
                bytes.fromhex(v)
                for v in re.findall(
                    r"(?<![a-f0-9])(?:[a-f0-9]{2}){5,}(?![a-f0-9])",
                    self.doc.splitlines()[n - 1],
                )
            ]

        checked = (
            (103, 126, 2),
            (106, 5, 1),
            (107, 320, 1),
            (108, 86, 7),
            (109, 204, 6),
            (110, 436, 13),
            (113, 159, 1),
            (114, 159, 1),
            (123, 58, core_wire.header),
            (126, 93, core_wire.header),
            (128, 831, core_wire.settlement),
        )
        for n, size, test in checked:
            with self.subTest(n=n):
                obj = values(n)[0]
                self.assertEqual(len(obj), size)
                decoded = core_wire.canonical(obj)
                validator = core_wire.MEMBERS[test] if type(test) is int else test
                self.assertTrue(validator(decoded))
                self.assertEqual(wire.encode(decoded), obj)
                with self.assertRaises(ValueError):
                    core_wire.canonical(obj + b"\x00")
                with self.assertRaises(ValueError):
                    core_wire.canonical(obj[:-1])
        self.assertNotEqual(values(113)[1], values(114)[1])
        self.assertEqual(len([v for v in values(125) if len(v) == 32]), 16)
        self.assertEqual(values(123)[1], values(125)[0])
        for n in (105, 111):
            self.assertEqual(len(values(n)[0]), 64)

    def test_all_log_shapes(self):
        entries = list(core_vectors.entries())
        self.assertEqual({e[1] for e in entries}, set(range(22)))
        for obj in entries:
            e = core_wire.canonical(wire.encode(obj))
            with self.subTest(tag=obj[1]):
                self.assertTrue(core_wire.entry(e))
                self.assertFalse(core_wire.entry([e[0], e[1], e[2][:-1]]))
                self.assertFalse(core_wire.entry([e[0], 22, e[2]]))
                self.assertFalse(core_wire.entry([e[0], False, e[2]]))
                self.assertFalse(core_wire.entry([e[0], e[1], e[2] + [None]]))

    def test_branch_bound_approval_and_withdrawal(self):
        slots = {e[1]: e for e in core_vectors.entries()}
        landing = deepcopy(slots[17])
        window = landing[2][1]
        vote = window[5][0][1]
        approval = core_wire.canonical(vote[0])
        self.assertEqual(len(approval), 12)
        self.assertEqual(approval[3], window[1])
        self.assertTrue(core_wire.entry(landing))
        window[1] = "release/stable"
        self.assertFalse(core_wire.entry(landing))
        approval[3] = window[1]
        vote[0] = wire.encode(approval)
        self.assertTrue(core_wire.entry(landing))
        vote[0] = wire.encode(approval[:3] + approval[4:])
        self.assertFalse(core_wire.entry(landing))
        for kind in (0, 1, 2, 3, True, None):
            e = deepcopy(slots[11])
            e[2][1] = kind
            self.assertEqual(core_wire.entry(e), type(kind) is int and kind < 3)
        publication = deepcopy(slots[10])
        self.assertTrue(core_wire.entry(publication))
        publication[2][7] = []
        self.assertFalse(core_wire.entry(publication))

    def test_queue_width_and_consumer_binding(self):
        group = "0" * 26
        for width in (0, 1, 2, 16, 17, True):
            for nonce in (bytes(31), bytes(32), bytes(33), None):
                binding = [group, nonce, width, core_vectors.D]
                op = [0, [1, "main", "c", core_vectors.D, None, binding]]
                self.assertEqual(core_wire.queue(op), 2 <= width <= 16 and nonce == bytes(32))
        for bad in (group, [group, 2], [group, bytes(32), 2, True]):
            op[1][-1] = bad
            self.assertFalse(core_wire.queue(op))
        op[1][-1] = None
        self.assertTrue(core_wire.queue(op))
        window = next(e[2][1] for e in core_vectors.entries() if e[1] == 17)
        row = ["other", "release/main", core_vectors.D]
        for extra in ([], [b""], [bytes(31)], [bytes(32)], [bytes(33)], [None]):
            window[7] = [row + extra]
            self.assertEqual(core_wire.window(window), extra == [bytes(32)])

    def test_qualified_waiver_bounds(self):
        head = ["r", "main", None, *([core_vectors.D] * 3)]
        for n, m in ((0, 0), (0, 1), (1, 0), (127, 1), (1, 127), (1, 128), (128, 1)):
            local = [f"c{i}" for i in range(n)]
            consumers = [["other", "main", f"c{i}"] for i in range(m)]
            payload = [*head, local, consumers, "reason"]
            vote = core_vectors.command(17, payload)
            allowed = 1 <= n + m <= 128
            self.assertEqual(core_wire.override_command(payload), allowed)
            self.assertEqual(core_wire.override([local, consumers, [vote], "reason"]), allowed)
        self.assertFalse(core_wire.override_command([*head, ["test"], "reason"]))
        self.assertFalse(core_wire.override_command([*head, [], ["test"], "reason"]))

    def test_dot_segments_are_not_identifiers(self):
        for dot in (".", ".."):
            self.assertFalse(core_wire.segment(dot))
            for path in (f"{dot}/x", f"x/{dot}", f"x/{dot}/y"):
                self.assertFalse(core_wire.slash(path))
                self.assertFalse(core_wire.scoped(path))
            self.assertFalse(core_wire.scoped(f"x:{dot}/y"))
        for path in (".wvn", "...", "a..", ".hidden"):
            self.assertTrue(core_wire.segment(path))
            self.assertTrue(core_wire.scoped(f"build:{path}/doc"))

    def test_reader_and_writer_footprints(self):
        from formal.runner.frame_access import independent

        for read, write, collides in (
            (["RepoBranchTip", "r", None], ["RepoBranchTip", "r", "main"], True),
            (["RepoBranchTip", "r", None], ["RepoBranchTip", "other", "main"], False),
            (["RepoBranchTip", "r", "next"], ["RepoBranchTip", "r", "main"], False),
            (["Principal", "a"], ["Principal", "a"], True),
            (["GlobalId", "a"], ["GlobalId", "a"], True),
            (["RepoQueue", "r", "main"], ["RepoQueue", "r", "main"], True),
            (["RepoQueue", "r", "main"], ["RepoQueue", "r", "next"], False),
            (["RepoQueue", "r", "main"], ["RepoQueue", "other", "main"], False),
            (["RepoTier3Wildcard", "r"], ["RepoExternalOp", "r", core_vectors.D], True),
            (
                ["RepoTier3Wildcard", "r"],
                ["RepoIrreversible", "r", None, 0, "state"],
                True,
            ),
            (
                ["RepoTier3Wildcard", "r"],
                ["RepoExternalOp", "s", core_vectors.D],
                False,
            ),
        ):
            slots = [[[wire.encode(read)], []], [[], [wire.encode(write)]]]
            with self.subTest(read=read, write=write):
                self.assertEqual(independent(slots), not collides)
                self.assertEqual(independent(slots[::-1]), not collides)

    def test_release_discriminant(self):
        pub = next(e for e in core_vectors.entries() if e[1] == 18 and e[2][0] == 0)
        scope, t, (_, payload) = core_wire.canonical(wire.encode(pub))
        self.assertFalse(core_wire.entry([scope, t, payload]))
        self.assertTrue(core_wire.entry([scope, t, [0, payload]]))
        self.assertFalse(core_wire.entry(["foreign", t, [0, payload]]))

    def test_core_widths(self):
        for pred, widths in (
            (core_wire.digest, core_wire.DIGEST_SIZES),
            (core_wire.signature, core_wire.SIGNATURE_SIZES),
        ):
            for alg, w in widths.items():
                with self.subTest(alg=alg):
                    for width in (w - 1, w, w + 1):
                        self.assertEqual(pred([alg, bytes(width)]), width == w)
                    self.assertFalse(pred([0, bytes(w)]))

    def test_singleton_and_group_bounds(self):
        item = core_vectors.issue()
        for i in (0, 1, 2, 64, 65):
            # Footprints are checked after shape recognition.
            frame = core_vectors.frame([item] * i)
            self.assertEqual(core_wire.shape(frame), 1 <= i <= 64)
        for e in core_vectors.entries():
            if e[1] in (0, 1, 20):
                f = core_vectors.frame([e, item])
                self.assertFalse(core_wire.shape(core_wire.canonical(wire.encode(f))))

    def test_map_order_compares_bytes(self):
        # False and zero compare equal in Python. They are distinct protocol keys.
        value = wire.Map(((0, None), (False, None)))
        self.assertEqual(wire.decode(wire.encode(value)), value)
        for raw in ("a200010002", "a2f4f600f6", "a262616101616202"):
            with (
                self.subTest(raw=raw),
                self.assertRaisesRegex(ValueError, "ERR_MAP_KEY_ORDER"),
            ):
                wire.decode(bytes.fromhex(raw))


if __name__ == "__main__":
    unittest.main()
