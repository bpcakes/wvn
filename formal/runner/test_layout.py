"""Fast layout regressions. All mutations are confined to disposable checkouts."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest


class LayoutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Take one read-only byte snapshot. A development edit halfway
        # through the run must not change the baseline for later tests.
        source = Path(__file__).resolve().parents[1]
        paths = [
            source.parent / item
            for item in (
                "GLOSSARY.md",
                "docs/architecture-rfc.md",
                "docs/protocol-spec.md",
                "docs/vectors/verify_ring0_vectors.py",
            )
        ]
        paths.extend(
            p for p in source.rglob("*") if "__pycache__" not in p.parts and p.is_file()
        )
        cls.snapshot = [(p.relative_to(source.parent), p.read_bytes()) for p in paths]

    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="wvn-layout-")
        self.addCleanup(work.cleanup)
        self.root = Path(work.name) / "wvn"
        self.formal = self.root / "formal"
        parents = set()
        for relative, content in self.snapshot:
            target = self.root / relative
            if target.parent not in parents:
                target.parent.mkdir(parents=True, exist_ok=True)
                parents.add(target.parent)
            target.write_bytes(content)
        self.specs = self.formal / "specs"
        self.index = self.specs / "README.md"

    def cli(self, *args, status=0):
        proc = subprocess.run(
            [sys.executable, "-B", self.formal / "check.py", *args],
            cwd=self.root.parent,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=30,
        )
        self.assertEqual(proc.returncode, status, proc.stdout)
        self.assertNotIn("Traceback", proc.stdout)
        return proc.stdout

    def reject(self, expected):
        self.assertIn(expected, self.cli("--inventory-only", status=1))

    def edit(self, path, old, new):
        original = path.read_text(encoding="utf-8")
        self.assertTrue(old in original, f"{old!r} missing in {path.name}")
        path.write_text(original.replace(old, new, 1), encoding="utf-8")

    def test_inventory_and_index_are_reproducible(self):
        before = self.index.read_bytes()
        self.cli("--write-index")
        self.assertEqual(before, self.index.read_bytes())
        self.assertIn("PASS inventory", self.cli("--inventory-only"))
        self.assertIn("portable", self.cli("--list"))
        self.assertFalse(list(self.formal.rglob("*.olean")))
        self.assertFalse(list(self.formal.rglob("*.pyc")))

    def test_disconnected_single_log_oracle(self):
        # The eviction/lease join also imports QueueOracle. Removing
        # only the direct import leaves the decision reachable.
        dependency = "import QueueOracle\n"
        self.edit(self.specs / "oracle/Oracle.lean", dependency, "\n")
        self.cli("--write-index")
        self.assertIn("PASS inventory", self.cli("--inventory-only"))
        for path in self.specs.glob("*/*.lean"):
            if dependency in path.read_text(encoding="utf-8"):
                self.edit(path, dependency, "")
        self.cli("--write-index")
        self.reject("Unlinked decision domains in Oracle.lean: ['QueueOracle']")

    def test_trace_guide_corpus_counts(self):
        models = [
            m
            for f in self.specs.glob("*/suite.toml")
            for m in tomllib.loads(f.read_text()).get("tlc", {}).values()
        ]
        controls = sum(len(m["controls"]) for m in models)
        witnesses = sum(len(m["witnesses"]) for m in models)
        guide = (self.formal / "traces/README.md").read_text()
        self.assertIn(
            f"{controls} negative controls and {witnesses} reachability witnesses for {len(models)} models",
            guide,
        )

    def test_new_area(self):
        area = self.specs / "sample_area"
        area.mkdir()
        (area / "suite.toml").write_text(
            'title = "Sample | extension"\n[lean.ExtraExample]\n'
            'namespace = "Wvn.Sample"\naudit = ["reflexive"]\n'
        )
        (area / "ExtraExample.lean").write_text(
            "import Closure\nnamespace Wvn.Sample\n"
            "theorem reflexive (n : Nat) : n = n := rfl\n"
            "#print axioms reflexive\nend Wvn.Sample\n"
        )
        self.reject("index is stale")
        self.cli("--write-index")
        self.reject("Missing register entry")
        register = self.formal / "COVERAGE.md"
        text = register.read_text()
        row = next(row for row in text.splitlines() if row.startswith("| S02 |"))
        self.edit(
            register,
            row,
            row.replace(
                "** · [RFC",
                "** · [ExtraExample.reflexive](specs/sample_area/ExtraExample.lean#L3) · [RFC",
                1,
            ),
        )
        self.assertIn("sample_area", self.cli("--list"))
        self.assertIn(r"Sample \| extension", self.index.read_text())
        self.assertIn(
            "ExtraExample](sample_area/ExtraExample.lean)", self.index.read_text()
        )
        self.cli("--inventory-only")

    def test_file_outside_the_declared_area(self):
        sub = self.specs / "packs/accidental"
        sub.mkdir()
        (sub / "Orphan.lean").touch()
        self.reject("Unregistered or missing formal files")

    def test_unregistered_config_at_root(self):
        (self.formal / "Extra.cfg").touch()
        self.reject("Unregistered or missing formal files")

    def test_duplicate_module_name(self):
        shutil.copytree(self.specs / "changes", self.specs / "duplicate")
        self.reject("Duplicate lean module")

    def test_duplicate_audit(self):
        self.edit(self.specs / "changes/suite.toml", '"orderedLower"', '"upper"')
        self.reject("Duplicate names")

    def test_conflicting_model_checks(self):
        self.edit(self.specs / "journal/suite.toml", '"NoStaleRead"', '"Finish"')
        self.reject("Conflicting TLC checks")

    def test_import_cycle(self):
        p = self.specs / "packs/Closure.lean"
        p.write_text("import Evolog\n" + p.read_text())
        self.reject("Lean import cycle")

    def test_unknown_import(self):
        self.edit(
            self.specs / "changes/Evolog.lean", "import Closure", "import NotRegistered"
        )
        self.reject("Unregistered imports")

    def test_unregistered_theorem(self):
        self.edit(
            self.specs / "compaction/ArchiveLedger.lean",
            "namespace Wvn.ArchiveLedger",
            "namespace Wvn.ArchiveLedger\nprivate theorem extra : True := True.intro",
        )
        self.reject("Unregistered Lean theorems")

    def test_missing_audit(self):
        self.edit(
            self.specs / "compaction/ArchiveLedger.lean", "#print axioms allStored", ""
        )
        self.reject("Missing or unexpected #print axioms")

    def test_unpaired_model(self):
        (self.specs / "journal/LogAppenderMachine.cfg").unlink()
        self.reject("LogAppenderMachine.cfg")

    def test_changed_progress_property(self):
        self.edit(self.specs / "journal/LogAppenderMachine.cfg", "PROPERTY Finish", "")
        self.reject("differs from the reviewed checks")

    def test_missing_control(self):
        self.edit(
            self.specs / "journal/LogAppenderMachine.tla", '"IgnoreEpoch"', '"Other"'
        )
        self.reject("Missing control")

    def test_changed_anchor(self):
        p = self.formal / "COVERAGE.md"
        link = re.search(r"\[(\w+\.\w+)\]\([^)]+\.lean#L\d+\)", p.read_text())
        self.assertIsNotNone(link)
        self.edit(p, "[" + link[1] + "]", "[Different.claim]")
        self.reject("incorrect evidence label")

    def test_named_property_keeps_its_anchor(self):
        path = self.formal / "COVERAGE.md"
        self.edit(
            path, "[LogAppenderMachine.BoundedAge]", "[LogAppenderMachine.Disjoint]"
        )
        self.reject("incorrect evidence label")

    def test_absolute_guidance_link(self):
        path = self.formal / "README.md"
        with path.open("a", encoding="utf-8") as doc:
            doc.write("\n[local](" + path.as_uri() + ")\n")
        self.reject("Nonportable link")

    def test_module_requires_stage_two_for_conformance(self):
        for command in ("--record", "--area=journal", "--require-spec-complete"):
            self.assertIn(
                "only be combined", self.cli(command, "--module", "wvn-git", status=2)
            )
        self.assertIn(
            "Required conformance  Ring 0 plus wvn-host",
            self.cli("--require-complete", "--module", "wvn-host", status=2),
        )

    def test_eight_models_and_module_partition(self):
        listed = self.cli("--list")
        modules = tomllib.loads((self.specs / "modules.toml").read_text())
        deferred = {p for module in modules.values() for p in module}
        proofs = set()
        models = set()
        for path in self.specs.glob("*/suite.toml"):
            manifest = tomllib.loads(path.read_text())
            proofs.update(manifest.get("lean", {}))
            models.update(manifest.get("tlc", {}))
        self.assertTrue(proofs.isdisjoint(deferred))
        self.assertEqual(len(models), 8)
        self.assertEqual(len(modules), 5)
        for name in modules:
            self.assertIn(name, listed)
        before = self.cli("--inventory-only")
        git = self.specs / "git/GitAdmission.lean"
        git.write_text(git.read_text() + "\n")
        self.assertEqual(before, self.cli("--inventory-only"))
        p = self.specs / "journal/ClockCut.lean"
        p.write_text(p.read_text() + "\n")
        self.assertNotEqual(before, self.cli("--inventory-only"))

    def test_cross_module_import_fails(self):
        p = self.specs / "journal/ClockCut.lean"
        p.write_text("import GitAdmission\n" + p.read_text())
        self.reject("Unregistered imports")

    def test_helpers_registered_and_included_in_fingerprint(self):
        p = self.specs / "changes/Heads.tla"
        before = self.cli("--inventory-only")
        p.write_text(p.read_text() + "\n")
        self.assertNotEqual(before, self.cli("--inventory-only"))
        self.edit(self.specs / "train/suite.toml", '"changes/Heads.tla"', "")
        self.reject("Unregistered or unused TLA+ library")

    def test_missing_obligation(self):
        self.edit(self.formal / "COVERAGE.md", "| A01 |", "|  |")
        self.reject("Unreviewed change to obligation inventory")

    def test_unrelated_link_does_not_count_as_evidence(self):
        path = self.formal / "COVERAGE.md"
        links = re.findall(r"\[[\w.']+\]\((specs/[^)]+\.lean)#L\d+\)", path.read_text())
        self.assertIn("specs/changes/ConflictOrigin.lean", links)
        content = path.read_text().split("## Companion clauses")
        content[0] = re.sub(
            r"\[ConflictOrigin\.[^\]]+\]\(specs/changes/ConflictOrigin\.lean#L\d+\)",
            "ConflictOrigin",
            content[0],
        )
        path.write_text("## Companion clauses".join(content))
        self.reject("Missing register entry")

    def change_partial_row(self, status):
        register = self.formal / "COVERAGE.md"
        match = re.search(r"^\| ([A-Z]\d\d) \| Partial \|", register.read_text(), re.M)
        self.assertIsNotNone(match)
        self.edit(register, match[0], f"| {match[1]} | {status} |")

    def test_closed_requires_direct_evidence(self):
        path = self.formal / "COVERAGE.md"
        line = next(r for r in path.read_text().splitlines() if r.startswith("| A01 |"))
        edit = re.sub(r"\.(lean|tla)#L\d+", r".\1", line)
        self.assertNotEqual(edit, line)
        self.edit(
            path,
            line,
            re.sub(
                r"^\| A01 \| (?:Conflict|Partial|Closed) \|", "| A01 | Closed |", edit
            ),
        )
        self.reject("closure requires an audited theorem")

    def test_closure_requires_active_data(self):
        path = self.formal / "COVERAGE.md"
        line = next(r for r in path.read_text().splitlines() if r.startswith("| A01 |"))
        old = re.search(r"\[GitAdmission\.[^\]]+\]\([^)]+\)", path.read_text())[0]
        edit = re.sub(r"\[(\w+\.\w+)\]\([^)]+\.(?:tla|lean)#L\d+\)", old, line)
        self.assertNotEqual(edit, line)
        self.edit(
            path,
            line,
            re.sub(
                r"^\| A01 \| (?:Conflict|Partial|Closed) \|", "| A01 | Closed |", edit
            ),
        )
        self.reject("cannot cite deferred Ring 1 evidence")

    def test_obligation_status_must_match_summary(self):
        self.change_partial_row("Conflict")
        self.reject("Stale obligation totals")

    def test_status_totals_are_explicit(self):
        text = (self.formal / "COVERAGE.md").read_text()
        totals = re.findall(
            r"\*\*((?:Spec|Impl) Ring [01]  [0-9A-Za-z, /]+ Closed)\*\*", text
        )
        self.assertEqual(len(totals), 4)
        report = self.cli("--inventory-only")
        for index, row in enumerate(totals):
            stage = "Spec" if index < 2 else "Impl"
            ring = index % 2
            self.assertTrue(row.startswith(f"{stage} Ring {ring}  "))
            numbers = list(map(int, re.findall(r"\d+", row)))[1:]
            self.assertEqual(sum(numbers[:-1]), numbers[-1])
            self.assertEqual(numbers[-1], 21 if not ring else 8)
            self.assertIn(row, report)

    def test_both_readiness_modes_declare_an_actual_hold(self):
        manifest = self.formal / "runner/review.toml"
        register = self.formal / "COVERAGE.md"
        choices = tomllib.loads(manifest.read_text())["obligations"]
        if all(v["spec"] == "Closed" for v in choices.values() if v["ring"] == 0):
            # Exercise the hold on a coherent incomplete review, independently
            # of whether this checkout has already passed Stage 1.
            self.edit(manifest, 'S03 = { ring = 0, spec = "Closed"',
                      'S03 = { ring = 0, spec = "Partial"')
            self.edit(register, "0 Conflict, 0 Partial, 0 Open, 21/21 Closed",
                      "0 Conflict, 1 Partial, 0 Open, 20/21 Closed")
            row = next(s for s in register.read_text().splitlines() if s.startswith("| S03 |"))
            cells = row.split(" | ")
            cells[1], cells[4] = "Partial", "Recheck the admission fence."
            self.edit(register, row, " | ".join(cells))
        for command in ("--require-spec-complete", "--require-complete"):
            with self.subTest(command=command):
                report = self.cli(command, status=2)
                self.assertIn("HOLD Spec", report)
                self.assertIn("HOLD Impl", report)
                reviewed = tomllib.loads(
                    (self.formal / "runner/review.toml").read_text()
                )
                for grade in ("Conflict", "Partial", "Open"):
                    groups = [
                        k
                        for k, v in reviewed["obligations"].items()
                        if v["spec"] == grade
                    ]
                    if groups:
                        self.assertIn(f"Spec {grade}  " + ", ".join(groups), report)
                    else:
                        self.assertNotIn(f"  Spec {grade}  ", report)
                self.assertNotIn("usage:", report)

    def test_incomplete_record_cannot_release_the_hold(self):
        choices = tomllib.loads((self.formal / "runner/review.toml").read_text())["obligations"]
        # An open review takes precedence. A closed review needs a current
        # record before any compiler or model checker starts.
        (self.formal / "RESULTS.txt").write_text("Interrupted verification\n")
        self.assertIn("No current verification record", self.cli("--status", status=1))
        if any(v["spec"] != "Closed" for v in choices.values() if v["ring"] == 0):
            self.assertIn("HOLD Spec", self.cli("--require-spec-complete", status=2))
            self.assertIn("HOLD Impl", self.cli("--require-complete", status=2))
            return
        report = self.cli("--require-spec-complete", status=1)
        self.assertIn("Stale inputs or changed record or corpus", report)
        if any(v["impl"] != "Closed" for v in choices.values()):
            report = self.cli("--require-complete", status=2)
            self.assertIn("HOLD Impl", report)
            self.assertNotIn("HOLD Spec", report)

    def test_review_cannot_disagree_with_register(self):
        p = self.formal / "runner/review.toml"
        spec = tomllib.loads(p.read_text())["obligations"]["A01"]["spec"]
        other = "Open" if spec != "Open" else "Partial"
        self.edit(
            p,
            f'A01 = {{ ring = 0, spec = "{spec}"',
            f'A01 = {{ ring = 0, spec = "{other}"',
        )
        self.reject("Spec or Impl differs")

    def test_both_files_cannot_drop_a_group(self):
        p = self.formal / "runner/review.toml"
        p.write_text(re.sub(r"^A01 = .*\n", "", p.read_text(), flags=re.M))
        self.edit(self.formal / "COVERAGE.md", "| A01 |", "|  |")
        self.reject("requires all 29 reviewed groups")

    def test_duplicate_register_row(self):
        p = self.formal / "COVERAGE.md"
        line = next(r for r in p.read_text().splitlines() if r.startswith("| A01 |"))
        self.edit(p, line, line + "\n" + line)
        self.reject("Duplicate obligation")

    def test_layers_and_interfaces_are_reviewed(self):
        p = self.formal / "runner/review.toml"
        self.edit(p, 'layers = "ABCD"', 'layers = "AD"')
        self.reject("conformance layers differ")
        self.edit(p, 'primitives = "', 'primitives = "Modified. ')
        self.reject("stale trust boundary")

    def test_unsubstantiated_implementation_status(self):
        for level in ("Partial", "Closed"):
            with self.subTest(level=level):
                p = self.formal / "runner/review.toml"
                self.edit(p, 'impl = "Open"', f'impl = "{level}"')
                self.reject("requires pinned Rust source and layer evidence")
                self.edit(p, f'impl = "{level}"', 'impl = "Open"')

    def test_missing_corpus_is_not_a_completed_record(self):
        (self.formal / "traces/corpus.json").unlink(missing_ok=True)
        self.assertIn("STALE OR MISSING", self.cli("--inventory-only"))
        self.assertIn(
            "Missing verification", self.cli("--export-traces", "-", status=1)
        )
        self.assertIn("No current verification record", self.cli("--status", status=1))

    def test_stale_corpus_cannot_be_exported(self):
        p = self.formal / "traces/corpus.json"
        p.write_bytes(b'{"traces":[]}\n')
        destination = self.root / "wrong.json"
        self.assertIn("STALE OR MISSING", self.cli("--inventory-only"))
        self.assertIn(
            "Stale inputs", self.cli("--export-traces", destination, status=1)
        )
        self.assertFalse(destination.exists())

    def test_mutually_exclusive_readiness(self):
        self.assertIn(
            "not allowed",
            self.cli("--require-spec-complete", "--require-complete", status=2),
        )

    def test_unmarked_page_is_preserved(self):
        self.index.write_text("# Handwritten notes\n")
        result = self.cli("--write-index", status=1)
        self.assertIn("Refusing to overwrite", result)
        self.assertEqual(self.index.read_text(), "# Handwritten notes\n")

    def test_unregistered_alias(self):
        (self.formal / "Closure.lean").symlink_to(self.specs / "packs/Closure.lean")
        self.reject("symlink")

    def test_broken_nested_link(self):
        (self.specs / "packs/notes.md").write_text("[Broken](Missing.md)\n")
        self.reject("references missing file")

    def test_pin_mismatch(self):
        self.edit(self.root / "docs/architecture-rfc.md", "# ", "# Changed ")
        self.reject("architecture-rfc.md changed")

    def test_glossary_pin_mismatch(self):
        self.edit(self.root / "GLOSSARY.md", "# wvn", "# Edited")
        self.reject("GLOSSARY.md changed")

    def test_changed_protocol_companion(self):
        path = self.root / "docs/protocol-spec.md"
        path.write_text(path.read_text() + "\n")
        self.reject("protocol-spec.md changed")

    def test_pinned_generator(self):
        self.edit(
            self.root / "docs/vectors/verify_ring0_vectors.py",
            "import argparse",
            "# drift",
        )
        self.reject("verify_ring0_vectors.py changed")

    def test_missing_protocol_clause_in_guidance(self):
        (self.specs / "compaction/notes.md").write_text("See PS-MUT-QUE-04.\n")
        self.reject("Unresolved protocol reference PS-MUT-QUE-04")

    def test_optional_sponsor_in_guidance(self):
        (self.specs / "access/notes.md").write_text(
            "Every action has an optional Sponsor.\n"
        )
        self.reject("use Sponsor")

    def test_obsolete_runner_in_guidance(self):
        (self.specs / "checks/notes.md").write_text(
            "Send the result via SubmitSignedReceipt.\n"
        )
        self.reject("use Runner")

    def test_change_map_must_name_all_reviewed_evidence(self):
        p = self.formal / "COVERAGE.md"
        prior, section = p.read_text().split("## Evidence for the ")
        link = re.search(r"\[(\w+\.\w+)\]\([^)]+\.lean#L\d+\)", section)
        self.assertIsNotNone(link)
        p.write_text(
            prior + "## Evidence for the " + section.replace(link[0], link[1], 1)
        )
        self.reject("Wrong checked evidence")

    def test_rfc_version_moves_ahead(self):
        path = self.root / "docs/architecture-rfc.md"
        version = re.search(r"\bv\d+(?:\.\d+)+\b", path.read_text().splitlines()[0])[0]
        self.edit(path, version, "v99.99")
        self.assertIn("RFC is v99.99, formal review is", self.cli("--status", status=1))

    def test_stale_label_in_active_guide(self):
        (self.specs / "compaction/notes.md").write_text("Architecture v99.99\n")
        self.reject("Stale architecture label")

    def test_record_is_independent_of_readiness(self):
        # A stale output must allow a new proof run while failing the freshness check.
        (self.formal / "RESULTS.txt").write_text("Interrupted verification\n")
        self.assertIn("STALE OR MISSING", self.cli("--inventory-only"))
        self.assertIn("No current verification record", self.cli("--status", status=1))

    def test_archived_text_does_not_change_active_input(self):
        before = self.cli("--inventory-only")
        (self.formal / "history").mkdir(exist_ok=True)
        (self.formal / "history/sample.txt").write_text("Superseded v99.99\n")
        self.assertEqual(self.cli("--inventory-only"), before)

    def test_record_uses_both_traversals(self):
        message = self.cli("--record", "--alternate", status=2)
        self.assertIn("already runs both", message)

    def test_previous_record_cannot_mask_changed_review_label(self):
        path = self.formal / "runner/review.toml"
        version = re.search(r'version = "(v[0-9.]+)"', path.read_text())[1]
        self.edit(path, version, "v99.99")
        self.assertIn("formal review is v99.99", self.cli("--status", status=1))

    def test_index_drift(self):
        self.edit(self.index, "Distinct states", "Unknown states")
        self.reject("index is stale")

    def test_new_prose_affects_the_digest(self):
        first = self.cli("--inventory-only")
        (self.specs / "packs/notes.md").write_text("# Extra details\n")
        second = self.cli("--inventory-only")
        self.assertNotEqual(
            first.split("Input SHA-256 ")[1], second.split("Input SHA-256 ")[1]
        )


if __name__ == "__main__":
    unittest.main()
