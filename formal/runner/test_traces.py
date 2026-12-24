"""Round trips, fail-closed decoding and replay on a disposable two-state model."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from formal.runner import (
    catalog,
    corpus,
    kernel_trace,
    record,
    review,
    tlc,
    trace_replay,
    trace_spec,
)

# One witness and one intentional violation. Check the original Next as
# well as the reported action, since a disabled action is not a transition.
MODEL = r"""---- MODULE UnitTrace ----
EXTENDS Naturals
CONSTANT Mode
VARIABLES n, done
v == <<n,done>>
Init == n = 0 /\ done = FALSE
Advance == n = 0 /\ n' = (IF Mode = "Jump" THEN 2 ELSE 1) /\ done' = TRUE
Disabled == n = 0 /\ n' = 3 /\ done' = TRUE
Next == Advance \/ (FALSE /\ Disabled)
Spec == Init /\ [][Next]_v
TypeOK == n \in 0..3 /\ done \in BOOLEAN
Bound == n < 2
NoFinish == ~done
====
"""
OUTPUT = r"""Error: Invariant Bound is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ done = FALSE
/\ n = 0

State 2: <Advance line 7, col 12 to line 7, col 25 of module UnitTrace>
/\ done = TRUE
/\ n = 2

2 states generated.
"""


class GraphTests(unittest.TestCase):
    # TLC may enumerate the same edge twice when two disjuncts both hold.
    LOG = """<< "WVNI", <<0>> >>
<< "WVNE", <<0>>,
    <<1>>, <<TRUE, FALSE>> >>
<< "WVNE", <<0>>, <<1>>, <<TRUE, FALSE>> >>
<< "WVNE", <<1>>, <<1>>, <<FALSE, FALSE>> >>
4 states generated, 2 distinct states found, 0 states left on queue.
"""

    def parse(self, log, states=2):
        return record.graph.parse(log, ["Advance", "Undo"], ["n"], states)

    def test_graph_counts_generated_then_compares_distinct_edges(self):
        starts, terminals, edges = self.parse(self.LOG)
        self.assertEqual(starts, ['{"n":0}'])
        self.assertEqual(terminals, ['{"n":1}'])
        self.assertEqual(edges, [(starts[0], "Advance", terminals[0])])
        for bad in (
            self.LOG.replace("4 states", "3 states"),
            self.LOG.replace("<<0>> >>", "<<2>> >>"),
            self.LOG.replace("2 distinct", "3 distinct"),
            self.LOG.replace("0 states left", "1 state left"),
        ):
            with self.subTest(bad=bad), self.assertRaises(RuntimeError):
                self.parse(bad)

    def test_graph_requires_unique_real_actions(self):
        for pair in ("TRUE, TRUE", "FALSE, FALSE", "1, 0"):
            with self.subTest(pair=pair), self.assertRaises(RuntimeError):
                self.parse(self.LOG.replace("TRUE, FALSE", pair))

    def test_graph_requires_reachability(self):
        cycle = """<< "WVNE", <<2>>, <<3>>, <<TRUE, FALSE>> >>
<< "WVNE", <<3>>, <<2>>, <<FALSE, TRUE>> >>
6 states generated, 4 distinct"""
        with self.assertRaisesRegex(RuntimeError, "Disconnected"):
            self.parse(self.LOG.replace("4 states generated, 2 distinct", cycle), 4)

    def test_single_log_totals_are_exclusive(self):
        suite = catalog.load()
        totals = list(record.single_log_totals(suite))
        self.assertIn(f"{len(record.MACHINES)} models", totals[0])
        self.assertIn(f"{len(record.sqlite.CORE_CHECKS)} core SQLite", totals[1])
        self.assertEqual(set(record.MACHINES), set(suite.models))
        for extra in (False, True):
            modified = suite.models.copy()
            if extra:
                modified["Other"] = modified[record.MACHINES[0]]
            else:
                del modified[record.MACHINES[0]]
            with self.assertRaisesRegex(RuntimeError, "single-log machine"):
                list(record.single_log_totals(catalog.Catalog({}, {}, modified)))

    def test_graph_pins_cover_the_adapters_and_requested_decisions(self):
        suite = catalog.load()
        names = record.graph.inventory(suite)
        self.assertEqual(set(names), set(record.projection.ADAPTERS))
        with patch.object(
            record.projection, "ADAPTERS", record.projection.ADAPTERS | {"Extra"}
        ):
            with self.assertRaisesRegex(RuntimeError, "inventory"):
                record.graph.inventory(suite)
        with patch.object(record.graph, "observed", return_value=({"compared": 1}, [])):
            with self.assertRaisesRegex(RuntimeError, "Review"):
                list(record.graph.fixtures("java", "jar", suite, tlc.PRIMARY))

    def test_graph_encoding_requires_all_fields_and_distinguishes_terminal(self):
        finite = record.graph.finite
        name = "FailoverCheckpointMachine"
        model = finite.MODELS[name]
        sample = dict(
            len=1,
            cp=0,
            cursor=0,
            view=0,
            started=False,
            crashed=False,
            serving=False,
            scanned=0,
        )
        self.assertEqual(model.state(sample), [1] + [0] * 7)
        for key in model.fields:
            bad = {k: v for k, v in sample.items() if k != key}
            with self.assertRaises(ValueError):
                model.state(bad)
            with self.assertRaises(ValueError):
                model.state(
                    dict(
                        sample,
                        **{
                            key: int(sample[key])
                            if type(sample[key]) is bool
                            else False
                        },
                    )
                )
        row = corpus.compact(sample)
        for actions, terminal, message in [
            (model.actions, [], "successor"),
            (model.actions[::-1], [row], "action list"),
        ]:
            with self.assertRaisesRegex(RuntimeError, message):
                list(finite.observations(name, actions, [row], terminal, []))

    def test_action_and_field_alphabets_cover_the_eight_machines(self):
        suite = catalog.load()
        for name, model in suite.models.items():
            _, _, fields, actions = trace_spec.descriptor(model)
            finite = record.graph.finite.MODELS[name]
            self.assertEqual(fields, sorted(finite.fields), name)
            self.assertEqual(actions, dict.fromkeys(finite.actions, 0), name)
        with self.assertRaisesRegex(RuntimeError, "inventory"):
            record.graph.inventory(
                catalog.Catalog(
                    {}, {}, {**suite.models, "Other": next(iter(suite.models.values()))}
                )
            )

    def test_both_inclusions_and_partial_successor_controls(self):
        finite = record.graph.finite
        name = "LogAppenderMachine"
        schema = finite.MODELS[name]
        start = {f: False if f in schema.convert else 0 for f in schema.fields}
        step = dict(start, offered=True)
        a, b = map(corpus.compact, (start, step))
        edge = (a, "Offer", b)
        obs = list(finite.observations(name, schema.actions, [a], [b], [edge]))
        src, dest = schema.state(start), schema.state(step)
        self.assertIn((133, [23, [src]], True), obs)
        self.assertIn((133, [23, []], False), obs)
        self.assertIn((132, [23, src, False, [[0, *dest]]], True), obs)
        self.assertIn((132, [23, src, False, []], False), obs)
        self.assertIn((131, [23, src, 0, src], False), obs)
        self.assertIn((132, [23, dest, True, []], True), obs)
        with self.assertRaisesRegex(RuntimeError, "spurious terminal"):
            list(finite.observations(name, schema.actions, [a], [a, b], [edge]))

    def witness(self):
        name = "LogAppenderMachine"
        schema = record.graph.finite.MODELS[name]
        start = {f: False if f in schema.convert else 0 for f in schema.fields}
        return dict(
            model=name,
            id="one",
            kind="witness",
            mode="Safe",
            steps=[
                dict(state=start),
                dict(state=dict(start, offered=True), action="Offer"),
            ],
        )

    def test_projection_order_matches_the_exported_case_ids(self):
        row = self.witness()
        rows = [dict(row, id="two"), row]
        fixtures = list(record.projection.fixtures(rows))
        self.assertEqual([x[0].split()[0] for x in fixtures], ["one", "two"])
        rows[0]["steps"][-1]["action"] = "Bogus"
        with self.assertRaisesRegex(RuntimeError, "Unmapped decision"):
            list(record.projection.fixtures(rows))

    def test_weakened_mode_never_accepted_as_safe(self):
        row = self.witness()
        row["mode"] = "Early"
        with self.assertRaisesRegex(RuntimeError, "Safe witness"):
            list(record.projection.fixtures([row]))
        row["kind"] = "control"
        self.assertEqual(list(record.projection.fixtures([row])), [])

    def test_projection_rejects_wrong_result(self):
        cases = list(record.projection.fixtures([self.witness()]))
        with patch.object(record.oracle.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = record.oracle.frame(
                record.oracle.encode([1, 0, [[2], False]])
            )
            with self.assertRaisesRegex(RuntimeError, "Oracle mismatch"):
                record.oracle.compare([], ".", {}, cases)


class TraceTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="wvn-trace-test-")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        p = self.root / "UnitTrace.tla"
        p.write_text(MODEL)
        p.with_suffix(".cfg").write_text('SPECIFICATION Spec\nCONSTANT Mode = "Safe"\n')
        self.model = catalog.Model(
            p, "two states", 2, (), ("NoFinish",), {"Jump": "Bound"}, ()
        )
        self.suite = catalog.Catalog({}, {}, {"UnitTrace": self.model})
        self.rows = [
            corpus.parse_trace(self.model, "Jump", "Bound", OUTPUT),
            corpus.parse_trace(
                self.model,
                "Safe",
                "NoFinish",
                OUTPUT.replace("Bound", "NoFinish").replace("n = 2", "n = 1"),
            ),
        ]
        self.pins = {"version": "unit-test"}
        self.digest = "a" * 64

    def test_round_trip(self):
        raw = corpus.encode(
            self.suite, self.pins, self.digest, self.rows[::-1], tlc.PRIMARY
        )
        self.assertEqual(
            self.rows, corpus.load(raw, self.suite, self.pins, self.digest, tlc.PRIMARY)
        )
        for bad in (raw[:-1], raw.replace(b"unit-test", b"edited")):
            with self.assertRaises(RuntimeError):
                corpus.load(bad, self.suite, self.pins, self.digest, tlc.PRIMARY)
        with self.assertRaises(RuntimeError):
            corpus.load(raw, self.suite, self.pins, self.digest, tlc.ALTERNATE)
        self.model.path.write_text(MODEL + "\n")
        with self.assertRaises(RuntimeError):
            corpus.load(raw, self.suite, self.pins, self.digest, tlc.PRIMARY)

    def test_export_preserves_existing_destination(self):
        p = self.root / "already.json"
        p.write_bytes(b"keep")
        with self.assertRaises(FileExistsError):
            corpus.export(p, b"new")
        self.assertEqual(p.read_bytes(), b"keep")

    def test_complete_record(self):
        for old, new in (
            ("State 2:", "State 3:"),
            ("UnitTrace>", "Other>"),
            ("Initial predicate", "Unknown"),
            ("n = 2", "done = TRUE"),
            ("Bound", "NoFinish"),
            ("/\\ n = 0", ""),
            ("Advance line", "line"),
        ):
            with self.subTest(old=old), self.assertRaises(RuntimeError):
                corpus.parse_trace(
                    self.model, "Jump", "Bound", OUTPUT.replace(old, new)
                )
        with self.assertRaises(RuntimeError):
            corpus.parse_trace(
                self.model, "Jump", "Bound", OUTPUT.partition("2 states")[0].strip()
            )

    def test_exact_inventory(self):
        for cases in ([], self.rows[:1], self.rows * 2):
            with self.assertRaises(RuntimeError):
                corpus.validate_rows(self.suite, cases)
        for key, bad in (
            ("args", [5]),
            ("action", "Unknown"),
            ("source", [7, 0, 7, 1]),
            ("state", {"n": 2}),
            ("state", {"n": 2, "done": None}),
        ):
            cases = deepcopy(self.rows)
            cases[0]["steps"][1][key] = bad
            with self.subTest(field=key), self.assertRaises(RuntimeError):
                corpus.validate_rows(self.suite, cases)

    def test_nested_values(self):
        value = corpus.Value(
            r'<<FALSE, -4, {1, 2}, 1..3, [s |-> "quoted \"name\""]>>'
        ).parse()
        self.assertEqual(
            value,
            {
                "tuple": [
                    False,
                    -4,
                    {"set": [1, 2]},
                    {"interval": [1, 3]},
                    {"record": {"s": 'quoted "name"'}},
                ]
            },
        )
        corpus.validate_value(value)
        self.assertIn("s |->", trace_replay.expression(value))
        for bad in ("null", "TRUE X", "1.5", "[a |-> 1, a |-> 2]", "<<1>", "{FALSE,}"):
            with self.subTest(value=bad), self.assertRaises(RuntimeError):
                corpus.Value(bad).parse()
        for bad in (
            None,
            {},
            {"set": [1, 1]},
            {"record": {"1?": False}},
            {"interval": [1, True]},
        ):
            with self.assertRaises(RuntimeError):
                corpus.validate_value(bad)

    def test_helper_digest_is_part_of_trace_identity(self):
        from dataclasses import replace

        helper = self.root / "Helper.tla"
        helper.write_text("first")
        self.model = replace(self.model, helpers=(helper,))
        self.suite.models["UnitTrace"] = self.model
        data = corpus.encode(self.suite, self.pins, self.digest, self.rows, tlc.PRIMARY)
        sample = self.event()
        self.projected(sample)
        helper.write_text("second")
        with self.assertRaises(RuntimeError):
            corpus.load(data, self.suite, self.pins, self.digest, tlc.PRIMARY)
        with self.assertRaisesRegex(RuntimeError, "Stale model"):
            self.projected(sample)

    def test_nonempty_arguments_have_no_ring_zero_adapter(self):
        row = self.event()
        row["abstract_projection"]["args"] = [1]
        with self.assertRaisesRegex(RuntimeError, "misapplied"):
            self.projected(row)

    def event(self):
        return json.loads(
            trace_spec.example(self.rows[1], trace_spec.descriptor(self.model))
        )

    def projected(self, *entries):
        return trace_spec.parse(
            [corpus.compact(e).encode() for e in entries], self.suite
        )

    def positional_stream(self):
        # Minimal two-state semantics in a non-writer slot. Writer coordinates
        # are independently checked with real states during the full run.
        name = "IdentityTokenMachine"
        suite = catalog.Catalog({}, {}, {name: self.model})
        return suite, [dict(t, model=name) for t in self.rows]

    def test_positional(self):
        suite, streams = self.positional_stream()

        def parse(rows):
            return kernel_trace.parse([corpus.compact(x).encode() for x in rows], suite)

        sample = json.loads(kernel_trace.example(streams[1], suite))
        self.assertEqual(len(sample), 8)
        self.assertEqual(kernel_trace.cbor(sample)[0], 0x88)
        self.assertEqual(parse([sample])[0]["steps"][1]["action"], "Advance")
        self.assertEqual(kernel_trace.roundtrip(suite, streams), parse([sample]))
        self.assertRaises(RuntimeError, kernel_trace.example, streams[0], suite)
        self.assertEqual(parse([[1, 2**63 - 4, *sample[2:]]]), parse([sample]))
        self.assertRaises(RuntimeError, parse, [[1, 2**63 - 3, *sample[2:]]])
        for value in (sample[:-1], sample + [None], self.event()):
            self.assertRaises(RuntimeError, parse, [value])
        for i, bad in enumerate(
            (True, 2**63 - 2, 0, "Absent", [1, "bad/id"], [2, "00" * 48], sample[5], {})
        ):
            with self.subTest(field=i), self.assertRaises(RuntimeError):
                parse([[*sample[:i], bad, *sample[i + 1 :]]])
        for i, bad in (
            (5, [3, sample[5][1]]),
            (6, [0, sample[6][1]]),
            (5, [2, sample[5][1].upper()]),
            (4, [0, True]),
            (4, [2, "Advance"]),
            (4, [1, "Advance"]),
            (2, 2),
            (2, False),
        ):
            with self.subTest(field=i), self.assertRaises(RuntimeError):
                parse([[*sample[:i], bad, *sample[i + 1 :]]])
        with self.assertRaisesRegex(ValueError, "Missing Ring 0 trace model"):
            kernel_trace.summary(streams)

    def test_interleaved_positional_streams_preserve_steps(self):
        suite, streams = self.positional_stream()
        name = "BundleVerifyMachine"
        suite.models[name] = self.model
        for i in range(len(kernel_trace.REASONS)):
            left = list(
                kernel_trace.fixtures(
                    streams[1], suite, stutters=True, offset=i, algorithm=2
                )
            )
            right = list(
                kernel_trace.fixtures(
                    dict(streams[1], model=name),
                    suite,
                    stutters=True,
                    offset=i,
                    algorithm=3,
                )
            )
            self.assertEqual(
                [e[4] for e in left],
                [
                    [1, kernel_trace.REASONS[i]],
                    [0, "Advance"],
                    [1, kernel_trace.REASONS[(i + 1) % len(kernel_trace.REASONS)]],
                ],
            )

            def interleaved(paths):
                lines = [
                    corpus.compact(e).encode()
                    for group in zip(*paths, strict=True)
                    for e in group
                ]
                return kernel_trace.parse(lines, suite)

            paths = interleaved([left, right])
            self.assertEqual(len(paths), 2)
            for path in paths:
                self.assertEqual([s["state"]["n"] for s in path["steps"]], [0, 0, 1, 1])
            self.assertRaises(RuntimeError, interleaved, [left, left])

    def test_lineage(self):
        row = self.event()
        after = row["abstract_projection"]["after"]

        def sample(n, epoch):
            return trace_spec.event(
                "UnitTrace",
                epoch,
                n,
                "TelemetryFlush",
                [],
                after,
                after,
                trace_spec.descriptor(self.model),
                stutter=True,
            )

        a, b, c = sample(1, 1), sample(2, 2), sample(2, 2)
        self.assertEqual(len(self.projected(row, a, b, c)[0]["steps"]), 5)
        for bad in (
            sample(0, 1),
            sample(2, 1),
            sample(2, 3),
            sample(3, 4),
            sample(5, 0),
        ):
            with self.subTest(bad=bad), self.assertRaises(RuntimeError):
                self.projected(row, a, b, bad)
        self.assertEqual(
            trace_spec.coordinates("LogAppenderMachine", {"len": 6, "epoch": 2}, 1),
            (5, 2),
        )
        self.assertEqual(
            trace_spec.coordinates(
                "FailoverCheckpointMachine", {"len": 3, "serving": True}, 1
            ),
            (2, 2),
        )

    def test_reverse_contract(self):
        row = self.event()
        self.assertEqual(self.projected(row)[0]["steps"][1]["action"], "Advance")
        with self.assertRaises(RuntimeError):
            trace_spec.example(self.rows[0], trace_spec.descriptor(self.model))
        self.assertEqual(
            trace_spec.summary(trace_spec.adapt(self.suite, self.rows)),
            "PASS TraceSpec  1 Safe paths, 1 projected transitions",
        )
        for field in row:
            broken = deepcopy(row)
            del broken[field]
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                self.projected(broken)
        for field, value in (
            ("machine", "Elsewhere"),
            ("shard_id", "repo:"),
            ("shard_id", 1),
            ("shard_id", "repo:ds:2"),
            ("shard_id", "repo:a/b"),
            ("shard_id", "repo:é"),
            ("shard_id", "repo:" + "x" * 129),
            ("ordinal", True),
            ("ordinal", -1),
            ("ordinal", 2**63 - 1),
            ("pre_state_digest", "wrong"),
            ("post_state_digest", "wrong"),
            ("mode", "Safe"),
            ("action_tag", "Next"),
            ("trace_kind", "Advance"),
            ("trace_kind", {}),
            ("trace_kind", {"Action": "Bound"}),
            ("trace_kind", {"Stutter": "CacheHit"}),
            ("trace_kind", {"Action": "Advance", "Stutter": "CacheHit"}),
            ("trace_kind", {"Action": []}),
            ("trace_kind", {"Stutter": None}),
        ):
            with (
                self.subTest(field=field, value=value),
                self.assertRaises(RuntimeError),
            ):
                self.projected({**row, field: value})
        for field, value in (
            ("before", {}),
            ("after", {"n": 1}),
            ("args", [1]),
            ("extra", []),
            ("tla_sha256", "0" * 64),
            ("cfg_sha256", "0" * 64),
        ):
            broken = deepcopy(row)
            broken["abstract_projection"][field] = value
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                self.projected(broken)
        for stream in (
            [],
            [b""],
            [b"\xff"],
            [b'{"k":true,"k":false}'],
            [b'{"k":NaN}'],
            [b'{"k":0.0}'],
            [b'{"machine":true,' + corpus.compact(row).encode()[1:]],
        ):
            with self.subTest(raw=stream), self.assertRaises(RuntimeError):
                trace_spec.parse(stream, self.suite)

    def test_action_alphabet(self):
        entry = self.event()
        state = entry["abstract_projection"]["after"]
        for label in (
            "IgnoreStaleReport",
            "InspectNotDue",
            "StaleCompare",
            "ReadOnlyQuery",
        ):
            step = trace_spec.event(
                "UnitTrace",
                1,
                2,
                label,
                [],
                state,
                state,
                trace_spec.descriptor(self.model),
            )
            with (
                self.subTest(label=label),
                self.assertRaisesRegex(RuntimeError, "stuttering"),
            ):
                self.projected(entry, step)

    def test_reverse_continuity(self):
        row = self.event()
        row["ordinal"] = 1
        after = row["abstract_projection"]["after"]
        rest = trace_spec.event(
            "UnitTrace",
            1,
            2,
            "CacheHit",
            [],
            after,
            after,
            trace_spec.descriptor(self.model),
            stutter=True,
        )
        reasons = [
            "CacheHit",
            "IdleHeartbeat",
            "IgnoredNoOpInput",
            "ReadOnlyQuery",
            "TelemetryFlush",
        ]
        self.assertEqual(sorted(trace_spec.STUTTER), reasons)
        steps = self.projected(
            row, *[dict(rest, trace_kind={"Stutter": r}) for r in reasons]
        )[0]["steps"]
        self.assertEqual([s["action"] for s in steps if s.get("stutter")], reasons)
        for tag in (
            {"Stutter": "cache"},
            {"Stutter": "Advance"},
            {"Action": "ReadOnlyQuery"},
        ):
            with self.assertRaises(RuntimeError):
                self.projected(row, dict(rest, trace_kind=tag))
        with self.assertRaises(RuntimeError):
            self.projected(row, {**row, "shard_id": "repo:one"})
        for bad in (
            row,
            {**rest, "ordinal": 0},
            {**rest, "trace_kind": {"Action": "Advance"}},
        ):
            with self.assertRaises(RuntimeError):
                self.projected(row, bad)

    def test_reverse_safe_semantics(self):
        try:
            java, jar = tlc.tools()
        except RuntimeError as err:
            self.skipTest(str(err))
        row = self.event()
        after = row["abstract_projection"]["after"]
        rest = trace_spec.event(
            "UnitTrace",
            1,
            1,
            "TelemetryFlush",
            [],
            after,
            after,
            trace_spec.descriptor(self.model),
            stutter=True,
        )
        trace_replay.validate(java, jar, self.suite, self.projected(row, rest))
        # Supply correct abstract digests even for impossible histories.
        for change in ("before", "after", "disabled"):
            bad = deepcopy(row)
            if change == "disabled":
                bad["trace_kind"] = {"Action": "Disabled"}
                change = "after"
                bad["abstract_projection"][change]["n"] = 3
            else:
                bad["abstract_projection"][change]["n"] = 2
            field = "pre_state_digest" if change == "before" else "post_state_digest"
            bad[field] = trace_spec.digest(bad["abstract_projection"][change])
            with self.assertRaisesRegex(RuntimeError, "Replay failed"):
                trace_replay.validate(java, jar, self.suite, self.projected(bad))
        # A legal edge can still fail an invariant. This proves that
        # reverse validation checks every state in addition to Next.
        source = self.model.path.read_text().replace("Bound == n < 2", "Bound == n < 1")
        self.model.path.write_text(source)
        with self.assertRaisesRegex(RuntimeError, "Replay failed"):
            trace_replay.validate(java, jar, self.suite, self.projected(self.event()))

    def test_reverse_semantic_stutter(self):
        try:
            java, jar = tlc.tools()
        except RuntimeError as err:
            self.skipTest(str(err))
        # Permuting a set changes the serialized digest, while TLA+
        # still sees a stutter. A visible action must not claim it.
        self.model.path.write_text(r"""---- MODULE UnitTrace ----
EXTENDS Naturals
CONSTANT Mode
VARIABLES n, done
v == <<n,done>>
Init == n = {1,2} /\ done = FALSE
Advance == n' = n /\ done' = done
Next == Advance
Spec == Init /\ [][Next]_v
TypeOK == n = {1,2} /\ done \in BOOLEAN
Bound == ~done
NoFinish == ~done
====
""")
        row = trace_spec.event(
            "UnitTrace",
            1,
            0,
            "Advance",
            [],
            {"n": {"set": [1, 2]}, "done": False},
            {"n": {"set": [2, 1]}, "done": False},
            trace_spec.descriptor(self.model),
        )
        with self.assertRaisesRegex(RuntimeError, "Replay failed"):
            trace_replay.validate(java, jar, self.suite, self.projected(row))

    def test_semantic_replay(self):
        try:
            java, jar = tlc.tools()
        except RuntimeError as err:
            self.skipTest(str(err))
        trace_replay.replay(java, jar, self.model, self.rows)
        for changed in ("initial", "action", "disabled", "outcome"):
            rows = deepcopy(self.rows)
            steps = rows[0]["steps"]
            if changed == "initial":
                steps[0]["state"]["n"] = 1
            if changed in {"action", "disabled"}:
                steps[1]["action"] = "Disabled"
            if changed == "disabled":
                # Satisfies Disabled but is unreachable via Next.
                steps[1]["state"]["n"] = 3
            if changed == "outcome":
                rows[1]["predicate"] = "Bound"
            with (
                self.subTest(changed=changed),
                self.assertRaisesRegex(RuntimeError, "Replay failed"),
            ):
                trace_replay.replay(java, jar, self.model, rows)

    @patch.object(kernel_trace, "summary", return_value="PASS KernelTraceEvent  unit")
    def test_partial_or_reordered_report_cannot_mask_missing_evidence(
        self, _kernel_summary
    ):
        pins = review.load()
        pending = review.Readiness(
            *(
                {k: r[c] for k, r in pins["obligations"].items() if r[c] != "Closed"}
                for c in ("spec", "impl")
            )
        )
        report = [
            *record.interop.RESULT,
            kernel_trace.summary(self.rows),
            record.language.SUCCESS,
            record.inventory(self.suite, pins),
            record.suite_summary(self.suite),
            *record.graph_totals(self.suite),
            "PASS UnitTrace  2 distinct states",
            *map(corpus.summary, self.rows),
            "PASS Lean 0 audited declarations including combined imports",
            *(
                f"PASS SQLite {fn.__name__}  {record.sqlite_scope(fn)} fixture"
                for fn in record.sqlite.CHECKS
            ),
            *record.traversal_lines(),
            *pending.report(),
            record.oracle.summary(),
            record.protocol.summary(pins),
            record.lean.NATIVE,
            trace_spec.summary(self.rows),
            record.projection.summary(self.rows),
            corpus.replay_summary(self.rows) + " in formal/traces/corpus.json",
            f"{len(pins['changes'])} mapped RFC lines and "
            f"{sum(map(len, pins['changes'].values()))} checked evidence links",
        ]
        record.validate_summary(report, self.suite, pins, self.rows)
        with self.assertRaisesRegex(RuntimeError, "native oracle evidence"):
            record.validate_summary(
                report + [record.lean.NATIVE], self.suite, pins, self.rows
            )
        repeated = report.copy()
        idx = next(
            i for i, line in enumerate(report) if line.startswith("PASS SQLite ")
        )
        repeated[idx] = report[idx + 1]
        with self.assertRaisesRegex(RuntimeError, "SQLite evidence"):
            record.validate_summary(repeated, self.suite, pins, self.rows)
        wrong = report.copy()
        expected = record.sqlite_scope(record.sqlite.CHECKS[0])
        alternate = "auxiliary" if expected == "core" else "core"
        wrong[idx] = wrong[idx].replace("  " + expected, "  " + alternate)
        with self.assertRaisesRegex(RuntimeError, "SQLite evidence"):
            record.validate_summary(wrong, self.suite, pins, self.rows)
        with self.assertRaisesRegex(RuntimeError, "single-log scope"):
            record.validate_summary(
                report + ["Single-log scope  extra"], self.suite, pins, self.rows
            )
        with self.assertRaisesRegex(RuntimeError, "readiness"):
            record.validate_summary(
                report + ["Spec Ring 0  21/21 Closed"], self.suite, pins, self.rows
            )
        for prefix in (
            "PASS UnitTrace",
            "  control ",
            "  reachable ",
            "PASS Lean ",
            "PASS SQLite ",
            "PASS inventory ",
            "PASS protocol ",
            "PASS native terminology ",
            "PASS 1 bounded",
            "2 distinct states summed ",
            "0 configured temporal ",
            "PASS Alternate ",
            "PASS projections ",
            "PASS oracle ",
            "PASS native wvn-spec-oracle ",
            "PASS TraceSpec ",
            "PASS KernelTraceEvent ",
            "PASS pinned generator ",
            "PASS TLC replay ",
            "Spec Ring ",
            "Impl Ring ",
        ):
            with self.subTest(prefix=prefix), self.assertRaises(RuntimeError):
                record.validate_summary(
                    [x for x in report if not x.startswith(prefix)],
                    self.suite,
                    pins,
                    self.rows,
                )
        rows = deepcopy(self.rows)
        rows[0]["steps"][1]["action"] = "Disabled"
        with self.assertRaisesRegex(RuntimeError, "summaries differ"):
            record.validate_summary(report, self.suite, pins, rows)

    def test_install_failure_restores_both_outputs(self):
        report, data = self.root / "RESULTS.txt", self.root / "corpus.json"
        for exists in (True, False):
            if exists:
                report.write_bytes(b"previous")
                data.write_bytes(b"old corpus")
            else:
                report.unlink()
                data.unlink()
            with (
                patch.object(record, "ROOT", self.root),
                patch.object(record, "RESULTS", report),
                patch.object(corpus, "FILE", data),
                patch.object(record, "current", return_value=True),
                patch.object(record, "check_stable"),
                patch.object(
                    record,
                    "checked_corpus",
                    side_effect=RuntimeError("injected post-install failure"),
                ),
            ):
                with self.assertRaisesRegex(RuntimeError, "injected"):
                    record.install(
                        {}, self.digest, self.suite, b"new report", b"new corpus"
                    )
            if exists:
                self.assertEqual(
                    (report.read_bytes(), data.read_bytes()),
                    (b"previous", b"old corpus"),
                )
            else:
                self.assertFalse(report.exists() or data.exists())
            self.assertFalse(list(self.root.glob(".record-*")))


class ReadinessTests(unittest.TestCase):
    def test_two_independent_decisions(self):
        for spec in (None, "Open", "Partial", "Conflict"):
            for impl in (None, "Open", "Partial"):
                value = review.Readiness(
                    {"S03": spec} if spec else {}, {"X01": impl} if impl else {}
                )
                self.assertEqual(value.ready(), spec is None)
                self.assertEqual(value.ready(True), spec is None and impl is None)

    def test_ring_one_is_local_to_selected_module(self):
        for module, groups in kernel_trace.rings.MODULES.items():
            for g in groups:
                value = review.Readiness({g: "Partial"}, {g: "Open"})
                self.assertTrue(value.ready())
                self.assertFalse(value.ready(True))
                for name in kernel_trace.rings.MODULES:
                    self.assertEqual(value.ready(True, name), module != name)
                conflict = review.Readiness({g: "Conflict"}, {})
                self.assertTrue(conflict.ready())
                self.assertFalse(conflict.ready(True, module))
                self.assertFalse(conflict.ready(True))
                self.assertIn(g, conflict.conflicts)
        for g in kernel_trace.rings.RING0:
            self.assertFalse(review.Readiness({g: "Partial"}, {}).ready())
            self.assertFalse(review.Readiness({}, {g: "Open"}).ready(True, "wvn-git"))
        self.assertTrue(review.Readiness({}, {}).ready(True))

    def test_impl_requires_reviewed_artifacts_for_each_layer(self):
        missing = dict(spec="Closed", impl="Closed", layers="ABCD", evidence={"A": {}})
        with self.assertRaisesRegex(RuntimeError, "layer evidence"):
            review.implementation_evidence("X01", missing)
        bogus = dict(
            spec="Closed",
            impl="Partial",
            layers="AD",
            evidence={"A": {"sources": {"GLOSSARY.md": "0" * 64}, "report": {}}},
        )
        with self.assertRaisesRegex(RuntimeError, "Missing or stale"):
            review.implementation_evidence("X01", bogus)


if __name__ == "__main__":
    unittest.main()
