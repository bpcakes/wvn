"""Verify the wvn architecture or inspect its proof inventory."""

import argparse
from contextlib import redirect_stdout
import io
import sqlite3
import subprocess
import sys


if sys.version_info < (3, 11):
    sys.exit("Use Python 3.11 or newer for standard-library TOML support.")
if __name__ == "__main__":
    sys.dont_write_bytecode = True

if __package__:
    from .runner import (
        catalog,
        corpus,
        graph,
        index,
        interop,
        kernel_trace,
        language,
        lean,
        projection,
        protocol,
        record,
        review,
        rings,
        sqlite,
        tlc,
        trace_replay,
        trace_spec,
    )
else:
    from runner import (
        catalog,
        corpus,
        graph,
        index,
        interop,
        kernel_trace,
        language,
        lean,
        projection,
        protocol,
        record,
        review,
        rings,
        sqlite,
        tlc,
        trace_replay,
        trace_spec,
    )


def list_areas(suite):
    print("Area             Lean  TLC   Scope")
    for name, title in suite.areas.items():
        proofs = sum(p.path.parent.name == name for p in suite.proofs.values())
        models = sum(m.path.parent.name == name for m in suite.models.values())
        print(f"{name:<16} {proofs:4} {models:4}   {title}")


def module_proofs(suite, module):
    scope = module or "all"
    before = suite.companion_digest(module)
    selected = suite.stage2(module)
    print(f"Ring 1 studies  {scope}  {len(selected)} Lean files including dependencies")
    lean.run(selected)
    if suite.companion_digest(module) != before:
        raise RuntimeError("Module proof inputs changed during verification")
    print(f"Module input SHA-256 {before}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--write-index",
        action="store_true",
        help="refresh the generated proof and model index",
    )
    mode.add_argument(
        "--list",
        action="store_true",
        help="list verification areas and local file counts",
    )
    mode.add_argument(
        "--status",
        action="store_true",
        help="check the current revision, inventory and completed record",
    )
    mode.add_argument(
        "--record",
        action="store_true",
        help="check Ring 0 with two TLC traversals and one native build, then publish the record",
    )
    mode.add_argument(
        "--inventory-only",
        action="store_true",
        help="check layout, pins, links and coverage without proof tools",
    )
    mode.add_argument(
        "--language-only",
        action="store_true",
        help="audit native terms without proof tools",
    )
    mode.add_argument(
        "--sqlite-only",
        action="store_true",
        help="run only the pinned SQLite experiments",
    )
    mode.add_argument(
        "--area", metavar="NAME", help="check an area and all its Lean dependencies"
    )
    mode.add_argument(
        "--require-spec-complete",
        action="store_true",
        help="require all 21 Ring 0 specifications Closed and no Ring 0 conflicts",
    )
    mode.add_argument(
        "--require-complete",
        action="store_true",
        help="require both specification and implementation conformance",
    )
    mode.add_argument(
        "--oracle",
        action="store_true",
        help="serve framed CBOR on standard input and output",
    )
    mode.add_argument(
        "--build-oracle",
        metavar="PATH",
        help="compile and test a standalone Lean oracle",
    )
    mode.add_argument(
        "--export-traces",
        metavar="PATH",
        help="copy the current JSON execution corpus, or - for stdout",
    )
    mode.add_argument(
        "--replay-traces",
        action="store_true",
        help="validate the recorded corpus against TLC",
    )
    mode.add_argument(
        "--validate-trace",
        metavar="PATH",
        help="check diagnostic TLC NDJSON, or - for stdin",
    )
    mode.add_argument(
        "--trace-example",
        metavar="ID",
        help="emit one Safe witness as diagnostic TLC NDJSON",
    )
    mode.add_argument(
        "--kernel-trace-example",
        metavar="ID",
        help="emit an eight-field PS-PROJ-00 witness",
    )
    mode.add_argument(
        "--validate-kernel-trace",
        metavar="PATH",
        help="check eight-field PS-PROJ-00 NDJSON",
    )
    mode.add_argument(
        "--replay-kernel-traces",
        action="store_true",
        help="round-trip all Safe witnesses through PS-PROJ-00 and TLC",
    )
    mode.add_argument(
        "--log-only",
        action="store_true",
        help="reproduce and inspect the single-log histories",
    )
    parser.add_argument(
        "--module",
        choices=tuple(rings.MODULES),
        help="run one Ring 1 study or select its --require-complete conformance check",
    )
    parser.add_argument(
        "--traces", action="store_true", help="show full TLC control and witness traces"
    )
    parser.add_argument(
        "--alternate",
        action="store_true",
        help="repeat the checks with a second TLC traversal",
    )
    args = parser.parse_args()
    if args.module and any(
        value
        for key, value in vars(args).items()
        if key not in {"module", "require_complete"}
    ):
        parser.error("--module can only be combined with --require-complete")
    if args.record and args.alternate:
        parser.error("--record already runs both traversals")
    readiness = args.require_spec_complete or args.require_complete
    focused = (
        args.module
        or args.log_only
        or args.write_index
        or args.list
        or args.status
        or args.inventory_only
        or args.language_only
        or args.sqlite_only
        or readiness
        or args.oracle
        or args.build_oracle
        or args.export_traces
        or args.replay_traces
        or args.validate_trace
        or args.trace_example
        or args.kernel_trace_example
        or args.validate_kernel_trace
        or args.replay_kernel_traces
    )
    if focused and (args.traces or args.alternate):
        parser.error("--traces and --alternate apply only to verification runs")
    if args.language_only:
        language.check_language()
        return
    if args.write_index:
        index.write(catalog.load())
        return
    if args.list:
        suite = catalog.load()
        list_areas(suite)
        print("\nRing 1 studies are deferred to --module NAME")
        for name, groups in rings.MODULES.items():
            count = sum(p.module == name for p in suite.deferred.values())
            print(f"{name:<16} {count:4}        {', '.join(groups)}")
        return

    binary = (
        args.oracle
        or args.export_traces == "-"
        or args.trace_example
        or args.kernel_trace_example
    )
    with redirect_stdout(io.StringIO() if binary else sys.stdout):
        original = catalog.inputs()
        pins = review.load()
        print(f"RFC {review.rfc_version()}  Reviewed {pins['version']}", flush=True)
        review.check_scope(pins)
        language.check_language()
        print("RFC SHA-256", pins["rfc_sha256"])
        print("Glossary SHA-256", pins["glossary_sha256"])
        print("Protocol SHA-256", pins["protocol_sha256"])
        print("Vectors SHA-256", pins["vectors_sha256"])
        if args.log_only:
            interop.run()
            record.check_stable(pins, original)
            return
        if args.sqlite_only:
            sqlite.run()
            return

        suite = catalog.load()
        index.verify(suite)
        remaining = review.check_inventory(suite, pins, recording=args.record)
        print(protocol.summary(pins))
        print(record.inventory(suite, pins))

    if args.module and not readiness:
        module_proofs(suite, args.module)
        record.check_stable(pins, original)
        print("Module study only. Readiness is unchanged.")
        return
    if args.oracle or args.build_oracle:
        lean.run(
            suite.select("oracle").proofs,
            serve=args.oracle,
            destination=args.build_oracle,
        )
        record.check_stable(pins, original)
        return
    if args.validate_trace or args.validate_kernel_trace or args.replay_kernel_traces:
        if args.replay_kernel_traces:
            _, rows = record.checked_corpus(pins, original, suite)
            projected = kernel_trace.roundtrip(suite, rows, stutters=True)
        elif args.validate_kernel_trace:
            projected = kernel_trace.load(args.validate_kernel_trace, suite)
        else:
            projected = trace_spec.load(args.validate_trace, suite)
        trace_replay.validate(*tlc.tools(), suite, projected)
        record.check_stable(pins, original)
        return
    if args.trace_example or args.kernel_trace_example:
        _, rows = record.checked_corpus(pins, original, suite)
        selected_id = args.trace_example or args.kernel_trace_example
        row = next((r for r in rows if r["id"] == selected_id), None)
        if row is None:
            raise RuntimeError("Unknown corpus ID. Choose a Safe witness")
        payload = (
            kernel_trace.example(row, suite)
            if args.kernel_trace_example
            else trace_spec.example(
                row, trace_spec.descriptor(suite.models[row["model"]])
            )
        )
        record.check_stable(pins, original)
        sys.stdout.buffer.write(payload)
        return
    if args.export_traces or args.replay_traces:
        data, rows = record.checked_corpus(pins, original, suite)
        if args.replay_traces:
            trace_replay.run(*tlc.tools(), suite, rows)
        record.check_stable(pins, original)
        if args.export_traces:
            corpus.export(args.export_traces, data)
        return
    if args.status or args.inventory_only:
        matches = record.current(pins, original, suite)
        if matches:
            print(*record.single_log_totals(suite), sep="\n")
        print(
            f"Record {'CURRENT' if matches else 'STALE OR MISSING'}  {pins['version']}  formal/RESULTS.txt"
        )
        record.check_stable(pins, original)
        print("Input SHA-256", original)
        print(*remaining.report(), sep="\n")
        if args.status and not matches:
            raise RuntimeError(
                "No current verification record. Run python3 formal/check.py --record"
            )
        return
    if args.record:
        record.write(pins, original, suite, remaining, args.traces)
        print(*remaining.report(), sep="\n")
        return
    cases = []
    if readiness:
        if args.module:
            print(f"Required conformance  Ring 0 plus {args.module}")
        if not remaining.ready(
            implementation=args.require_complete, module=args.module
        ):
            record.check_stable(pins, original)
            print(*remaining.report(), sep="\n")
            sys.exit(2)
        _, rows = record.checked_corpus(pins, original, suite)
        java, jar = tlc.tools()
        trace_replay.run(java, jar, suite, rows)
        trace_replay.validate(
            java, jar, suite, kernel_trace.roundtrip(suite, rows, stutters=True)
        )
        cases = list(projection.fixtures(rows))
        cases.extend(kernel_trace.oracle_fixtures(suite, rows))
        cases.extend(graph.fixtures(java, jar, suite, tlc.PRIMARY))

    selected = suite.select(args.area)
    if args.area:
        print(f"Selected area {args.area} including transitive Lean imports")
    else:
        interop.run()
        sqlite.run()
    tlc.run(
        selected.models, args.traces, tlc.ALTERNATE if args.alternate else tlc.PRIMARY
    )
    lean.run(selected.proofs, extra=cases)
    if args.require_complete:
        module_proofs(suite, args.module)
    record.check_stable(pins, original)
    print("Input SHA-256", original)
    print(record.suite_summary(selected, args.area))
    print(*remaining.report(), sep="\n")


if __name__ == "__main__":
    try:
        main()
    except (
        RuntimeError,
        ValueError,
        OSError,
        sqlite3.Error,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(f"FAIL {error}")
