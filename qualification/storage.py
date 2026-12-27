#!/usr/bin/env python3
"""Compare durable signed appends with and without a competing filesystem writer."""

import argparse
import json
import os
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from failover import check_content_handover, measure_appends, report_appends
from interop import ROOT, ref, require


def publish_load(directory, hz, ready, stop):
    """Publish 128 KiB payloads beside the store with a bounded working set."""
    fd = os.open(directory, os.O_RDONLY)
    count = 0
    start = time.perf_counter()
    try:
        while not stop.is_set():
            deadline = time.perf_counter() + 1 / hz
            staged = directory / "staging"
            with staged.open("xb") as f:
                f.write(os.urandom(128 * 1024))
                f.flush()
                os.fsync(f.fileno())
            staged.replace(directory / str(count % 8))
            os.fsync(fd)
            count += 1
            ready.set()
            stop.wait(max(0, deadline - time.perf_counter()))
    finally:
        os.close(fd)
        ready.set()
    return count, count / (time.perf_counter() - start)


def batch(work, proc, args, hz):
    if not hz:
        return measure_appends(work, proc, args), 0, 0
    load = work / "load"
    load.mkdir()
    ready, stop = threading.Event(), threading.Event()
    with ThreadPoolExecutor(max_workers=1) as pool:
        future = pool.submit(publish_load, load, hz, ready, stop)
        try:
            require(ready.wait(30), "background publication did not start")
            if future.done():
                future.result()
            timings = measure_appends(work, proc, args)
        finally:
            stop.set()
        count, actual = future.result()
    require(count > 1, "no competing write during the batch")
    return timings, count, actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--wvnd", type=Path, default=ROOT / "crates/wvn-server/target/release/wvnd"
    )
    parser.add_argument("--wvn", type=Path, default=ROOT / "target/release/wvn")
    parser.add_argument("--sample", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path, help="new JSONL file")
    parser.add_argument(
        "--runs", type=int, default=3, help="pairs of unloaded and loaded trials"
    )
    parser.add_argument(
        "--load-hz", type=int, default=20, help="target background publications/s"
    )
    parser.add_argument("--extra-packs", type=int, default=192)
    parser.add_argument("--append-count", type=int, default=64)
    parser.add_argument("--append-budget-ms", type=float, default=250)
    args = parser.parse_args()
    require(args.runs > 0 and args.load_hz > 0, "positive run count and load required")
    require(0 <= args.extra_packs <= 254, "expected 0 to 254 extra packs")
    require(
        args.append_count > 0 and args.append_budget_ms > 0, "invalid append workload"
    )
    misses = []

    def measure(work, proc, args):
        rows, count, actual = batch(work, proc, args, hz)
        p95 = report_appends(rows)
        passed = p95 < args.append_budget_ms
        print(
            f"Background publications {count}, {actual:.2f}/s, budget met {passed}",
            flush=True,
        )
        if not passed:
            misses.append((run, hz, p95))
        record = {
            "run": run,
            "load_hz": hz,
            "publications": count,
            "actual_hz": actual,
            "initial_packs": 4 + args.extra_packs,
            "p95_ms": p95,
            "budget_ms": args.append_budget_ms,
            "passed": passed,
            "samples": rows,
        }
        print(json.dumps(record), file=out, flush=True)

    # Keep paired trials independent. Alternate order to distribute warm-up costs.
    with args.output.open("x") as out:
        for run in range(1, args.runs + 1):
            for hz in (0, args.load_hz) if run % 2 else (args.load_hz, 0):
                print(f"Run {run}, competing publications target {hz}/s", flush=True)
                with tempfile.TemporaryDirectory(prefix="wvn-storage-") as directory:
                    work = Path(directory)
                    for node in ("node_primary", "node_standby"):
                        ref.PqcKeypair(1, (node + "_mldsa").encode(), work)
                    check_content_handover(
                        work, args, args.sample / "store", measure=measure
                    )
    require(not misses, f"append p95 budget missed (run, load Hz, ms): {misses}")


if __name__ == "__main__":
    main()
