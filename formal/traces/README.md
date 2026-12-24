# Machine-readable TLC executions

[Verification guide](../README.md) · [Results and checksums](../RESULTS.txt) · [Exporter](../runner/corpus.py) · [Semantic replay](../runner/trace_replay.py) · [Reverse validation](../runner/trace_spec.py)

The v0.33 primary corpus in `formal/traces/corpus.json` contains 124 negative controls and 110 reachability witnesses for 8 models. Each trace starts with the complete initial state and ends at the first state violating the named predicate. A successful safety or liveness traversal produces no counterexample. Both full traversals are recorded in [the report](../RESULTS.txt).

```sh
python3 formal/check.py --status
python3 formal/check.py --export-traces wvn-traces.json
python3 formal/check.py --export-traces - | python3 -c 'import json,sys; print(len(json.load(sys.stdin)["traces"]))'
python3 formal/check.py --replay-traces
```

Export checks the record, corpus digest, model sources, reviewed expectations and complete case inventory. It writes the exact UTF-8 bytes to a new file or to stdout. Only `--record` regenerates the canonical file. Different worker orders can select different paths to the same named result. Both sets of paths are checked. The single-worker primary search supplies stable case IDs for consumers.

## JSON contract

The document has format `wvn.tlc-traces/1`. It binds the reviewed revision, input SHA-256, traversal settings, each model’s configuration and source digests, and an ordered array of traces. Treat the ID as a lookup key within that revision.

| Trace field | Meaning |
| --- | --- |
| `id` | `<model>.control.<mode>` or `<model>.witness.<predicate>` |
| `kind` and `mode` | A control selects the named weakened mode. A witness uses `Safe` and deliberately tests the negation of the desired outcome. |
| `model` and `predicate` | The model name and exact invariant whose first violation terminates this execution |
| `steps` | Contiguous array of complete states in order. The first step has `action = null`. Each later step names the incoming action and gives its TLA+ source span as four one-based line and column numbers. |
| `args` | Empty array for the current exporter. A model adapter derives step parameters from adjacent states. |
| `state` | Object with exactly the declared model variables. Values are Boolean, integer or string, or a one-key tagged object. `tuple` and `set` contain arrays, `record` contains named values and `interval` contains two inclusive integer bounds. |

Reject duplicate elements in sets, unknown tags, missing state fields, duplicate IDs and stale model digests. The [wire validator](../runner/corpus.py) checks this contract. The [Lean predicate](../specs/rebuild/TraceSpec.lean) separately distinguishes legal actions from stutters and checks continuity.

## Replay in a consumer

For [Layer D](../../docs/architecture-rfc.md#L237), map each state and input into the corresponding kernel or simulator boundary. Compare the projected successor at every step. On a witness, reproduce the witnessed outcome. On a control, the weakened run documents a forbidden behavior. A safe implementation must reject or diverge from that behavior at the relevant check. Reproducing the terminal violation in production is a failure.

## Comparing TLC with Lean

The bounded Safe instances have 16,457 reachable states and 42,570 changing edges in total. The reference checks every edge and makes 122,465 Lean comparisons per traversal including negative examples. Each machine has its own initial set and assumptions. Only the active single-log machines enter these counts. The Merge train model checks both stop markers, caller credentials, divergent heads and the two branch indices. The Safe graph checks the [installed priority](../STORAGE.md#stable-precedence), including an overlap of all three forms. It replays conflict eviction after two erasures. Separate controls expose a rollback selected by byte availability, a missed fix-forward match, a one-sided edit, a clean merge, a chunked input and an empty-byte fallback.

| Machine | States | Changing edges | Lean decisions | Finite scope |
| --- | ---: | ---: | ---: | --- |
| LogAppenderMachine | 10,516 | 24,942 | 76,696 | Writer, age of a read certificate, takeover, client ordinal and conflict fence |
| FailoverCheckpointMachine | 124 | 270 | 844 | Certified, missing and untrusted checkpoints with replay |
| IdentityTokenMachine | 2,800 | 10,440 | 24,382 | Rotation, administrator survival, revocation and delegated authority |
| PackRedactionMachine | 234 | 516 | 1,646 | One-shot upload, retirement, purge, reader and offer fences |
| CheckSettlementMachine | 1,460 | 3,985 | 10,552 | Dispatch, qualification, restart, terminal tombstones and ExternalEffect replacement |
| ParallelMergeTrainMachine | 744 | 1,557 | 4,877 | Queue authority, live roles and actors, ordinary and constrained stops, exact prerequisites, overlapping retractions and MergeConflict after erasure |
| ReleaseBisectMachine | 348 | 662 | 2,212 | Release evidence, irreversible records and two-level bisection |
| BundleVerifyMachine | 231 | 198 | 1,256 | Genesis, signer, scoped filtering, inventory completeness and physical membership |

In the MergeTrain admission traces, `trial` identifies the original caller declaration in phases 30–33 and 44–46. Values 0, 1, 2 and 3 mean neither field, a dependency, a group and both, respectively. `cause = 1` includes a separate exit before publication. The Safe witnesses `NoDependencyDenial`, `NoPairDenial` and `NoCombinedDenial` reach denied automatic retries after restart. `NoPlainReturn` reaches the eligible retry. `NoSoloReset` and `NoLandingReset` show the two authorized releases.

[FiniteGraph](../specs/rebuild/FiniteGraph.lean) compares initial states and successor sets in both directions. The comparisons apply to the bounded reductions. The [register](../COVERAGE.md) lists the separate unbounded obligations and the [review](../STORAGE.md) explains the limits of this evidence and the remaining implementation work.
