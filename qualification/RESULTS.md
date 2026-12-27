# M1 qualification run

> This report predates the M1.1 stabilization changes. The counts and timings apply to the earlier implementation. See the [M1.1 report](M1.1-RESULTS.md) for the expanded checks and current limits.

Local run on 2026-12-27 against protocol v0.34. The [reproduction guide](README.md) lists the commands. The three [M1 qualification criteria](../docs/architecture-rfc.md#113-phased-implementation-roadmap) passed on this host.

| Criterion | Observed result |
| --- | --- |
| Stage 1 | `formal/check.py --require-spec-complete` exited 0. All 21 Ring 0 specification groups closed with zero conflicts. The pinned record is current. |
| Rust and Lean parity | On each of Rust 1.85.0 and 1.100.0, 100,000 Bolero inputs produced 1,600,000 matching decisions across 15 operations. A separate regression covered the zero-counter case for operation 208. The fixed Rust, Python and native Lean comparison agreed on 11,416 decisions. |
| Portable bundles | Both standalone readers verified the raw store and all 16 combinations of two producers, two readers and four scopes. The forged writer and revoked approval failed in both readers and the Rust exporter for the expected reasons. |

## Test coverage

- All 86 root tests passed per configuration with required PQC checks, including the normally ignored native oracle and signed reference replay. Rust 1.85.0 and 1.100.0 each passed debug, release and release with all features. Zero failures, ignored tests or filtered tests.
- All seven writer tests passed in debug and release on both toolchains. A separate 10,000-input Bolero campaign on 1.85.0 agreed on all 160,000 decisions.
- All 123 formal runner tests and 38 standalone SQLite checks passed. The large fixtures exercised two schedules of 1,048,576 changes each, all 256 FastCDC gear words and the 16 MiB inventory boundary.
- Stage 1 checked 375 Lean files, 3,147 audited declarations, eight bounded models, 124 negative controls and 110 reachability witnesses. This run used the primary traversal. The [pinned formal record](../formal/RESULTS.txt) covers both traversals and reports agreement on all 42,570 changing edges per traversal.
- The native oracle passed 218,915 CBOR decisions and rejections plus three stream errors. The reference checks covered 13 complex valid histories and 88 reason-checked negative controls. The signed history checks included 260 signature uses, 83 SQLite cuts and 297 full and filtered views.
- Full and filtered readers agreed on both orders of conflicting queue operations, their successful retries in separate frames, rollback decisions before and after erasure, and all ten merge-conflict histories.
- Cargo formatting, Clippy and rustdoc passed in all three workspaces with warnings denied for Clippy and rustdoc. Ruff, workflow validation with actionlint and Git whitespace checks passed.

## Interoperability and recovery

The 16-frame sample and all four bundles reproduced byte for byte across two reference generations. For each of `full`, `acme`, `payroll` and `web`, the Rust export matched the Python export on the stable manifest fields and the entire stream after the signed manifest. No sibling repository identifier, seed or pack path appeared in the filtered scopes. Neither the erased payload nor its salt appeared in any export. Both readers also accepted a filtered bundle from a 19-frame Rust writer history after takeover and revocation.

The local process tests recovered every acknowledged frame after an abrupt exit. They exercised interrupted bootstrap, blocked an unapproved clock advance after the sample's long outage, and accepted a signed administrative advance. A writer that rotated its own key acknowledged the committed cut and exited. The replacement key reopened that cut and published a checkpoint.

The recovery checks covered retries and conflicts, fencing of the former writer, the 11,001 ms acknowledgement drain, and restart after deletion with incomplete receipts. Redaction removed retired packs, older checkpoints and caches in the affected repository. Newer checkpoints, sibling caches and subsequent refills at old and new keys survived. Live and cold replay preserved a qualification made before erasure and rejected a new one using the erased diagnostic. A corrupt or missing snapshot led to the same cut as a full rebuild.

Measured time includes process startup, cold verification of the signed log and pack contents, SQLite recovery, the signed epoch claim and the first successful `ReadCut`. Each timed handover had a strict two-second limit.

| Signed frames before takeover | Restored prefix | Tail folded into SQLite | Runs | Elapsed seconds |
| --- | --- | --- | --- | --- |
| 17 | 16 | 1 | 10 | 0.161–0.234 |
| 7 with 68 active packs | 6 | 1 | 1 | 0.162 |
| 1,024 | 1,023 | 1 | 1 | 0.591 |
| 1,024 with the newest image removed | 960 | 64 | 1 | 0.700 |

The content case published two revisions with 64 extra 128 KiB payloads. All seven SQLite tables agreed between incremental updates and an independent rebuild at the same signed cut. Both offline readers verified the post-takeover store. The longer history separately added 1,008 signed checkpoint publications to the 16-frame sample while keeping the pack workload constant. Both handovers recovered the same tip, epoch and clock as the independent from-zero fold.

## Environment and limits

- macOS 27.2.1 on arm64, OpenSSL 4.1.0, zstd 1.6.0, Python 3.14.9 for vectors and 3.15.2 for the Unicode 17 generator, Lean 4.22.0, TLC 1.7.4 and OpenJDK 27.0.1.1.
- Formal input SHA-256 `47f60584c02ba4590b807277876db9dabf65743f08cee67c5f6399d8968b55a3`.
- The freshly built native oracle matched the executable used for the Rust runs byte for byte. Both had SHA-256 `9ea0778b04410c2792476d386b9862497e023215abb07323a542a1e6486be9fd`.
- The writer uses trusted local standard input and a single local filesystem. Cold startup authenticates the complete journal and pack contents before restoring the SQLite projection. Timings reflect the tested histories and machine. Process interruption tests do not establish device power-loss behavior or remote storage performance.
- The separate Stage 2 check `formal/check.py --require-complete` exited 2 with 21 Ring 0 and eight Ring 1 implementation groups open. The [obligation register](../formal/COVERAGE.md) remains unchanged. The roadmap reserves full closure for M5.
