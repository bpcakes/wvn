# wvn v0.34 architecture verification

**All 21 Ring 0 specification groups are Closed.** The [register](COVERAGE.md) maps the pinned rules to evidence. The [merge proofs](STORAGE.md#shared-restack-budgets) cover separate Patience and Myers limits and protected Markdown segments. [Queue replay](STORAGE.md#one-active-admission) checks one active admission per Change across all Branches in its Repository. The [record](RESULTS.txt) covers Stage 1. The eight companion specifications remain Partial and all 29 implementation groups remain Open.

[Proof and model index](specs/README.md) · [Native oracle](runner/ORACLE.md) · [Replay corpus](traces/README.md) · [Reviewed inputs](#reviewed-inputs)

## Check the active baseline

Run the following commands at the repository root.

```sh
python3 formal/check.py --inventory-only
python3 formal/check.py --status
python3 formal/check.py --require-spec-complete
python3 formal/check.py --require-complete
```

| Command | Decision |
| --- | --- |
| `--inventory-only` | Validate pins, vocabulary, both review columns, references, manifests and model configurations. Report whether results match current inputs. |
| `--status` | Also require a current verification record and matching corpus. |
| `--require-spec-complete` | Require all 21 Ring 0 specifications Closed, no Ring 0 conflicts and fresh native evidence before writing core Rust. S06 includes the former S07 duties. |
| `--require-complete --module NAME` | Require the core and the selected module to discharge their specification and implementation evidence. |
| `--require-complete` | Check all 29 groups across both rings. |

Exit 0 indicates success for the selected command. A readiness decision exits 2 for open obligations. Exit 1 indicates an execution or input error. A successful record can document a hold. The [architecture](../docs/architecture-rfc.md#L231-L239) and [companion](../docs/protocol-spec.md#L10-L15) define these two stages.

## Run Stage 1

```sh
python3 formal/check.py --language-only
python3 formal/check.py --sqlite-only
python3 -B -m formal.runner.queue_exit_vectors
python3 formal/check.py --log-only
python3 formal/check.py --list
python3 formal/check.py --area journal
python3 -B -m unittest discover -s formal/runner -p 'test_*.py'
python3 formal/check.py --record
```

- **Focused checks** run the terminology audit, the 38 SQLite checks, the signed interoperability suite or a single area with its transitive Lean dependencies. The terminology audit works before re-pinning. Use an area without the executable driver for quick theorem work.
- **Single-log evidence** covers eight machines. The two traversals each visit 16,457 distinct positive states summed over those models and compare all 42,570 changing edges. The 124 negative controls and 110 witnesses are separate runs. Each control must fail the named property in its weakened mode. Each witness must reach its stated outcome in Safe mode. [The trace guide](traces/README.md) describes the distinction.
- **Native execution** uses a fresh full build of `wvn-spec-oracle`. The [recording driver](runner/record.py) reuses the executable for the CBOR corpus, both graph comparisons and projected traces. It checks declarations with warnings as errors, checks the combined imports and allows only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. `--build-oracle PATH` also tests the binary before writing it to a new path outside this directory.
- **Independent histories** cover the published 16-frame chain, delegation, erasure, consolidation and a signed NeverStarted retry. The [second reader](runner/log_interop.py) compares literal bytes, Pack roles, signer observations, replay after purge and full and filtered views. Separate signed branches test direct restack, single-entry removal, autonomous landing, co-landing commitments, retraction, primary selection and policy source checks. Six [signed queue histories](runner/permission_vectors.py#L280) compare full and filtered replay with automatic admission enabled. The [signed S03 cases](STORAGE.md#reproduce-the-signed-cases) compare both slot orders and split frames. The [retraction histories](runner/retract_histories.py) compare all three shapes, before and after a later erasure, in both full and filtered bundles. The [eviction cases](runner/merge_conflict_vectors.py) check admission, tip, chunked inputs and loss of up to three versions. No server, personal keys or live object store are used.
- **Recording** checks both traversals, replays the traces and verifies the input fingerprint again before installing the matching report and JSON. Previous reports are preserved under `history/`. A failed run cannot certify changed inputs.

TLC evidence is bounded by the configurations and fairness assumptions. Lean proofs apply to the stated input predicates. Fixture counts, finite graph equality and SQLite experiments do not establish end-to-end implementation conformance.

## Stage 2 module studies

The [module manifest](specs/modules.toml) keeps companion studies separate even when the RFC links to a file in a shared area. `--module NAME` builds only that study and its imports. It reports its own fingerprint and does not change the Stage 1 record.

| Module | Groups |
| --- | --- |
| `wvn-git` | G01 |
| `wvn-host` | V02, D01, D02 |
| `wvn-task` | T01 |
| `wvn-vault` | K01 |
| `wvn-deploy` | E01, E02 |

```sh
python3 formal/check.py --module wvn-host
python3 formal/check.py --require-complete --module wvn-host
```

## Tools

| Tool | Requirement |
| --- | --- |
| Python | Python 3.11 or later with tomllib and SQLite STRICT support for the runner. The pinned generator also needs `compression.zstd`. Set `WVN_GENERATOR_PYTHON` to an interpreter with that module if necessary. |
| [Lean](https://github.com/leanprover/lean4/releases/tag/v4.22.0) | Match [lean-toolchain](lean-toolchain) and use a full distribution with the native compiler and libraries. Set `LEAN` and, if necessary, `LEANC`. |
| [TLC](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4) | Set `TLA2TOOLS_JAR` to the 1.7.4 jar and `JAVA` to the Java executable. |
| OpenSSL | Use `OPENSSL` to select an executable with the deterministic ML-DSA-87 and SLH-DSA-SHAKE-256s test interfaces. |
| Wire fixtures | Supply `blake3==1.0.12` and `zstandard==0.26.0` in the active interpreter or via `WVN_VECTOR_PYTHON`. The offline uv fallback uses Python 3.13 and cached wheels. |

Explicit tool settings take precedence. For Homebrew installations the runner locates the OpenSSL 4 and OpenJDK binaries using `HOMEBREW_PREFIX` or the location of `brew` on `PATH`. It also accepts ordinary `openssl` and `java` commands on `PATH`.

The report records tested versions. [The Unicode tables](specs/changes/Unicode17.lean) are checked in. Verify their derivation with `python3 -B formal/runner/unicode_data.py --check` under Unicode 17.0.0. The signed interoperability run also compares every code point to the pinned generator with `--check-vectors`.

## Maintain the suite

1. Review the four inputs together. Update [the review manifest](runner/review.toml) and the [register](COVERAGE.md), including direct theorem or configured property links for every group and a backlink for every affected clause.
2. Keep Ring 0 sources under their owning areas in `specs/`. Register each proof, TLA+ module, helper, control, witness and projection under the corresponding `suite.toml`. A Ring 0 import may not pull in a deferred study. [Historical files](history/pre-single-log/README.md) remain available for reference and never enter the active build.
3. Refresh the generated index with `python3 formal/check.py --write-index`. Review the inventory, run the tests and record both traversals. Recheck status and both readiness decisions against the same inputs.
4. Keep tool caches, native executables and scratch output outside the published tree. Use only repository-relative links for local files.

## Reviewed inputs

| Document | SHA-256 |
| --- | --- |
| [RFC](../docs/architecture-rfc.md) | `b1b142e24a8b5965312dfbb8d76815b152afef8010f5dc72fd1baffbe9ac97b0` |
| [Glossary](../GLOSSARY.md) | `72b85b09bffaf16d17dc9a50c3d510a778ecbaf9573a600a5a320257e1f9cb04` |
| [Normative companion](../docs/protocol-spec.md) | `287b33650583d7c0fd7b79576ff634289d98c4441c3929c40b96c7f2dbec1a1c` |
| [Signed vector generator](../docs/vectors/verify_ring0_vectors.py) | `932e197f3ff088d07561828871f790135ef58b4a7a061c4e4eb504744175aff5` |
