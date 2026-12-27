# M1 qualification

Use the [M1 row of the roadmap](../docs/architecture-rfc.md#113-phased-implementation-roadmap) to assess the local single-log writer and offline tools. The [run report](RESULTS.md) records the inputs, observations and limits of the latest local qualification. The [formal register](../formal/COVERAGE.md) remains authoritative for Stage 2 implementation closure.

## Reproduce the checks

Run from the repository root on macOS or Linux. The six root crates build offline with Rust 1.85 or newer. The local writer and Bolero each have a separate lockfile. Their first build requires the locked dependencies in the Cargo cache or access to the registry.

Install a C compiler, pkg-config, zstd, OpenSSL with ML-DSA-87 and SLH-DSA-SHAKE-256s support, the matching OpenSSL development libraries, Lean 4.22.0, Java and TLC 1.7.4. See the [formal setup](../formal/README.md) for tool paths and pins. Set `OPENSSL_DIR` to the OpenSSL prefix if Cargo cannot locate the matching library. Put the same OpenSSL installation first on `PATH`.

The pinned Unicode generator needs Unicode 17. The policy fixtures exercise TOML 1.0 parsing. Keep their interpreters separate. This example uses `uv` and creates a private directory for all generated samples and the native executable.

```sh
set -eu
work="$(mktemp -d)"
uv venv --python 3.14 "$work/vectors"
uv venv --python 3.15 "$work/generator"
for env in vectors generator; do
  uv pip install --python "$work/$env/bin/python3" blake3==1.0.12 zstandard==0.26.0
done
export PATH="$work/vectors/bin:$PATH"
export WVN_VECTOR_PYTHON="$work/vectors/bin/python3"
export WVN_GENERATOR_PYTHON="$work/generator/bin/python3"
export OPENSSL="$(command -v openssl)"
export WVN_REQUIRE_PQC=1
export WVN_SPEC_ORACLE="$work/wvn-spec-oracle"

python3 -B formal/check.py --status
python3 -B formal/check.py --inventory-only
python3 -B -m unittest discover -s formal/runner -p 'test_*.py'
"$WVN_GENERATOR_PYTHON" -B formal/runner/unicode_data.py --check
python3 -B formal/check.py --require-spec-complete
python3 -B formal/check.py --build-oracle "$WVN_SPEC_ORACLE"
python3 -B -m formal.runner.fastcdc_vectors
python3 -B -m formal.runner.scenario_vectors
python3 -B -m formal.runner.queue_exit_vectors
```

Continue in the same shell. The oracle and signed reference tests are normally ignored because of their tool requirements. The following commands include both.

```sh
cargo test --locked --offline --workspace --no-fail-fast -- --include-ignored
cargo test --locked --offline --release --workspace --no-fail-fast -- --include-ignored
cargo test --locked --offline --release --workspace --all-features -- --include-ignored
cargo test --locked --release --manifest-path crates/wvn-server/Cargo.toml
BOLERO_RANDOM_ITERATIONS=100000 cargo test --locked --release \
  --manifest-path qualification/Cargo.toml -- --nocapture
cargo build --locked --release -p wvn-cli
cargo build --locked --release --manifest-path crates/wvn-server/Cargo.toml
python3 -B docs/vectors/verify_ring0_vectors.py --export-sample "$work/reference"
python3 -B qualification/interop.py --sample "$work/reference"
python3 -B qualification/failover.py --sample "$work/reference" --runs 10 --history-length 1024
```

For the minimum supported toolchain, repeat the Cargo tests with `cargo +1.85.0 test`. Use a separate `CARGO_TARGET_DIR` or reset it before running the standalone scripts. Both scripts accept an explicit `--wvn` binary path and the recovery script also accepts `--wvnd`. Omitting `--sample` generates a new fixture. The sample uses deterministic public test identities. Keep those keys out of real stores.

## What the checks establish

- [Bolero](tests/parity.rs) sends each input through the [shared Rust decisions](../crates/wvn-sim/tests/support/decisions.rs) and the independently compiled Lean oracle. The default campaign requires at least 10,000 inputs. A missing oracle, a transport error, a skipped campaign or a decision mismatch fails the test. The additional fixed case exercises the zero-counter boundary of operation 208.
- [Interoperability](interop.py) pins genesis and tip independently of the files. Python and Rust each produce a full bundle and one for each of `acme`, `payroll` and `web`. Both standalone verifiers read every output. The check compares the signed manifest fields other than export ID and time, the signer identity and every byte after the signed manifest. It scans for sibling repository identifiers, seeds and pack paths, plus the erased payload and salt. It also checks a forged writer and a revoked approval without a tip witness masking the rejection.
- [Recovery](failover.py) uses private copies of the store. It checks a process kill after acknowledgement, idempotent retry and conflict, a signed redaction and recovery on either side of deletion. It checks deletion of packs, pre-redaction checkpoints and cache entries in the affected repository. Sibling caches and newer checkpoints must survive.
- Each timed takeover starts at process launch and ends at the first successful `ReadCut`. Every run must restore the signed checkpoint, recover the expected log cut and finish in under two seconds. The script checks the previous writer's fence, the 11,001 ms acknowledgement drain, verification of the new log and a filtered bundle by both readers, and recovery with a missing or damaged checkpoint. The optional `--history-length` run adds signed checkpoint frames to the sample, then compares recovery using the newest image, an older image and a from-zero rebuild.
- The [writer tests](../crates/wvn-server/src/tests.rs) interrupt the SQLite transaction after journal publication, race conditional writes and verify the winning signature on duplicate publication. The committed signed journal is the source of truth.

## Offline export and verification

Obtain the trusted genesis digest and any expected tip witness out of band. Set `STORE`, `GENESIS`, `TIP` and `SIGNING_KEY` for the store being exported. The signing key is a PEM file for an enrolled, active GlobalAdmin or a RepoAdmin for the selected repository. **Omitting `--repo` exports every repository** and requires a GlobalAdmin.

```sh
target/release/wvn verify-store "$STORE" --trust-genesis "$GENESIS" --expect-tip "$TIP"
target/release/wvn bundle export "$STORE" --repo acme --output acme.wvnbndl \
  --signing-key "$SIGNING_KEY" --trust-genesis "$GENESIS" --expect-tip "$TIP"
target/release/wvn bundle verify acme.wvnbndl --trust-genesis "$GENESIS" --expect-tip "$TIP"
```

Export verifies the source, replaces undisclosed slots with Merkle commitments, streams the selected inventory and packs, and verifies the staged output before publication. Use a new destination on a local filesystem with hard links. An existing output is never replaced. Allow temporary disk space for the staged file and verification spools.

## Local writer

`crates/wvn-server/target/release/wvnd` takes commands from a trusted local operator over standard input. It has no network listener. Use a local filesystem with reliable exclusive locks, hard links and file and directory sync. Give each process an enrolled WriterNode identity and its matching key. The writer may finish a pending signed deletion on startup. Work on a private copy for experiments.

```sh
crates/wvn-server/target/release/wvnd --store "$STORE" --node "$NODE" \
  --signing-key "$NODE_KEY" --trust-genesis "$GENESIS" --expect-tip "$TIP"
```

The current epoch owner may open the store directly. A passive writer must explicitly supply `--claim REASON` to append a takeover. `--bootstrap FILE` installs an independently signed genesis into an empty journal. `--rebuild-view` skips checkpoint restoration. Startup prints a verified cut, then accepts one whitespace-delimited command per line.

| Command | Result |
| --- | --- |
| `read [ordinal]` | Return the local cut while the continuous-clock lease is valid. Refresh if the requested ordinal is ahead. |
| `cut [ordinal]` | Probe the current journal tip inline and require the cut to include the optional ordinal. |
| `append FILE` | Read a canonical CBOR array of prepared entries, validate the proposal and conditionally append one signed frame. Referenced packs must already be present. |
| `retry REPO ACTOR IDEM REQUEST_HASH` | Recover the committed position and any allocated sequence of an authenticated request. Use `@global` for global scope. A different request hash conflicts. |
| `checkpoint` | Publish an authenticated zstd-compressed snapshot of the disposable SQLite view. |
| `advance CLOCK_MS FILE` | Request a checkpoint with an explicit clock and a canonical CBOR array of administrative votes. |
| `quit` | Close the local service. |

Cold startup verifies signatures, the full journal and pack contents from genesis. A verified checkpoint accelerates the SQLite fold by restoring its prefix and applying the tail. The measured recovery time applies to the signed sample on the recorded host. Requalify larger logs, slower storage and different provider builds separately.
