# M1 qualification

Use the [M1 row of the roadmap](../docs/architecture-rfc.md#113-phased-implementation-roadmap) to assess the local single-log writer and offline tools. The [run report](RESULTS.md) records the earlier M1 baseline. The [formal register](../formal/COVERAGE.md) remains authoritative for Stage 2 implementation closure.

## M1.1 stabilization

**Live write integration is on hold.** In the [M1.1 run](M1.1-RESULTS.md), both offline readers, the replay controls and all measured takeovers passed. Repeated Linux runs exceeded the proposed 250 ms append p95 budget. CI checks the larger workload and [read-only Git export](../docs/m2-integration.md#read-only-git-export) on stable Rust on Linux and macOS and records a qualification log for each platform.

| Implementation group | Checks exercised | Remaining limits |
| --- | --- | --- |
| S01, S05 | [Upload and purge checks](../crates/wvn-server/src/tests.rs) cover sequence consumption, independent drains, receipt recovery and ambiguous cache paths. [Replay cases](../crates/wvn-sim/tests/conformance_negatives.rs) cover seed eligibility, rollback and slot order. [Signed fixtures](failover.py) exercise dictionary isolation, fresh registration and blocked reintroduction. | Local single-filesystem provider. Pending uploads are ephemeral. Power loss and network storage remain unqualified. |
| S03, S06 | [Recovery workload](failover.py) checks takeover with the prior owner offline, wrong-epoch votes, an interrupted advance, reader contention, SQLite equality, a growing catalog and checkpoint fallback. | Recovery still authenticates the complete journal and pack inventory. A checkpoint accelerates only the SQLite fold. |
| A02, S03, X01 | [Writer decision replay](../crates/wvn-sim/tests/log_traces.rs) covers the seven safe witnesses and eight negative controls for LogAppenderMachine. [Signed replay](../crates/wvn-sim/tests/replay_e2e.rs) checks emitted commitments and their continuity, Lean operation 216 with a wrong-digest control, catalog changes against operation 285 and seed volumes against operation 335. | The trace feature covers two bounded projections. Full 41-coordinate correspondence, the rest of the corpus, concurrency exploration and crash campaigns remain open. |

With the kernel `trace` feature, `apply_on_disk_frame_traced` emits two canonical CBOR events for every accepted frame in order. The journal tuple records length, epoch, owner, clock and tip. Ordinal zero emits `Genesis`. Later frames emit `Claim` on an epoch change and `Offer` otherwise. The catalog tuple records storage epoch and counts of registered incarnations, retirements and redacted entries. Each event commits to its machine’s tuple before and after the frame using SHA-384. Failed frames emit nothing. The replay adapter checks the envelope and selected decisions independently. The [formal register](../formal/COVERAGE.md) remains unchanged.

The signed replay comparison starts Lean operation 335 from zero and checks exact L0 bytes for each repository. The existing [Python seed vectors](../formal/runner/durability_vectors.py#L747) read metadata field 5 (hash algorithm) instead of field 6 (physical size). Their signed publication cases start one byte below the cap, where any positive value saturates the counter. Correct the field and include a zero-start case when regenerating the [pinned formal record](../formal/runner/catalog.py#L359).

### Timing budgets

| Content workload | Initial packs | Signed sequence requests | Additional revisions | Packs at takeover |
| --- | ---: | ---: | ---: | ---: |
| Default | 68 | 32 | 32 | 103 |
| Larger CI case | 196 | 64 | 64 | 263 |

Both cases start with two published revisions. Each additional revision contributes one new header pack. The first two also exercise three data packs across two publications. The larger CI run separately checks a 1,024-frame recovery history.

The initial publication and each measured takeover must finish in under two seconds. The proposed p95 budget for sequence appends is 250 ms, measured from the stdio request through the durable response. The timer excludes caller signing and upload time. A retry checks each allocated sequence using a UTF-8 key with whitespace. Use `--extra-packs`, `--append-count` and `--append-budget-ms` to change this workload. The number of additional revisions follows `--append-count` with a minimum of two. Record any overrides with the results.

### Measuring durable writes

The [paired storage results](STORAGE-RESULTS.md) include per-request measurements from macOS, a Linux container layer and a Linux volume. The [workload](storage.py) uses the same signed sample and release binaries as the recovery checks below. Run it on the target filesystem by setting `TMPDIR` to a directory there. A manual CI run also saves per-request timings in `storage.jsonl`.

```sh
python3 -B qualification/storage.py --sample "$work/reference" \
  --output "$work/storage.jsonl" --runs 3 --load-hz 20
```

Each pair starts two independent stores. One trial runs alone. In the other, a thread publishes fresh 128 KiB files beside the store, syncing the file and parent directory and replacing eight names in rotation. The target is 20 publications per second. Inspect the achieved rate in each record. Trial order alternates. Each trial appends 64 signed sequence requests with 196 active packs, then grows the catalog to 263 packs and checks recovery. The background workload runs during the sequence batch. Each p95 must pass individually. A latency miss fails the command after all pairs, while correctness failures stop the run immediately.

The JSONL file contains one record per batch and one sample per request. `total_ns` measures wall time from stdin submission through the response. `journal_ns` includes conditional frame publication and the file and directory syncs. `sqlite_apply_ns` covers the transaction setup, cursor check and row updates. `sqlite_commit_ns` measures SQLite COMMIT including the WAL sync. The residual `other_ns` includes IPC, writer admission, signing, replay and acknowledgement checks. Compare phases on the same slow request. Individual phase percentiles do not add up to the total percentile.

## Reproduce the checks

Run from the repository root on macOS or Linux using stable Rust. The six root crates build offline. The local writer, Git exporter and Bolero each have a separate lockfile. Their first build requires the locked dependencies in the Cargo cache or access to the registry.

Install a C compiler, pkg-config, zstd, Git with SHA-256 support, OpenSSL with ML-DSA-87 and SLH-DSA-SHAKE-256s support, the matching OpenSSL development libraries, Lean 4.22.0, Java and TLC 1.7.4. See the [formal setup](../formal/README.md) for tool paths and pins. Set `OPENSSL_DIR` to the OpenSSL prefix if Cargo cannot locate the matching library. Put the same OpenSSL installation first on `PATH`.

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
python3 -B formal/check.py --sqlite-only
python3 -B formal/check.py --build-oracle "$WVN_SPEC_ORACLE"
python3 -B -m formal.runner.fastcdc_vectors
python3 -B -m formal.runner.scenario_vectors
python3 -B -m formal.runner.queue_exit_vectors
```

Continue in the same shell. These commands include the normally ignored native oracle, signed reference and TLC corpus tests.

```sh
cargo test --locked --offline --workspace --no-fail-fast -- --include-ignored
cargo test --locked --offline --release --workspace --no-fail-fast -- --include-ignored
cargo test --locked --offline --release --workspace --all-features -- --include-ignored
cargo test --locked --manifest-path crates/wvn-server/Cargo.toml
cargo test --locked --release --manifest-path crates/wvn-server/Cargo.toml
BOLERO_RANDOM_ITERATIONS=100000 cargo test --locked --release \
  --manifest-path qualification/Cargo.toml -- --nocapture
cargo build --locked --release -p wvn-cli
cargo build --locked --release --manifest-path crates/wvn-server/Cargo.toml
python3 -B docs/vectors/verify_ring0_vectors.py --export-sample "$work/reference"
python3 -B qualification/interop.py --sample "$work/reference"
python3 -B qualification/failover.py --sample "$work/reference" --runs 10 \
  --history-length 1024 --extra-packs 192 --append-count 64
cargo test --locked --release --manifest-path crates/wvn-git/Cargo.toml
cargo build --locked --release --manifest-path crates/wvn-git/Cargo.toml
python3 -B qualification/git_projection.py --sample "$work/reference"
```

If you set `CARGO_TARGET_DIR`, pass the resulting binary paths to the standalone scripts. Interoperability, recovery and storage accept `--wvn`. Recovery and storage also accept `--wvnd`. The Git checks use `--wvn-git`. Both Git and storage require `--sample`. The sample uses deterministic public test identities. Keep those keys out of real stores.

## What the checks establish

- [Bolero](tests/parity.rs) sends each input through the [shared Rust decisions](../crates/wvn-sim/tests/support/decisions.rs) and the independently compiled Lean oracle. The default campaign requires at least 10,000 inputs. A missing oracle, a transport error, a skipped campaign or a decision mismatch fails the test. The additional fixed case exercises the zero-counter boundary of operation 208.
- [Interoperability](interop.py) pins genesis and tip independently of the files. Python and Rust each produce a full bundle and one for each of `acme`, `payroll` and `web`. Both standalone verifiers read every output. The check compares the signed manifest fields other than export ID and time, the signer identity and every byte after the signed manifest. It scans for sibling repository identifiers, seeds and pack paths, plus the erased payload and salt. It also checks a forged writer and a revoked approval without a tip witness masking the rejection.
- [Recovery](failover.py) uses private copies of the store. It covers interrupted bootstrap, an administrative clock advance, a process kill after acknowledgement, idempotent retry and conflict, and rotation of the active writer key. A signed redaction removes a diagnostic after its first valid qualification. Both live and cold replay must reject a new qualification using that diagnostic. The recovery cases also check interrupted deletion, cache refills at old and new keys, sibling caches and newer checkpoints.
- The content handover case publishes two revisions with additional 128 KiB payloads. It compares all seven SQLite tables against a rebuild from genesis at three cuts, after publication, after the additional revisions and after the standby claims the log. It checks publication retries before and after takeover. Both offline readers check the final journal.
- Dictionary controls place a compressed member and its only dictionary in sibling publications. The Rust writer and the Rust full and filtered bundle readers must reject both slot orders. The valid history registers the dictionary later in the same entry, then uses it from a later frame.
- For the timed content takeover, a separate process holds a shared storage lock until the standby closes admission. The [writer tests](../crates/wvn-server/src/tests.rs) also cover a stalled reader, refusal to proceed through a pin, cancellation and retry.
- Each timed takeover starts at process launch and ends at the first successful `ReadCut`. Every run must restore the signed checkpoint, recover the expected log cut and finish in under two seconds. The script checks the previous writer's fence, the 11,001 ms acknowledgement drain, verification of the new log and a filtered bundle by both readers, and recovery with a missing or damaged checkpoint. The optional `--history-length` run adds signed checkpoint frames to the sample, then compares recovery using the newest image, an older image and a from-zero rebuild.
- The [writer tests](../crates/wvn-server/src/tests.rs) interrupt the SQLite transaction after journal publication, race conditional writes and verify the winning signature on duplicate publication. The committed signed journal is the source of truth.

## Offline export and verification

Obtain the trusted genesis digest and any expected tip witness out of band. Set `STORE`, `GENESIS`, `TIP` and `SIGNING_KEY` for the store being exported. The signing key is a PEM file for an enrolled, active GlobalAdmin or a RepoAdmin for the selected repository. **Omitting `--repo` exports every repository** and requires a GlobalAdmin. Use `--repo=-name` or `--repo=--name` for option-like repository IDs.

```sh
target/release/wvn verify-store "$STORE" --trust-genesis "$GENESIS" --expect-tip "$TIP"
target/release/wvn bundle export "$STORE" --repo acme --output acme.wvnbndl \
  --signing-key "$SIGNING_KEY" --trust-genesis "$GENESIS" --expect-tip "$TIP"
target/release/wvn bundle verify acme.wvnbndl --trust-genesis "$GENESIS" --expect-tip "$TIP"
```

Export verifies the source, replaces undisclosed slots with Merkle commitments, streams the selected inventory and packs, and verifies the staged output before publication. Use a new destination on a local filesystem with hard links. An existing output is never replaced. Allow temporary disk space for the staged file and verification spools.

## Local writer

`crates/wvn-server/target/release/wvnd` takes commands from a trusted local operator over standard input. It has no network listener. Use a local filesystem with shared and exclusive advisory locks, hard links and file and directory sync. Give each process an enrolled WriterNode identity and its matching key. The writer may finish a pending signed deletion on startup. Work on a private copy for experiments.

```sh
crates/wvn-server/target/release/wvnd --store "$STORE" --node "$NODE" \
  --signing-key "$NODE_KEY" --trust-genesis "$GENESIS" --expect-tip "$TIP"
```

The current epoch owner may open the store directly. A passive writer must explicitly supply `--claim REASON` to append a takeover. `--bootstrap FILE` installs an independently signed genesis into an empty journal. `--rebuild-view` skips checkpoint restoration. Startup prints a verified cut, then accepts one whitespace-delimited command per line.

| Command | Result |
| --- | --- |
| `read [ordinal]` | Return the local cut while the continuous-clock lease is valid. Refresh if the requested ordinal is ahead. |
| `cut [ordinal]` | Probe the current journal tip inline and require the cut to include the optional ordinal. |
| `upload REPO PACK_FILE` | Stream a complete WVNPACK1 file. Return the writer-assigned physical `key` and hex-encoded canonical `CatalogedPackMeta` in `meta`. |
| `abort PHYSICAL_KEY` | Cancel a reservation and start its ten-minute drain. |
| `reap` | Check abandoned uploads under the exclusive storage lock and report the count removed. Skips incarnations still draining. |
| `append FILE` | Validate a CBOR array of prepared entries and conditionally append one signed frame. Every newly registered pack requires a live reservation. |
| `append-timed FILE` | Same validation and durable response as `append`, with `journal_ns`, `sqlite_apply_ns` and `sqlite_commit_ns` on success. Timings stay outside the signed history. |
| `retry REPO ACTOR IDEM REQUEST_HASH` | Recover the committed position and any allocated sequence of an authenticated request. Use `@global` for global scope. A different request hash conflicts. |
| `retry-hex REPO ACTOR UTF8_IDEM_HEX REQUEST_HASH` | Same lookup with the exact UTF-8 key encoded as hex, including whitespace. |
| `checkpoint` | Publish an authenticated zstd-compressed snapshot of the disposable SQLite view. |
| `advance CLOCK_MS FILE` | Request a checkpoint with an explicit clock and a canonical CBOR array of administrative votes. |
| `quit` | Close the local service. |

The journal clock uses Unix milliseconds. Lease expiry and the takeover drain use a separate suspend-inclusive clock. When host time exceeds the signed clock by more than 24 hours, ordinary writes, checkpoints and claims return `ERR_CLOCK_JUMP_REQUIRES_ADMIN`. The current owner can still serve reads and accept `advance`. Supply a quorum of GlobalAdmin commands signed for the exact target time and epoch under `PS-WIRE-LOG-02`. The historical sample uses this recovery path before the writer appends new requests.

An append that retires the current signing key returns its committed cut and closes the stdio service. Restart with the replacement key. Library calls to `append`, `checkpoint` and `publish_checkpoint` return the cut directly.

### Recovery when the old owner is unavailable

Collect votes for the **incoming epoch** and the exact target clock. Use the same signed command format as `advance`. Pin the last verified tip and supply both recovery flags.

```sh
crates/wvn-server/target/release/wvnd --store "$STORE" --node "$NODE" \
  --signing-key "$NODE_KEY" --trust-genesis "$GENESIS" --expect-tip "$TIP" \
  --claim offline --recovery-clock "$CLOCK_MS" --recovery-votes "$VOTES"
```

The writer prevalidates both signed frames under the exclusive storage lock. The claim advances exactly 10,000 ms. Only the voted checkpoint can make the large jump. Its image covers the prefix immediately before the claim. The first public response follows both writes. These are separate conditional writes. If interrupted, inspect the verified tip and epoch. If only the claim committed, reopen as that owner without `--claim` using the updated tip and issue `advance CLOCK_MS FILE` for the held epoch. If both committed, use `retry @global` with the original vote's actor, idempotency key and request hash to recover its position.

### Pack registration and reclamation

**Local input change** — for tags 10, 14, 20 and 21 use `upload` before submitting newly added packs. Copy the decoded `meta` value into the added or replacement pack array. Prepare any signatures that bind physical metadata after allocating the keys. Existing catalog references, previously signed journals and bundles keep their wire format. A file copied directly into `packs/` lacks a reservation. Check `retry` first after a lost response.

Each PUT consumes a fresh per-epoch sequence before writing, including failed and timed-out PUTs. Keep `.wvnd/pack-sequences` with the store. A reservation lasts at most 30 minutes and ends on registration, abort, restart or epoch change. The local writer checks the five-minute PUT deadline before and after publication. A blocked filesystem call may return late. Such an upload receives no success acknowledgement. Registration verifies member content and dictionary closure.

The writer waits ten minutes after startup or takeover before deleting orphan packs. Within a running writer, an abort or observed expiry starts a separate ten-minute drain for that physical key. Unrelated uploads cannot reset it. The sweeper runs at ten-minute intervals after the initial drain. It requires an uncontested tip and age strictly over 24 hours against both wall and journal clocks. It skips pending uploads and all registered incarnations, including signed retirements. Preserve `.wvnd/reaping.cbor` when present and the `authority/deletes` receipts so an interrupted unlink can be completed. With the library, drive `Writer::poll` at least every five seconds.

### Replay compatibility

Before upgrading an existing deployment, verify a stable copy of its store and any required bundles with the new Rust reader and the original trust anchors. The wire format is unchanged. The reader now rejects two kinds of history that earlier versions could accept.

- A surviving compressed pack must have a `RawDict0` witness in the registering entry's own packs or the previously active catalog. Another slot cannot supply the witness. Later repacking may supply the bytes. A retired pack's archived directory has no compression envelope, so offline replay can establish only the retained membership for that pack.
- A `sys.packs` event with additions and no retirements needs **both** 100 accepted landings and 64 MiB of new L0 packs since the last seed in that repository. Each `CommitLanding` contributes one landing. Each `PublishRevision` contributes the physical sizes of its added packs. Only earlier frames can qualify a seed. A successful seed resets the meter and any traffic in sibling slots counts toward the next seed. A failed frame leaves the meter unchanged.

A rebuild reconstructs these checks from the signed journal. Preserve the original journal and report any rejected ordinal before switching writers. The pinned Python reference remains unchanged. Its acceptance alone cannot establish compatibility with the new checks.

### Checkpoints and caches

Checkpoint creation uses streaming hashes without an 8 GiB creation ceiling. Restore limits both compressed and decompressed input to 8 GiB and falls back to an older checkpoint or a cold fold. Allow space for the SQLite view, the backup and the compressed image. A retry may replace an unsigned image at the current cut. Private staging files from interrupted publications are cleaned under the exclusive lock.

Use `cache-local/<high>/<low>/...` for new local cache data, encoding the repository and directory segments as nibble pairs. A plain terminal filename is supported. Use `cache-logical/<repo>/<key>` for explicit logical exports on a case-sensitive filesystem. Legacy mixed `cache/` paths still work when their scope is unique. An ambiguous legacy path affecting a proposed redaction blocks admission before the journal write. For example, `cache/g/b/thumb` can mean repository `g` with key `b/thumb` or repository `a` with key `thumb`. Stop refills and move the file under the correct explicit root with its relative path intact. If a redaction is already pending, restart the writer to resume it. A duplicate logical key across roots also blocks the purge.

Keep published packs immutable. Content appends check file identities and verify new packs. Replacement, retirement and redaction trigger full catalog verification. Use `Writer::with_pinned_cut` for one short local read. For chunked work use `Writer::with_reader_pin` and call `pin.check()?` before every chunk and before publishing a cache refill. Keep local I/O inside the callback and client network waits outside it.

The initial local budgets are **250 ms** for one reader callback including its tip probe and **500 ms** for exclusive lock contention. A waiting exclusive operation closes admission to new readers. `ERR_READ_PIN_EXPIRED` and `ERR_STORAGE_BUSY` require releasing the pin and retrying against a fresh cut. Discard incomplete work and validate the cut before resuming a transfer. The writer rejects a late callback result. Cancellation is cooperative. A blocked system call may outlive either budget, and a timed-out takeover leaves the original pin intact. These budgets do not bound the time needed to authenticate a large store.

Keep `.wvnd/purges` with the cache and deletion receipts. Each marker binds a completed cache scan to the repository and signed redaction frame. The standalone offline tools expect a stable store or snapshot.

Cold startup verifies signatures, the full journal and pack contents from genesis. A verified checkpoint accelerates the SQLite fold by restoring its prefix and applying the tail. The measured recovery time applies to the signed sample on the recorded host. Requalify larger logs, slower storage and different provider builds separately.
