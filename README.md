# `wvn` (*woven*)

**An open-source, agent-native source control and delivery system in Rust—built for high-concurrency coding-agent swarms and designed to remain offline-verifiable for decades.**

> **Status** — Stage 2 is in progress. The Rust CLI verifies stores and signed portable bundles. The local `wvnd` writer manages uploads, orphan cleanup and administrator-approved takeover. [M1.1 qualification](qualification/M1.1-RESULTS.md) passed interoperability and recovery checks on macOS and Linux. You can now [export landed history to a cloneable Git bundle](docs/m2-integration.md#read-only-git-export). Live writes and shared cache delivery remain on hold after a [loaded Linux run](qualification/STORAGE-RESULTS.md) exceeded the append latency budget. The [formal record](formal/RESULTS.txt) lists all 21 Ring 0 specification groups as closed and all 21 Ring 0 implementation groups as open.

---

## Project Goals

Traditional Git workflows and commit-addressed CI break down when dozens of coding agents work concurrently on the same repositories:

- **Branch sprawl and fragile history rewrites:** Agents work on stable **`ChangeId`s** with first-class algebraic **`Conflict`** nodes rather than disposable global Git branches.
- **Serial CI ceilings:** Verification is bound to exact content scopes (**`ScopeManifest`** and signed **`Receipt`s**) rather than opaque commit hashes, enabling scope-qualified parallel **`MergeTrain`** lanes, speculative pipelining, and repeatable **`SignedApproval`** carry-forward.
- **Lost engineering intent:** Every **`Revision`** carries a mandatory **`IntentRecord`** capturing the goal, acceptance criteria, decisions, and optional trace reference alongside the code delta.
- **Split-brain storage and cryptographic lock-in:** A single post-quantum-signed (`ML-DSA-87` / `SLH-DSA-SHAKE-256s`, zero classical ECC), Merkle-indexed **Authority journal** over immutable content-addressed **`WVNPACK1`** packs is the sole durable source of truth. Local SQLite is a 100% disposable materialized view, and **`RedactContent`** supports secret/PII erasure without breaking historical Merkle verification.
- **The 2050 Stranger Test:** If all `wvn` source code disappeared in 2050 and only the **Pack store** bytes (or a streamed single-repository `WVNBNDL1` **`PortableBundle`**), an out-of-band genesis digest, and [docs/protocol-spec.md](docs/protocol-spec.md) survived, an independent clean-room reader—with no live server, no SQLite database, and no syntax parser—can deterministically fold the log and cryptographically verify the entire history offline.

### Two-Ring Architecture

To let the core stay small and permanent for 20–30 years while execution and delivery tooling evolves freely, `wvn` splits strictly into two rings:

1. **Ring 0 — The Permanent 2050 Core:** Deterministic canonical CBOR wire formats, algorithm-tagged hashes (`BLAKE3-256`, `SHA-384`, `SHA-512`), pure post-quantum signatures, single-log `SignedJournalFrame` fold, immutable `WVNPACK1` packs with `1 MiB` normalized FastCDC, Bonsai `FileChange` revisions, tree-bound `.wvn/policy.cbor`, cryptographic `CheckSatisfied` receipts, repeatable parser-free 3-way `CleanAutoRestack3Way` + `ProseGuard`, minimal durable `MergeTrain` admission/co-landing, and offline `WVNBNDL1` bundle verification.
2. **Ring 1 — Replaceable Protocol & Companion Modules:** Git Smart-HTTP v2 frontend and mirror exporter (`wvn-git`), per-host CoW workspace slots and shared build cache (`wvn-host`), replaceable parallel/pipelined `MergeTrain` scheduler, task tracking, envelope vault, and deployment orchestration—persisting structural events into Ring 0's single log via `ModuleEvent`.

---

## How `wvn` Is Being Made

The [read-only Git exporter](docs/m2-integration.md#read-only-git-export) projects landed history from a fixed, verified store into a cloneable Git bundle. The [M2 integration draft](docs/m2-integration.md) also covers push retries, reader lifetimes, Slot handoff and cache isolation.

`wvn` is being built **specification-first and verification-driven**, using formal methods and adversarial review before writing product code:

1. **Stage 1 — Formal Specification, Reference Verifier & Proof Suite (Completed for Ring 0):**
   - Normative architecture, domain glossary, and byte-level wire/state-machine companion ([docs/architecture-rfc.md](docs/architecture-rfc.md), [GLOSSARY.md](GLOSSARY.md), [docs/protocol-spec.md](docs/protocol-spec.md)).
   - Zero-dependency Python + OpenSSL 3.5+/4.x reference vector generator and standalone 2050 CLI verifier ([docs/vectors/verify_ring0_vectors.py](docs/vectors/verify_ring0_vectors.py)).
   - Mechanized formal verification suite in [formal/](formal/README.md): **375 Lean 4 modules** (3,100+ audited declarations and a compiled native `wvn-spec-oracle`), **8 TLA+/TLC bounded state-machine models** checked under dual independent traversals, SQLite regression checks, and signed-history interoperability tests—iterated through multi-round adversarial review until all `21/21` Ring 0 specification obligation groups reached `Closed` with `0` conflicts.
2. **Stage 2 — `#![forbid(unsafe_code)]`, Zero-Dependency Sans-IO Rust Core (In Progress):**
   - All Ring 0 Rust crates (`wvn-core`, `wvn-cas`, `wvn-kernel`, `wvn-verify`, `wvn-sim`, `wvn-cli`) are written in safe Rust 2024 (MSRV 1.85) with **zero external crate dependencies**, isolating I/O, PQC libraries, and compression behind Sans-IO traits.
   - `wvn-kernel` replays all 22 journal entry tags across two passes. Entries consult the pre-frame revision index and may use their own pack additions. An archived pack index can prove membership only for reads strictly before retirement.
   - Store and full-bundle replay check the 16 MiB frame limit and inventory capacity across all repository filters. Filtered replay checks the disclosed view. The storage epoch advances once per frame with a visible catalog change.
   - `wvn-verify` streams pack data and spools bundle frames to disk. Replay applies file changes one greedy page at a time, with a 256 MiB budget for encoded key/value pairs. ProseGuard retains chunk offsets and one payload chunk per file during comparison. It can reread chunks to compare long code blocks byte for byte.
   - Revision snapshots share unchanged file metadata. Editing one path in a tree of *n* files retains O(log *n*) additional index nodes. Replay still keeps journal metadata, pack indexes and changed paths in memory, and checks the full tree on publication.
   - `wvn-sim` compares selected Rust operations with Python and the compiled Lean oracle, including file-change paging, inventory layout and ProseGuard. The signed 16-frame interoperability case compares full store and bundle state. With `WVN_SPEC_ORACLE` set, it compares catalog epoch transitions with Lean operation 285 and per-repository seed volumes with operation 335.
   - `wvn-server` and the Bolero qualification harness have separate Cargo workspaces and lockfiles. The local writer updates the SQLite rows touched by each verified frame. It reuses verified pack indexes for ordinary appends and checks new packs before registration. Cold startup verifies the complete signed history and active pack contents before restoring the SQLite projection from an authenticated checkpoint.

---

## Repository Layout

```text
docs/
  architecture-rfc.md            # Two-Ring architecture and design RFC
  protocol-spec.md               # Sole normative Ring 0 wire, fold & projection spec (PS-*)
  vectors/verify_ring0_vectors.py# Reproducible PQC vector generator & 2050 CLI verifier
GLOSSARY.md                      # Canonical domain terminology
formal/
  README.md                      # Formal verification guide and reproduction commands
  COVERAGE.md                    # Complete obligation register (Ring 0 & Ring 1)
  RESULTS.txt                    # Recorded dual-traversal verification results
  specs/                         # Lean 4 proofs, TLA+ models, and native wvn-spec-oracle
crates/
  wvn-core/                      # Canonical CBOR, BLAKE3/SHA-384/512, PQC traits, Unicode 17, 3-way merge & ProseGuard
  wvn-cas/                       # 1 MiB FastCDC 2020, WVNPACK1/.widx (kinds 1..16), WVNBNDL1 streaming framing
  wvn-kernel/                    # Sans-IO two-pass apply_frame (tags 0..21), ReadLease, footprints, policy, receipts, MergeTrain
  wvn-verify/                    # Streaming offline store & WVNBNDL1 bundle verifier, HistoricalPackStore, SystemZstdCodec
  wvn-sim/                       # OpenSSL PQC test adapter, Lean oracle client, conformance & adversarial test suites
  wvn-cli/                       # Offline wvn verify-store, bundle export and bundle verify
  wvn-server/                    # Local wvnd, conditional append, read fencing and SQLite checkpoints
  wvn-git/                       # Offline Ring 1 Git export for stock SHA-1 and SHA-256 clones
qualification/                   # Bolero parity, Python/Rust interoperability and writer recovery
```

---

## Verifying Locally

```sh
# Run the Rust Ring 0 workspace tests and strict lints (offline, zero external crates)
cargo test --offline --workspace
cargo clippy --offline --workspace --all-targets -- -D warnings
cargo fmt --all -- --check

# Require OpenSSL 3.5+/4.x FIPS 204/205 PQC signature checks and run live 16-frame Python/Rust interop
WVN_REQUIRE_PQC=1 cargo test --offline --workspace
WVN_REQUIRE_PQC=1 cargo test --release -p wvn-sim --test replay_e2e rust_replays_reference_16_frame_store_and_4_bundles -- --ignored --nocapture

# Verify a local Pack store or WVNBNDL1 PortableBundle offline with the Rust CLI
cargo run --release -p wvn-cli -- verify-store <dir> --trust-genesis <hex>
cargo run --release -p wvn-cli -- bundle verify <file.wvnbndl> --trust-genesis <hex>

# Check the formal verification record and obligation register status (Python 3.11+)
python3 formal/check.py --status

# Run the standalone Python/OpenSSL 2050 vector generator and verifier
python3 docs/vectors/verify_ring0_vectors.py
```

See [formal/README.md](formal/README.md) for building the compiled Lean 4 `wvn-spec-oracle`. The [M1 qualification guide](qualification/README.md) covers the full suite including normally ignored tests, Bolero, signed export, cross-language verification, writer crash recovery and timed takeovers. The legacy `wvn verify-bundle` spelling remains available.

---

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.
