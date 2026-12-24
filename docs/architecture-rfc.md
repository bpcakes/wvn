# `wvn` (*woven*) — Two-Ring Agent-Native SCM in Rust (Architecture & v0.34 Design RFC)

> [!IMPORTANT]
> **Two-Ring 2050 Architecture & Stage 1 Readiness Scope.** `wvn` (*woven*) coordinates high-concurrency agent swarms and software delivery across **Repositories** (`wvn` CLI, `wvnd` server, `wvn-host` local daemon). To build a system whose core endures for 20–30 years while surrounding execution and delivery tooling evolves freely, `wvn` separates into **Ring 0 — The Permanent 2050 Core** (§§1–6, normatively specified in [protocol-spec.md](./protocol-spec.md) across `PS-CORE-01..05`, `PS-WIRE-*`, `PS-MUT-*`, and `PS-PROJ-00..08`, with reproducible OpenSSL PQC reference vectors in [verify_ring0_vectors.py](./vectors/verify_ring0_vectors.py)) and **Ring 1 — Replaceable Protocol & Companion Modules** (§§7–10). [GLOSSARY.md](../GLOSSARY.md) defines canonical domain terminology, and the formal verification suite ([README.md](../formal/README.md), [specs/README.md](../formal/specs/README.md), [COVERAGE.md](../formal/COVERAGE.md), [STORAGE.md](../formal/STORAGE.md), [ORACLE.md](../formal/runner/ORACLE.md), [traces/README.md](../formal/traces/README.md), [RESULTS.txt](../formal/RESULTS.txt)) governs implementation in two stages: Stage 1 (`python3 formal/check.py --require-spec-complete`) requires `0 Conflict` and `21/21 Spec = Closed` across the **Ring 0 Permanent Core** (`A01..A03, S01..S06, S08, V01, V03, C01..C05, R01..R02, T02, X01`) before writing Ring 0 Rust crates (`wvn-core`, `wvn-kernel`), while Ring 1 module groups (`G01, V02, D01, D02, T01, K01, E01, E02`) qualify their respective Ring 1 companion crates in Stage 2 (`python3 formal/check.py --require-complete`).

---

## 1. Empirical Swarm Bottlenecks, the 2050 Stranger Test & Core Axioms

Continuous 20-worker + 1-lead coding-agent swarms operating on production Rust/TypeScript repositories (`25k+` files, up to `270+` **Landings**/day) expose four structural mismatches in Git and commit-addressed CI:

1. **Serial Verification Ceilings vs. Partial Scope Independence**: Peak swarm load reaches `~28` **Landings**/hour while full Rust test suites take `~29` minutes—capping a single serial window of `8` near `~16`/hour. In empirical dependency traces, `~91%` of nearby Landings touch disjoint files and **`~49%` of individual Change pairs have disjoint crate-check scopes** (enabling parallel narrow lanes when all overlapping `landing_checks` are scope-qualified), whereas multi-change windows of `8` or whole-tree checks share scope and therefore rely on **speculative pipelining + shared compilation caches**.
2. **Duplicated Build Directories & Cold Runner Compilations**: Recycling dozens of Git worktrees accumulates `18+ GiB` per `target/` directory (`100+ GiB` across six checkouts) while leaving clean CI sandboxes cold—and off-the-shelf `sccache` misses across directories without `--remap-path-prefix` / `SCCACHE_BASEDIRS` and cannot cache linked Rust test binaries.
3. **Ephemeral Reasoning & Failed Restacks**: Plain commit messages discard *why* a **Change** was made—its goal, acceptance criteria, trade-offs, and trace—forcing manual intervention when a Change enters `NeedsRepair`, while storing CI receipts inside a Git tree pollutes the tree it attests.
4. **Split-Authority Recovery Fragility & Cryptographic Lock-In**: Splitting truth between local SQLite and object storage creates complex multi-phase restore barriers and loses unlanded work on host failure, while hardcoding untagged classical `Ed25519` keys, unrotatable identities, unsigned raw storage frames, or non-erasable blobs creates multi-decade migration and secret-spillage deadlocks.

### The 2050 Stranger Test

Every decision in **Ring 0** is governed by one durability test:

> **If all `wvn` source code were lost in 2050 while only the `PackStore` bytes (or a streamed single-repository `PortableBundle` for repository `r`), an out-of-band `genesis_frame_0_digest` trust anchor, and [protocol-spec.md](./protocol-spec.md) survived, could an independent engineer—with zero live server, zero SQLite database, and zero `tree-sitter` parser—deterministically fold the log and cryptographically verify every `SignedJournalFrame`, global key rotation and role grant, `ScopeTag` non-omission proof, and every disclosed `Revision`, `IntentRecord`, `CheckSpec` command, `EnvFingerprint`, `Receipt`, `SignedApproval`, `Release`, and `RedactContent` erasure (across all repositories in a full store, or across global control state and `r` in a filtered `r` bundle) offline?**

### Four Foundational Ring 0 Decisions (`PS-CORE-01..05`)

1. **One PQC-Signed, Merkle-Indexed Log Is the Sole Authority (`PS-CORE-05`, `PS-WIRE-JF-01`, `PS-WIRE-LOG-01..06`, `PS-MUT-00`, `PS-MUT-LOG-01..02`)**:
   - Every durable mutation across Ring 0—and Ring 1 modules via `LogEntry::ModuleEvent` (`tag = 21`, with mandatory `idem_key` replay protection)—commits to **one contiguous, zero-based, hash-chained `SignedJournalFrame` log** (`journal/<ordinal_u64>.cbor`, `<= 16 MiB` per frame) in `PackStore` via a single active `LogAppender` fenced by monotonic **`Writer epoch`** (`ClaimWriterEpoch`, with one designated `epoch_owner[e]` per epoch and digest-fenced `AlreadyExists` resolution so racing standbys cannot both become active). Every `FrameHeader` (`<= 1 h` autonomous / `<= 24 h` signed forward clock advance, with an hourly idle `wvnd` `PublishCheckpoint` heartbeat and `GlobalAdmin`-quorum `AdvanceClock` `tag = 9` for `> 24 h` downtime recovery so buggy wall clocks cannot leap to 2099) is signed under `"wvn-jframe-sig-v1\0"` by the active `WriterNode` PQC key so an attacker with raw `PackStore` write access cannot forge frames or tamper mid-chain (while detecting silent raw-store tail removal compares the store tip against an out-of-band/mirrored `tip_frame_digest` witness or `SignedPortableBundleManifest.tip_frame_digest`).
   - Active servers measure `WRITER_READ_LEASE_MS = 10 s` on an OS **continuous suspend-inclusive monotonic clock** (`CLOCK_BOOTTIME` / `mach_continuous_time()`) from the start of each tip probe, providing two explicit freshness contracts: `< 10 s` strict bounded real-time staleness for default cached reads, and immediate `0` stale-frame freshness via inline `Freshness::ReadCut` / `min_seen_ordinal >= applied_log_len` tip confirmation plus a `> 10.5 s` (`>= 10,501 ms`) continuous-clock post-takeover drain before confirming any security-narrowing mutation (`RevokeIdentity`, key/role removal, or `RedactContent`).
   - At AWS S3's `~50–200 ms` small-object conditional `PUT` latency, group-committing `1..64` footprint-disjoint `LogEntry` items delivers `~320–1,200` durable mutations/sec (`~500–2,300` durable `F_FULLFSYNC` mutations/sec on standalone `LocalPackStore`) with **`RPO = 0` for all acknowledged state**.
   - Every administrative entry (`SignedRootOperatorCommand`), `ApproveRevision` (`SignedApproval`), and client mutation (`CallerAuth`, checked against an explicit `RoleId` `0..5` authorization matrix and cold-recomputable `LoggedRequestPreimage` `req_hash` tuples) embeds its own PQC signature inside the log, and every queue eviction (`EvictToNeedsRepair`), retired pack reference (`RetiredPackRef` authenticated against upload-committed `CatalogedPackMeta.widx_digest` and `.widx`-indexed `RetiredWidx` `kind = 16`), and release promotion (`PromoteOrFailRelease`) is recorded explicitly so **`apply_frame` is a 100% parser-free pure fold**.
   - Local SQLite WAL is a **100% disposable materialized view**: checkpoint-assisted failover (`checkpoints/<L>.db.zst`) recovers in **`< 2 s`**, while deleting all checkpoints after 20 years (`~7.3M` frames at `1,000` frames/day; `~35 GB` of `ML-DSA-87` per-frame signatures + headers in a streamed `WVNBNDL1` single-repository bundle) remains 100% recoverable via an offline `~1–2 hour` from-zero fold. Because no global `scope_repo == null` entry or `TaskRef` names any Repository, per-Repository `SetRunnerRepo` grants, strictly repository-local `QueueTransition` entries with salted `CoLandGroupSpec` partner commitments (`"wvn-coland-v1\0"`), co-framed per-Repository `CommitLanding` entries, runner-verifiable `bind_nonce`-keyed `UpstreamBindCommit` (`"wvn-upstream-bind-v1\0"`) consumer receipt bindings, keyed-PRF `TokenClaims.repo_grant_commitments` (opening path rules solely for `scope_repo`), and `repo_scope_seed`-salted `[1, [ScopeTag, BodyDigest]]` Merkle stubs (`entries_root`) prove **both zero omission of global/own-Repository entries and zero undeclared cross-Repository disclosure (including against offline dictionary guessing)**.
2. **Mandatory `IntentRecord` & Complete `.widx`-Indexed Evidence (`PS-WIRE-TREE-02`, `PS-WIRE-PACK-01`, `PS-WIRE-CHK-01..03`, `PS-WIRE-POL-02`)**:
   - Every **Revision** binds a mandatory immutable `IntentRecord` (`kind = 7` in `TreePack` referencing a `32`-byte `erase_salt`-prefixed `DataPack` `WholeBlob` `prose_blob` for `goal`, `acceptance_criteria`, `decisions`, and `constraints`, portable `TaskRef`s, and an optional whole or chunked salted `session_trace_blob`), paged `FileChangePage`s (`kind = 15`, `<= 1,048,576` changed files and `<= 256 MiB` total CBOR across `1..64` pages), and an optional salted `description_blob`, while `SignedJobSettlement` (`kind = 8`, embedding `JobLeaseInputs` and supporting `TerminalKind = 3` `NeverStarted`), `SignedReceipt` (`kind = 9`, supporting whole or chunked `> 256 KiB` `log_blob_id`), `ScopeManifest` (`kind = 10`) + per-page `ScopeManifestPage` (`kind = 14`), **`CheckSpec` (`kind = 11`)**, **`EnvFingerprint` (`kind = 12`, referencing a salted redactable `DataPack` `expanded_env_blob`)**, **`PolicyConfig` (`kind = 13`, stored in-Tree at `.wvn/policy.cbor`, validated for equivalence with `.wvn/policy.toml`, and bound directly by `SignedApproval`, `CommitLanding`, and `ReleaseBundle`)**, and **`RetiredWidx` (`kind = 16`, raw binary `.widx` directories of retired packs)** are all indexed directly in `TreePack` `.widx` directories by their canonical **Digests**—preserving not just *that* a **Check** passed, but the exact command, environment, scope, policy, and receipts that authorized every landing and release.
3. **Pure-PQC (`A-PurePQC`), Universal `RotateKey`, CNSA-Compliant `Digest`s & Verifiable `DataPack` `RedactContent` (`PS-CORE-02..04`, `PS-WIRE-LOG-02`, `PS-WIRE-LOG-06`, `PS-MUT-GC-01`)**:
   - **Zero classical ECC in Ring 0**: keys use `KeyId` indirection over two independent NIST Level-5 post-quantum families—**`ML-DSA-87`** (FIPS 204 module-lattice, CNSA 2.0 default) and **`SLH-DSA-SHAKE-256s`** (FIPS 205 stateless hash-based `SHAKE256` hedge)—rotatable in place via `RotateKey` (`1..8` active keys) across **all four** key-bearing entities (`Principal`, `TokenIssuer`, `Runner`, and `WriterNode`), paired with `HashAlg`-tagged `Digest`s (`1 = Blake3_256` fast default; `2 = Sha384` and `3 = Sha512` FIPS 180-4 CNSA 2.0 hashes).
   - `GlobalAdmin`-quorum-signed **`RedactContent`** (`max(1, min(2, |live_global_admins|))`, strictly scoped to `DataPack` payload kinds `{3, 4, 5}`—`WholeBlob` source files, unlanded `.wvn/policy.cbor` drafts, `32`-byte `erase_salt`-prefixed `IntentRecord.prose_blob`, `description_blob`, `diagnostic_blob`, `EnvFingerprint.expanded_env_blob`, and whole or chunked `session_trace_blob` and `log_blob_id`, plus `FastCDCChunk` and `RawDict0`—while keeping landed `.wvn/policy.cbor` blobs and all `TreePack` structural and evidence kinds `{1, 2, 6..16}` intact and retaining compact `RetiredPackRef`s (`1..256`) + payload-free `TreePack` `RetiredWidx` (`kind = 16`) directories regardless of pack entry count up to `262,144`) rewrites affected **Packs** (`1..64`) without leaked secret/PII bytes, permanently blocks re-upload of redacted digests, durably replays `DeleteIntentRecord`s across restarts to purge pre-redaction `checkpoints/<L>.db.zst`, `cache/<repo_id>/` copies, and retired incarnations, and leaves `TreeId`s, `RevisionId`s, `IntentId`s, and `SignedJournalFrame` Merkle roots verifiable via salted tombstones (raw secrets/prose are forbidden inline inside `LogEntry` or `ModuleEvent.payload_cbor`, and external Git mirrors require downstream history purge).
4. **Repository-Level Read Privacy Boundary, Full-Ancestor Token Cascade & Native Git Wire Frontend (`PS-WIRE-TOK-01`, §7)**:
   - Each **Repository** is the read privacy boundary (`Read` bit grants zero-copy `WVNPACK1` access without intra-repo Merkle re-encoding, cold-verifiable `SignedTokenChain` (`[T_0 .. T_d]`, `ancestor_token_ids` `0..8`) proves monotone non-widening attenuation and cascades revocation across grandchildren without logging minted tokens, keyed-PRF `repo_grant_commitments` + `opened_path_rules` enforce per-repo agent `allow_write_paths`/`deny_write_paths` lanes with zero sibling-repo path disclosure, and co-framed per-Repository `CommitLanding` entries coordinate atomic cross-repo changes). In Ring 1, `wvnd` serves **Git Smart-HTTP v2** (`git clone` / `git push`) natively.

---

## 2. Two-Ring System Architecture

```mermaid
flowchart TB
    subgraph Clients["Agents, Operators & Standard Git Tooling"]
        CLI["wvn CLI & Slotless JSON RPC (PQC TLS 1.3)"]
        GIT["Standard Git Clients (git clone / git push)"]
        UI["Risk-Routed Review UI & Event Streams (P0 / P1 / P2)"]
    end

    subgraph Host["Ring 1 — wvn-host Daemon (Developer & Runner Machines)"]
        SLOT["wvn-slot: 0700 CoW Slots + FSEvents/fanotify + jwalk/BLAKE3"]
        BCACHE["wvn-buildcache: Remapped sccache + CoW Protected target/ Seeds"]
        RUN["wvn-runner: Sibling CoW Staging + systemd/Tart Sandboxes + PQC Signer"]
        HCAS["Shared 0700 Host NVMe CAS (Zero Direct Object-Store Access)"]
        SLOT --- HCAS
        BCACHE --- HCAS
        RUN --- HCAS
    end

    subgraph Server["wvnd Multi-Repository Server"]
        subgraph Ring0["Ring 0 — Permanent 2050 Core (wvn-core + Sans-IO wvn-kernel)"]
            LOGAPP["Fenced LogAppender (WriterNode PQC Sig + 10s Read Fence + Merkle Frames)"]
            VIEW["Disposable SQLite Read View (Parser-Free Pure Fold of journal/0..L)"]
            TRAIN["Parallel Narrow-Lane + Pipelined MergeTrain (Scope-Keyed Veto)"]
            DER["DerivedData Engine (TreeId, SegmentedChangelog, Fastlog, Blame, Search)"]
        end
        subgraph Ring1Svc["Ring 1 — Modular Protocol & Companion Services (Persisted via ModuleEvent)"]
            GITFE["wvn-git: Smart-HTTP v2 Frontend & Mirror Exporter"]
            COMP["wvn-task (Beads Codec) | wvn-vault (ML-KEM-1024/AES-256) | wvn-deploy"]
        end
    end

    subgraph Store["PackStore (S3 Primary / LocalPackStore Nibble FS)"]
        JRN["journal/0..N.cbor (SignedJournalFrames, Sole Durable Authority, RPO = 0)"]
        PACKS["packs/<repo>/{trees,data}/*.{wtpack,wdpack} (.widx kinds 1..16) + cache/"]
        CKPT["checkpoints/<L>.db.zst (Disposable < 2s Boot Snapshots) + Streamed Bundles"]
    end

    CLI <-->|"PQC gRPC + FetchFrames"| Server
    GIT <-->|"Git Smart-HTTP v2"| GITFE
    UI <-->|"Risk Stream + CLI"| Server
    Host <-->|"5-RPC Runner + FetchFrames + BuildCache Sync"| Server
    LOGAPP -->|"Conditional put_if_absent"| JRN
    Server <--> PACKS
    Server <--> CKPT
```

---

## 3. Ring 0 — Single-Log Authority, `WVNPACK1` Storage, Redaction & Streamed Portable Bundles

### 3.1 `PackStore` Contract, `WVNPACK1` (`.widx` Kinds `1..16`) & `1 MiB` FastCDC (`PS-WIRE-PACK-01..03`, `PS-WIRE-DEL-01`)

1. **`wvnd`-Only `PackStore` Boundary ([STORAGE.md](../formal/STORAGE.md), [DeleteFence.lean](../formal/specs/compaction/DeleteFence.lean), [LocalNames.lean](../formal/specs/packs/LocalNames.lean))**:
   - `PackStore` exposes `put_if_absent`, `read_range`, `head`, `delete`, and `list` over `S3PackStore` (`If-None-Match: "*"` + SHA-256/CRC64NVME) and standalone `LocalPackStore` (`a–p` nibble directories, temp write + `fsync`/`F_FULLFSYNC` + no-clobber link/rename + dir flush). Physical keys bind epoch-encoded `(writer_epoch, per_epoch_pack_seq)` `FixedUlid` incarnations (never retried on `5 min` `PUT` timeout and drained for `10 min` across handovers) so delayed writes or deletes never clobber active uploads.
2. **Complete `.widx`-Indexed `TreePack` & `DataPack` Framing ([PackFormat.lean](../formal/specs/packs/PackFormat.lean), [Dictionary.lean](../formal/specs/packs/Dictionary.lean), [Merkle.lean](../formal/specs/packs/Merkle.lean))**:
   - Every **Pack** caps compressed payload at `128 MiB` and `entry_count <= 262,144`, ending with a `(member_id, kind)`-verified `.widx` directory (`widx_digest` committed in `CatalogedPackMeta` at upload) and 64-byte `WVNPACK1` footer (`footer[10] = pack_hash_alg ∈ {1, 2, 3}`; `PS-WIRE-PACK-02`).
   - `TreePack` (`.wtpack`) indexes `Tree` (`1`), `ChunkManifest` (`2`), `RevisionHeader` (`6`), `IntentRecord` (`7`), `SignedJobSettlement` (`8`), `SignedReceipt` (`9`), `ScopeManifest` (`10`), **`CheckSpec` (`11`)**, **`EnvFingerprint` (`12`)**, **`PolicyConfig` (`13`)**, **`ScopeManifestPage` (`14`)**, **`FileChangePage` (`15`)**, and **`RetiredWidx` (`16`, raw binary `.widx` directory of a retired pack)** frames directly by their canonical **Digests**; `DataPack` (`.wdpack`) stores whole-**Blob** (`3`, `<= 256 KiB`), FastCDC chunk (`4`), and raw `depth = 0` 64 KiB zstd dictionary (`5`) frames (`PS-WIRE-PACK-01`, supporting all legal RFC 8878 explicit `Frame_Content_Size` `1/2/4`-byte widths).
   - Files `>= 262,145` B split via pinned two-level normalized FastCDC (`256 KiB` min / `1 MiB` normal / `4 MiB` max, `mask_s = 0x003f_d90f_0353_0000` `21` bits, `mask_l = 0x0007_d90f_0353_0000` `18` bits, `~1,092 KiB` empirical average; `PS-WIRE-PACK-03`, `PS-WIRE-VEC-01`).

### 3.2 `WriterNode`-Signed Merkle Frames, `10 s` Read-Lease Fence & Failover (`PS-WIRE-JF-01`, `PS-MUT-00`, `PS-MUT-LOG-01..02`, `PS-PROJ-01..02`)

- **`SignedJournalFrame` & Strict Intra-Frame Disjointness**: Every `JournalFrame` is signed by the active `WriterNode` PQC key (`writer_sig` over `"wvn-jframe-sig-v1\0" || header_cbor`), and `LogAppender` admits `1..64` entries into one frame only when `write_keys(e_i) ∩ (read_keys(e_j) ∪ write_keys(e_j)) == ∅` (`PS-MUT-00`), validating each entry's `.widx` closure against `pre_frame_active_packs ∪ entry.added_packs` (never a sibling entry's `added_packs`).
- **Bounded `< 10 s` Monotonic Read-Lease Fence & `< 2 s` Checkpoint Failover**: Active servers time `WRITER_READ_LEASE_MS = 10 s` on `CLOCK_BOOTTIME` / `mach_continuous_time()` from the **start** of each `PackStore::head("journal/<applied_log_len>.cbor")` check (`< 10 s` strict real monotonic stale-read bound on abrupt crash handover; `0` stale frames via inline `Freshness::ReadCut` / `min_seen_ordinal >= applied_log_len` tip confirmation and a `> 10.5 s` (`>= 10,501 ms`) continuous monotonic elapsed drain after `ClaimWriterEpoch` before confirming any security-narrowing mutation), and `ClaimWriterEpoch(prev_epoch + 1)` advances `journal_clock_ms` by `>= 10_000 ms` (`<= 1 h` autonomous / `<= 24 h` signed per frame, with `GlobalAdmin` `AdvanceClock` for `> 24 h` downtime recovery).

### 3.3 Volume-Gated `SeedPacks`, `RedactContent` & Multi-Decade Streamed Portable Bundles (`PS-WIRE-LOG-06`, `PS-WIRE-REL-01`, `PS-MUT-GC-01`, `PS-PROJ-04`, `PS-PROJ-08`)

- Demand-gated `SeedPacks` run only after `>= 100` **Landings** *and* `>= 64 MiB` new `L0` bytes; `> 24h` uncataloged staging orphans delete via pre-dispatch `DeleteIntentRecord`s only after re-confirming authoritative log tip ownership ([DeleteLedger.lean](../formal/specs/compaction/DeleteLedger.lean)).
- `wvn bundle export [--repo <id>]` and `wvn bundle verify --trust-genesis <digest>` stream unbounded `journal_len: PositiveSqlInt` length-prefixed `SignedJournalFrame`s in `O(1)` memory alongside `1..65,536` greedy column-ordered `<= 16 MiB` `BundleMetaPage`s (`0..65,536` rows/column, preflighted pre-append across `filter_repo = null` and every affected single-Repository filter via `InventoryPlan.allScopes`, with no `65,536`-frame ceiling; `PS-WIRE-VEC-02`) with zero cross-Repository disclosure.

---

## 4. Ring 0 — `Changes`, Mandatory `IntentRecord`, Algebraic `Conflicts` & `DerivedData`

1. **Bonsai `file_changes` & Mandatory `IntentRecord` (`PS-WIRE-LOG-03`, `PS-WIRE-TREE-01..02`, `PS-MUT-PUB-01`, [Evolog.lean](../formal/specs/changes/Evolog.lean), [BonsaiCommit.lean](../formal/specs/integration/BonsaiCommit.lean))**:
   - Submissions upload sorted Bonsai `file_changes` (`<= 256 MiB` total CBOR across `1..64` `FileChangePage`s, `CopyInfo`, `non_canonical_lfs`, format-tagged SHA-1/SHA-256 `GitOid`, per-occurrence `ConflictSide`; [ConflictOrigin.lean](../formal/specs/changes/ConflictOrigin.lean)), enforce Unicode 17.0.0 NFC & `simple_casefold_u17` uniqueness ([RepoPath.lean](../formal/specs/changes/RepoPath.lean), [Unicode17.lean](../formal/specs/changes/Unicode17.lean)), verify `ApplyFileChanges(base_tree, file_changes) == tree_id`, and commit `PublishRevision` (`RevisionHeader` `6` + mandatory `IntentRecord` `7` with `32`-byte `erase_salt`-prefixed `prose_blob`, `0..64` `parent_revisions`) with `RPO = 0`.
   - Concurrent head edits mark a **Change** `Divergent` until `wvn change reconcile` merges `expected_heads` ([Heads.tla](../formal/specs/changes/Heads.tla)).
2. **Pluggable `DerivedData` & 4-Language CST Merge (`PS-WIRE-DER-01`, [DerivedData.lean](../formal/specs/changes/DerivedData.lean), [MergeSearch.lean](../formal/specs/changes/MergeSearch.lean))**:
   - `wvnd` derives `TreeId`, clean-room `SegmentedChangelog` DAG indices, `SkeletonManifest`, `Fastlog`, `IntentRecord`-linked `Blame` (breaking multi-parent ties deterministically by lowest parent index in `[base_revision] ++ parent_revisions`), and roaring trigram/symbol search, while `wvn-syntax` auto-merges overlapping edits **off-log** during interactive reconciliation/restacking across disjoint JSON keys, TOML table keys, top-level Rust `fn`/`impl` + non-wildcard `use` lists, and named specifiers inside one existing ES/TS `import` statement.

---

## 5. Ring 0 — Content-Bound `Checks`, Paged `ScopeManifest` & `A-PurePQC` `Receipts`

1. **Compact Whole-Tree & Byte+Count Paged Narrow `ScopeManifest` (`100k+` Files) + `QualifyScope` (`PS-WIRE-CHK-02`, `PS-WIRE-LOG-04`, [ScopeInputs.lean](../formal/specs/checks/ScopeInputs.lean), [QualifiedLanding.lean](../formal/specs/landing/QualifiedLanding.lean))**:
   - Whole-tree checks (`is_whole_tree == true`) bind `[root_tree_id]` in `O(1)` bytes (`page_digests = [root_tree_id]`, zero `ScopeManifestPage` frames, avoiding multi-megabyte whole-tree page duplication), while `strict_inputs = true` ordered `scope_rules` (`!`, `*`, `**`) expand deterministically into `1..64` `ScopeManifestPage`s (`<= 65,536` items and `<= 24 MiB` CBOR/page under the `1,048,576` DAG-expanded file/directory and `256 MiB` inline-byte admission caps, recording only selected child members in `directory_listings` so out-of-scope edits never perturb `ScopeDigest`). Cross-**Tree** reuse under `HermeticSubtreeScope` requires a journaled `QualifyScope` proving passing narrow `strict_inputs`, passing `whole_tree` parity, and a `.widx`-indexed `strict_inputs` negative-control failure on a distinct `negative_fixture_tree != transition_tree` across matching `(platform, assurance)` runners.
2. **Sibling CoW Staging, `.widx`-Persisted `CheckSpec`/`EnvFingerprint` & 11-Condition `CheckSatisfied` (`PS-WIRE-CHK-01`, `PS-WIRE-CHK-03..04`, `PS-MUT-CHK-01`, `PS-PROJ-05`, [CheckDecision.lean](../formal/specs/checks/CheckDecision.lean), [RetractEpoch.lean](../formal/specs/checks/RetractEpoch.lean), [Recovery.lean](../formal/specs/checks/Recovery.lean))**:
   - Runners stage isolated siblings `run_dir/{work,base,driver,git-compat.git}` with `$WVN_RUN_DIR/*`-normalized `EnvFingerprint`s, verify `ML-DSA-87`/`SLH-DSA-SHAKE-256s` signatures off-lock (`<= 60 s` clock skew), index settlements, receipts, scopes, **`CheckSpec`s (`11`)**, and **`EnvFingerprint`s (`12`)** in `TreePack` `.widx`, and evaluate all 11 `CheckSatisfied` predicates on one stored `Receipt` (plus `upstream_binding` matching for `Required` cross-repo consumer checks).

---

## 6. Ring 0 — Cryptographic `SignedApproval`, Parallel/Pipelined `MergeTrain` & `Releases`

### 6.1 Cryptographic `SignedApproval`, `ProseGuard` & 3-Tier `Regenerators` (`PS-WIRE-POL-01`, `PS-MUT-LAND-01`, [ApprovalDecision.lean](../formal/specs/landing/ApprovalDecision.lean), [ProseGuard.lean](../formal/specs/landing/ProseGuard.lean), [Lockfile.lean](../formal/specs/landing/Lockfile.lean))

Every `ApproveRevision` and `LandedRevisionItem` embeds a branch-bound PQC-verified **`SignedApproval`** (`target_branch == branch`, withdrawable pre-landing via `ChangeLifecycle::WithdrawApprovals`, requiring delegated tokens to remain unexpired at landing or have been logged via `ApproveRevision` prior to expiry, and excluding author actors, threads, signing keys, and delegated token lineage across all non-`WriterAutonomous` **Revisions** on the **Change**, plus distinct `approver_sponsor` whenever `independent_sponsor_approval` holds, while recomputing `WriterAutonomous` `AutoRestack` merges over non-chunked files and `Regenerate` outputs against logged `Protected` `JobKind = 1` receipts and preserving parent `intent_id`/`description_blob`). An Approval covers candidate `R_cand` on `R_{i-1}` iff all merge inputs are unredacted at landing, zero non-`NeverStarted` unlinked `ExternalEffect` operations exist in `repo_id`, and one repeatable parser-free work-bounded Patience+`MyersBudget`+POSIX-`diff3` 3-way text-line merge (`<= 256 KiB` non-chunked non-NUL regular files, `O(N)` prefix/suffix + `O(U log U)` / `O(U)`-memory `bisect_left` latest-pile-top Patience anchors bounded by a shared `1,048,576`-line Patience anchor-scan allowance + shared `262,144`-unit metered Myers frontier/snake allowance failing closed on exhaustion) `T_projected = CleanAutoRestack3Way(R_approved.base_tree, R_approved.tree, R_{i-1}.tree)` has `diff(T_projected, R_cand.tree)` confined to `ProseGuard` `.md` docs (excluding case-insensitive agent instruction stems, nested test directories, and exact-length code fences) and/or `protected` **Tier 1** (`.sqlx/**`) / **Tier 2** (`Cargo.lock`/`bun.lock` 4-witness `lockfile_blob_id`-bound closed `LockfileGraph` union) `Regenerators` (`ReceiptPayload.artifacts` output match), with zero **Tier 3** `IrreversibleStateKey` paths.

```mermaid
stateDiagram-v2
    [*] --> Wip: ChangeLifecycle(CreateWip)
    Wip --> Ready: PublishRevision(file_changes, intent)
    Wip --> Abandoned: ChangeLifecycle(Abandon)
    Ready --> Divergent: concurrent PublishRevision creates |heads| > 1
    Divergent --> Ready: Reconcile(expected_heads = full head set)
    Ready --> Approved: single conflict-free head + branch-bound SignedApproval + ready_checks
    Approved --> Ready: ChangeLifecycle(WithdrawApprovals)
    Approved --> Queued: QueueTransition(Enqueue, qadm_id, co_land_group)
    Queued --> Approved: caller-only QueueTransition(Withdraw) (no cascade)
    Queued --> Ready: ChangeLifecycle(WithdrawApprovals)
    Queued --> Landed: Ring 1 MergeTrain scheduler + co-framed CommitLanding
    Queued --> NeedsRepair: single-entry QueueTransition(EvictToNeedsRepair)
    NeedsRepair --> Ready: agent re-synthesizes fix from IntentRecord
    Landed --> Reverted: solo Revert CommitLanding restoring retracted paths + Retract taint
```

### 6.2 Ring 0 `MergeTrain` Admission & Replaceable Ring 1 Scheduler (`PS-WIRE-LOG-05`, `PS-MUT-QUE-01`, `PS-PROJ-06`, [PrefixSearch.lean](../formal/specs/landing/PrefixSearch.lean), [LiveAttempt.lean](../formal/specs/landing/LiveAttempt.lean), [QueueDependencies.lean](../formal/specs/landing/QueueDependencies.lean))

- **The 2045 Scheduler-Replacement Boundary**: **Approval** and permission to proceed through the **Merge train** are distinct durable decisions. **Ring 0** permanently owns `MergeTrain` admission (`Enqueue`, enforcing at most one active `QueueEntry` per `(repo_id, change_id)` across the Repository with `ERR_CHANGE_ALREADY_QUEUED`, recording caller `enqueued_by` credentials checked live for revocation and `QueueManage` role at autonomous landing, and permitting `WriterAutonomous` `auto_enqueue` solely on non-withdrawn/non-evicted, non-`NeedsRepair`, non-paired/non-dependent Changes with landed bases), caller-only revocation of that admission (`Withdraw`—never `WriterAutonomous`, leaving `SignedApproval` valid while blocking both `WriterAutonomous` `CommitLanding` and `auto_enqueue` re-entry until explicit caller re-enqueue or new `PublishRevision`, while Changes last queued with a declared `depends_on_change` or in a `CoLandGroupSpec` always require explicit caller unconstrained solo re-enqueue even after fixes), Approval/Policy/Check satisfaction, exact cryptographic hash-agile atomic co-landing commitments (`CoLandGroupSpec` with salted per-member `group_commit`), live surviving dependency ordering (`depends_on_change`), single-entry evidence-backed `NeedsRepair` transitions (`EvictToNeedsRepair`), and atomic ordered `CommitLanding`. **Ring 1** owns the replaceable scheduler: queue prioritization and fairness, parallel narrow-lane selection and speculative pipelining, window sizing, retry scheduling, and derived blocked status. Because every `QueueTransition` is **100% repository-local and single-entry with zero physical cascading across dependents or foreign repositories**, revoking one member simply makes dependents or partners ineligible at `CommitLanding`—allowing the entire scheduler to be replaced in 2045 without changing which historical landings were legal.

- **Scope-Qualified Parallel Narrow Lanes + Speculative Pipelining**: Concurrent parallel lanes `W_a ∥ W_b` run whenever neither modifies `.wvn/policy.cbor`, `ΔPaths(W_a) ∩ ΔPaths(W_b) == ∅`, and **symmetrically in both directions every `landing_check` overlapping prospective `ΔPaths(W_a)` (or lacking `strict_inputs && IsScopeQualified`, including whole-tree checks) is `IsScopeQualified` with `∀ q ∈ ΔPaths(W_b), ¬SelectsPath(chk.scope_rules, q)`** (`~49%` of individual pairs); windows requiring whole-tree or shared-crate checks pipeline speculatively on one lane.
- **All-Eligible-Receipt Veto & Single-Entry `EvictToNeedsRepair`**: Discrete-IVT bisection isolates `C_{lo+1}` (`lo == 0` re-verifies `T_0 = main`). Failure periods match on `(qadm_id, check_id, check_spec_digest, cand_scope_digest, base_scope_digest)` for merged `T_cand = main' ⊕ C`, any live 11-condition `CheckSatisfied` `Receipt` on `T_cand` vetoes eviction, and `1 + flake_retries` logged deterministic failures commit a single-entry `QueueTransition::EvictToNeedsRepair` entry.

### 6.3 `BootstrapPolicy`/`PolicyCut`, Zero-Leak Co-Framed Multi-Repo `CommitLanding` & Explicit `Releases` (`PS-WIRE-TOK-02`, `PS-WIRE-POL-02`, `PS-WIRE-REL-01`, `PS-MUT-LAND-01`, `PS-MUT-REL-01`, `PS-PROJ-03`, `PS-PROJ-07`)

- **First-Landing `BootstrapPolicy`, Authoritative `.wvn/policy.toml` (Strict TOML 1.0.0) + `.wvn/policy.cbor` `PolicyConfig`, Primary-Branch Protection (`SetPrimaryBranch`), Default-Deny `PolicyCut` & Self-Verifying `PolicyOverride` ([PolicyDecision.lean](../formal/specs/landing/PolicyDecision.lean))**: Trees without `.wvn/policy.cbor` evaluate under `BootstrapPolicy` (`GlobalAdmin` owner); the closed strict-TOML-1.0.0 `.wvn/policy.toml` schema (requiring explicit `[checks.<id>]` declarations with `approved_env_fingerprints` and `check_spec_digest` or `command`, and verifying all omitted CheckSpec defaults against pack closure active at that ordinal) compiles deterministically into in-Tree `.wvn/policy.cbor` (`11`-field `PolicyConfig`, `.widx`-indexed as `kind = 13` so `SignedApproval` covers both while comment-only `.wvn/policy.toml` edits leave `.wvn/policy.cbor` unchanged without triggering a `PolicyCut`); cutting a new **Branch** enforces the Repository's primary branch (`repo_primary_branch`, defaulting to the first landed Branch and movable to any landed Branch by a `GlobalAdmin` via `SetAccessGrant::SetPrimaryBranch`) policy naming that Branch and requires the new branch's `PolicyConfig` to carry those protections forward (`policy_owners ⊆`, `min_break_glass_owners >=`); non-monotone policy diffs require `R_0.policy.policy_owners` `SignedApproval`; break-glass waivers (`waived_checks` and qualified `waived_consumers`) embed self-verifying `[SignedRootOperatorCommand]` envelopes.
- **Co-Framed Per-Repository Multi-Repo `CommitLanding` & Explicit `ReleaseLifecycle` ([Release.lean](../formal/specs/releases/Release.lean), [SearchDecision.lean](../formal/specs/releases/SearchDecision.lean), [Sponsor.lean](../formal/specs/access/Sponsor.lean))**: Atomic cross-Repository landings (`1..16` repositories, e.g., `web` + `acme`, verifying exact cryptographic `CoLandGroupSpec.group_commit` membership across all `expected_repos` partners with zero cross-repo cascade withdrawals) write **one per-Repository `CommitLanding` (`scope_repo = Some(repo_id)`) entry per Repository inside the same atomic `SignedJournalFrame`** sharing `landing_group_id` (delivering `upstream_candidate` + `bind_nonce` on `LeaseCheckJob` so downstream runners verify `UpstreamBindCommit` before signing while logging zero upstream bytes in downstream bundles, paired with `co_landed_consumers` for `R_k.policy.consumers`)—committing all-or-nothing in one `put_if_absent` while stubbing cleanly in single-Repository `PortableBundle`s; `PublishRelease` (verifying caller `provenance` over any non-retracted landed `Revision` on `branch`) and `PromoteOrFailRelease` record release closures and promotions explicitly alongside determinate-only `auto_revert` two-level `wvn bisect`.

---

## 7. Ring 1 — Native Git Smart-HTTP v2 Frontend & Mirror Bridge (`wvn-git`, `G01`)

`wvnd` serves **Git Smart-HTTP v2** (`git-upload-pack` & `git-receive-pack`) directly from `DerivedData::GitProjection` (negotiating hybrid PQC TLS 1.3 when supported and permitting standard TLS 1.3 for stock OS `git` clients unless `strict_cnsa2_tls = true`):
- **`git clone` & `git push -> Change`**: `git clone https://wvnd/<repo>.git` streams Git packfiles synthesized from landed **Revisions**; `git push origin HEAD:refs/for/main` ingests commits into native Bonsai **Changes** (synthesizing a canonical `IntentRecord` from the Git commit message) entering **Merge train**.
- **Canonical Git Commits & Trees**: Preserves byte-exact `GitOid` (`SHA-1` `20` B or `SHA-256` `32` B) round-trips for canonical **Git commits**† (`0..64` ordered parents; `> 64` rejected with `NON_CANONICAL_GIT_COMMIT`) and canonical **Git trees**† satisfying Unicode 17.0.0 NFC, `simple_casefold_u17` uniqueness, and modes `{100644, 100755, 120000, 040000, 160000}` (`> 50 MiB` blobs require `export = "lfs" | "skip"`).

---

## 8. Ring 1 — `wvn-host`: Path-Remapped Build Cache + CoW `target/` Seeds, `Slots` & `wvn-runner` (`V02, D01, D02`)

1. **Two-Tier Remapped Build Cache + CoW `Protected` `target/` Seeds (`wvn-buildcache`)**:
   - Because `sccache` misses across directories unless paths match and cannot cache linked Rust `--test` binaries or `proc-macro` dylibs, `wvn-host` combines two mechanisms over its `0700` NVMe CAS (`<= 9` range reads per **Pack** per epoch; [Windows.lean](../formal/specs/delivery/Windows.lean), [CacheEpoch.lean](../formal/specs/delivery/CacheEpoch.lean)):
     - **Path-remapped library cache**: Injects `CARGO_BUILD_RUSTFLAGS="--remap-path-prefix=<workdir>=/wvn-src"` and `SCCACHE_BASEDIRS` into all **Slots** and `wvn-runner` sandboxes, separating a `protected`-populated **`trusted` tier** (synced via `wvnd` `cache/<repo_id>/` packs and read by all Runners + Slots) from a workstation-only **`slot-local` tier** (never read by `protected` Runners).
     - **CoW `protected` `target/` seed trees**: Periodically snapshots clean `protected` `main` `target/` trees onto `wvn-host` and clones them via `clonefile(2)` / `FICLONE` into fresh **Slots** and runner sandboxes—eliminating both `100+ GiB` duplicated worktree builds and cold test-binary link passes without cache poisoning.
2. **CoW `Slots`, Writer Fence & Open 5-RPC `wvn-runner` ([SlotHandoff.lean](../formal/specs/access/SlotHandoff.lean), [Watch.lean](../formal/specs/access/Watch.lean))**:
   - `0700` CoW **Slots** use `FSEvents`/`fanotify` strictly for read-only `status`/`diff` hints, run full `jwalk`+BLAKE3 on `checkpoint`/`submit`, enforce OS writer-termination fences + live-BLAKE3 resets across leases, and pair with `wvn-runner`'s CPU/RAM admission meter, `systemd`/Tart sandboxes, and Aho-Corasick output redactor.

---

## 9. Ring 1 — Risk-Routed Human Attention & Review Surface

Shipped in M2 alongside live supervisor event streams, `wvnd` classifies every **Change** into three review tiers:
- **`P0 — Mandatory Human Owner`**: Non-monotone `.wvn/policy.cbor` edits, `IrreversibleStateKey` migrations/contracts/schemas, `RedactContent`, `PolicyOverride`, and security globs.
- **`P1 — Lead / Domain Review`**: Cross-Repository atomic **Changes**, new external lockfile dependencies, and public API signature diffs.
- **`P2 — Autonomous Fast-Track`**: Hermetic internal edits + additive tests with a complete `IntentRecord` and passing `protected` **Checks**.

---

## 10. Ring 1 — Companion `Tasks` (`wvn-task`), Pure-PQC `Vault` (`wvn-vault`) & `Deployments` (`wvn-deploy`)

All three modules persist their durable records through Ring 0's single log via **`LogEntry::ModuleEvent` (`tag = 21`)** (`RPO = 0`, `< 2 s` checkpoint failover, single-repo Merkle bundle filtering, and zero split-brain storage):
1. **`wvn-task` (`T01`, `sys.task`)**: Causal **Task** & **Claim** coordination over Ring 0 `TaskRef`s + public **Beads**† `.beads/issues.jsonl`† and Format-1 `refs/beads/journal`† codecs.
2. **`wvn-vault` (`K01`, `sys.vault`)**: Envelope-encrypted **Secret** envelopes (`AES-256-GCM` DEKs + KMS/host `AES-256` KEK + **`ML-KEM-1024` + `HKDF-SHA384`** client-to-vault sealing, `aws-sm://`/`op://`/OIDC bridges, and throwaway Tart `SigningKeychain` injection; encrypted ciphertexts live in `DataPack`s so `RedactContent` can erase retired versions).
3. **`wvn-deploy` (`E01, E02`, `sys.deploy`)**: Topology-typed **Environments** (`single_active`, `multi_active_track`, `append_only`) and `external_op_id`-fenced **Deployments** promoting `Verified` Ring 0 **Releases** and recording Ring 0 `IrreversibleStateKey`s.

---

## 11. Rust Crate Layout, Ring-0-Gated Formal Refinement & Milestones

### 11.1 Workspace Layout Around `#![forbid(unsafe_code)]` Sans-IO `wvn-kernel`

```text
crates/
├── Ring 0 — Permanent 2050 Core (Held Until Stage 1: check.py --require-spec-complete == 0)
│   ├── wvn-core          # Canonical CBOR, HashAlg Digest, A-PurePQC KeyId/MlDsa87/SlhDsa, Tree, RevisionHeader, IntentRecord, PolicyConfig
│   ├── wvn-kernel        # #![forbid(unsafe_code)] Sans-IO parser-free single-log fold, SignedJournalFrame LogAppender, ParallelMergeTrain, CheckSatisfied
│   ├── wvn-cas           # Incarnation PackStore (S3/Local a-p nibbles), WVNPACK1/.widx (kinds 1..16), 1 MiB FastCDC & streamed WVNBNDL1 verify
│   ├── wvn-dag           # Clean-room SegmentedChangelog DAG & DerivedData (SkeletonManifest, Fastlog, Intent/TaskRef-linked Blame, Search)
│   └── wvn-syntax        # Off-log 4-language order-safe tree-sitter CST merger, ProseGuard classifier, include_str! & public-API scanner
└── Ring 1 — Replaceable Protocol & Tooling Modules (Persisted via ModuleEvent, Verified Per Module in Stage 2)
    ├── wvn-server        # `wvnd` server (PQC TLS 1.3, 10s read-lease fence, disposable SQLite fold, risk router, OTel/JSONL metrics)
    ├── wvn-git           # Native Git Smart-HTTP v2 frontend (git clone / git push -> Change) & fast-forward/LFS mirror exporter
    ├── wvn-host          # Unified host daemon: `wvn-slot` (0700 CoW Slots) + `wvn-buildcache` (remapped sccache + CoW seeds) + `wvn-runner`
    ├── wvn-task          # Built-in Task & Claim module (`sys.task`) + Beads (.beads/issues.jsonl) & Format-1 compatibility codecs
    ├── wvn-vault         # ML-KEM-1024 + AES-256-GCM Secret vault (`sys.vault`), KMS/OIDC bridges & Aho-Corasick output redactor
    ├── wvn-deploy        # Topology-typed Environments & external_op_id-fenced Deployment orchestrator (`sys.deploy`) over Ring 0 Releases
    ├── wvn-cli           # `wvn` CLI (`slot`, `change`, `bundle`, `review`, `bisect`, `release`, `task`, `secret`, `deploy`, `hook`; zero S3 deps)
    └── wvn-sim           # Hermetic Deterministic Simulation Testing (DST), Bolero/Kani/Shuttle test suites & TraceSpec NDJSON replay
```

### 11.2 Two-Stage Formal Readiness & Four-Layer Rust Conformance (`PS-CORE-01`, `PS-PROJ-00..08`)

1. **Stage 1 — Ring 0 Pre-Code Specification Closure (`python3 formal/check.py --require-spec-complete`)**:
   - Verifies `0 Conflict` and `21/21 Spec = Closed` across the **Ring 0 Permanent Core** in [COVERAGE.md](../formal/COVERAGE.md)—modeling `WriterNode`-signed writer-epoch handover + `<= 10 s` read-lease fencing, zero-leak per-entry Merkle bundle filtering across multi-repo landings and shared runners, full-ancestor token revocation, scope-qualified parallel lane progress, `RedactContent` closure survival, and OpenSSL-verified PQC non-repudiation across Lean 4, TLA+/TLC, SQLite pure-fold checks, and `wvn-spec-oracle`.
2. **Stage 2 — Continuous Rust Conformance (`python3 formal/check.py --require-complete`)**:
   - *Layer A*: `#![forbid(unsafe_code)]` Sans-IO `wvn-kernel` machines + type-state tokens (`BoundedSqlInt`, `VerifiedPackUpload`, `OffLockToken`, `SecretBytes`).
   - *Layer B*: `Bolero` differential fuzzing against compiled Lean `wvn-spec-oracle`.
   - *Layer C*: `Kani` symbolic MIR bounds proofs on `.widx`, 64-B `WVNPACK1` footers, `1 MiB` FastCDC, and `BoundedSqlInt`, plus `Shuttle` schedule checks.
   - *Layer D*: Bidirectional `formal/traces/corpus.json` replay and `10,000`-seed `wvn-sim` crash/failover/redaction campaigns validated via `PS-PROJ-00..08` `TraceSpec`.

### 11.3 Phased Implementation Roadmap

| Milestone | Scope | Qualification Criteria |
|---|---|---|
| **M1 — Ring 0 Core, Single-Log `wvnd` & Offline 2050 `wvn bundle verify`** | `wvn-core`, `wvn-kernel`, `wvn-cas`, `wvn-sim`: `WriterNode`-signed Merkle `SignedJournalFrame` log (`ClaimWriterEpoch`, `< 10 s` continuous read fence, `RPO = 0`), parser-free disposable SQLite fold + `< 2 s` `PublishCheckpoint` failover, `A-PurePQC` (`ML-DSA-87` + `SLH-DSA-SHAKE-256s`, universal `RotateKey`, `CallerAuth`, `RoleId` `0..5` matrix, `ancestor_token_ids` + keyed-PRF `repo_grant_commitments`), `HashAlg` `Digest` (`Blake3_256`/`Sha384`/`Sha512`), `WVNPACK1` (`kinds 1..16`, `RetiredPackRef` + `RetiredWidx`) / `1 MiB` FastCDC, mandatory `IntentRecord` (`erase_salt`-prefixed `prose_blob`), `{3, 4, 5}` `DataPack` `RedactContent`, and streamed `WVNBNDL1` `wvn bundle export / verify`. | Stage 1 `--require-spec-complete` `exit 0`; `Bolero` ↔ `wvn-spec-oracle` parity; single-repo Merkle-filtered `WVNBNDL1` `PortableBundle` passes standalone `wvn bundle verify` in all directions with zero sibling-repo or redacted bytes and rejects raw-store forged frames and revoked-key approvals. |
| **M2 — Native Git Smart-HTTP v2, `wvn-host` `Slots`, Build Cache & Risk Review** | `wvn-git` (`git clone` / `git push -> Change` + mirror export), `wvn-host` (`0700` CoW `Slots`, writer fence, live-BLAKE3 reset, **path-remapped `wvn-buildcache` + CoW `protected` `target/` seeds**), slotless CLI, and `P0/P1/P2` risk-routed human review UI. | Stock macOS/Linux `git clone`/`git push` round-trips cleanly; 20 concurrent Rust builds hit remapped `trusted` `wvn-buildcache` + CoW `target/` seeds across distinct Slot directories without poisoning `protected` caches. |
| **M3 — `wvn-runner`, Paged `ScopeManifest`, Parallel/Pipelined `MergeTrain` & Multi-Repo Landing** | Open 5-RPC `wvn-runner`, compact whole-tree `ScopeManifest` (`kind = 10`) + paged narrow `ScopeManifestPage` (`kind = 14`, `100k+` files) + `QualifyScope`, off-log 4-language CST merge + repeatable 3-way line-merge `SignedApproval` carry-forward + `ProseGuard` + Tier 1/2 `Regenerators`, **scope-qualified parallel narrow-lane + pipelined `MergeTrain`** (scope-digest-keyed veto + explicit `EvictToNeedsRepair`), and co-framed per-Repository multi-Repo `CommitLanding` (`upstream_binding` + `co_landed_consumers`). | `28+` landings/hr sustained under `29`-min Rust suite; advancing sibling lanes never livelock a failing `QueueTarget`; co-framed 2-repo `web` + `acme` landing commits/aborts indivisibly with zero cross-repo bundle leak. |
| **M4 — `DerivedData` (`Blame`/`Fastlog`/`Search`), Two-Level `wvn bisect` & `wvn-task`** | `wvn-dag` (`SegmentedChangelog`, `Fastlog`, `IntentRecord`-linked `wvn blame`, `< 10 ms` roaring trigram/symbol search), determinate two-level `wvn bisect`, and companion `wvn-task` (`ModuleEvent` `sys.task` + `Beads`† `.beads/issues.jsonl`† codecs). | `< 10 ms` search and `IntentRecord`-linked `blame` on `100k`-file repo; `wvn bisect` withholds `auto_revert` on `AmbiguousCulpritRange`. |
| **M5 — Immutable `Releases`, Pure-PQC `wvn-vault` & `wvn-deploy`** | Ring 0 `PublishRelease` + explicit `PromoteOrFailRelease`, companion `wvn-vault` (`sys.vault` `ML-KEM-1024` + `AES-256-GCM`, throwaway Tart `SigningKeychain`, Aho-Corasick redactor), and `wvn-deploy` (`sys.deploy` environments + Ring 0 `IrreversibleStateKey`). | Full `python3 formal/check.py --require-complete` `exit 0` across active modules; post-release single-repo `PortableBundle` verifies offline end-to-end. |
