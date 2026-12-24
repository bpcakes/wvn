# wvn

`wvn` (*woven*) is a two-ring design for centralized, multi-repository source management, content-bound verification, and autonomous swarm delivery—separating a timeless, offline-verifiable **Ring 0 Permanent Core** from replaceable **Ring 1 Protocol & Tooling Modules**. This glossary gives each concept one canonical name across native prose, wire schemas, policy, and CLI commands.

A dagger (†) marks terminology owned by Git, Format-1 `refs/beads/journal`†, Beads†, or a formal model. Preserve literal identifiers at those boundaries. Use the names below in native `wvn` prose. A type ending in `Id` identifies the corresponding entity. For example, a `RevisionId` identifies a **Revision** whose fields include `base_revision`.

## Language

### Ring 0 Core — Repositories, changes, intent and trees

**Repository** (`RepoId`, `--repo`):
One named codebase hosted on a `wvnd` instance, owning its **Branches**, **Changes**, **Checks**, `.wvn/policy.toml`, and per-Repository content-addressed **Packs** inside the server's **Pack store**. Each Repository is also the read-visibility boundary: holding `Read` permission on a Repository grants visibility over its complete **Trees**, while sensitive subsystems requiring distinct read audiences live in separate Repositories coordinated via atomic multi-Repository **Landing**.
_Avoid_: Project, workspace

**Branch**:
A named mutable pointer (such as `main` or `release/2026.12`) inside a **Repository** referencing one landed **Revision** as its tip and governed by branch landing policy.
_Avoid_: Trunk (informal prose only), ref (reserve for Git refs†)

**Change** (`ChangeId`, `chg_<uuidv7>`, `wvn change`):
One logical unit of work whose `ChangeId` remains stable through checkpoints, restacks, regeneration, **Reconcile**, and **Landing** (optionally coordinated across Repositories via `landing_group_id` for atomic cross-Repository updates). Multiple concurrent head **Revisions** make the Change **Divergent**.
_Avoid_: Pull request / PR (reserve for GitHub mirror PRs†), patch (reserve for `wvn change patch` diff payloads), stream (informal swarm prose only), CL

**Revision** (`RevisionId`, `FileChangeSet`, `FileChangePage`, `FileChange`, `CopyInfo`):
An immutable snapshot in a **Change**’s **Evolog** recorded in `TreePack` (`kind = 6` `RevisionHeader`) that binds `(repo_id, change_id, base_revision, parent_revisions, file_changes, tree_id, intent_id, is_batch_tip, origin, description_blob, provenance, created_at_ms)`. Clients submit sorted Bonsai-style `file_changes` deltas (inline or paged across `1..64` `kind = 15` `FileChangePage`s up to `1,048,576` paths and `<= 256 MiB` total encoded CBOR bytes satisfying `ApplyFileChanges(base_tree, file_changes) == tree_id`, including explicit `CopyInfo { from_rev, from_path }` rename/copy provenance, `non_canonical_lfs`, format-tagged submodules, and per-occurrence **Conflicts**), an optional 256-bit-salted redactable `description_blob` (`SaltedTextBlob`, `WholeBlob` `kind = 3`), and a mandatory **Intent record** (`intent_id`) against `base_revision`; `wvnd` eagerly derives `tree_id`, while `parent_revisions` records `0..64` ordered predecessors in the **Evolog**.
_Avoid_: Commit (reserve **Git commit**† strictly for `GitCommitOid` objects and SQLite transaction commits), version

**Intent record** (`IntentRecord`, `IntentProse`, `IntentId`, `kind = 7` in `TreePack`):
A mandatory, immutable, content-addressed reasoning record attached to every **Revision** (`intent_id: Digest`) referencing a 256-bit-salted redactable `DataPack` `WholeBlob` (`prose_blob`, `kind = 3`, encoding `[1, erase_salt, goal, acceptance_criteria, decisions, constraints]` so erased text resists offline dictionary guessing), portable `task_refs` (`TaskRef = (system, external_id)`), and an optional salted redactable `session_trace_blob` **Digest** (resolving either to a `<= 256 KiB` `DataPack` `WholeBlob` `kind = 3` or a `>= 262,145`-B `TreePack` `ChunkManifest` `kind = 2` over `DataPack` `FastCDCChunk` `kind = 4` frames encoding `SaltedBytesBlob`; Ring 1 `wvn-git` synthesizes a canonical `IntentRecord` from Git commit messages when ingesting `git push` commits). Storing intent alongside code allows a fresh **Agent** to re-synthesize a failed **Change** on a new base and preserves *why* every line exists for decades while keeping prose and large session traces redactable under `DataPack` erasure.
_Avoid_: Commit message sidecar, Git note†

**Evolog**:
The append-only history of **Revisions** belonging to one **Change**, including the parent relationships that record divergence and **Reconcile**. Each **Revision** has a `RevisionOrigin` such as `Checkpoint`, `Submit`, `Patch`, `AutoRestack`, `HeadReconcile`, `Regenerate`, or `Revert`.
_Avoid_: Reflog†, commit history, snapshot log

**Divergent**:
The state of a **Change** whose `heads` set contains two or more concurrent **Revisions** (`|heads| > 1`), blocking approval and queueing until **Reconcile** produces a single unified head.
_Avoid_: Split-brain, conflicted change (reserve **Conflict** for tree-level merge conflicts)

**Reconcile** (`wvn change reconcile`, `RevisionOrigin::HeadReconcile`):
The operation that resolves a **Divergent** **Change** by comparing its full set of head **Revisions** with `expected_heads` and recording one merged successor **Revision**.
_Avoid_: Using "reconcile" for derived-file generation (use **Regenerator**) or `Uncertain` runner lookup (use **Job recovery**)

**Tree** (`TreeId`):
An immutable Merkle directory node mapping sorted Unicode 17.0.0 NFC entry names to `File`, `Symlink`, `Directory`, format-tagged `GitSubmodule`, or algebraic `Conflict` entries, with rolled-up `has_conflicts` and `has_submodules` flags.
_Avoid_: Manifest (reserve for `ChunkManifest`, `ScopeManifest`, and `PortableBundleManifest`), snapshot (alone)

**Conflict** (`TreeEntry::Conflict`, `ConflictSide`):
A first-class algebraic entry stored inside a **Tree** when line or order-safe `tree-sitter` merging cannot automatically combine concurrent edits, preserving each positive side's `(ConflictTerm, ConflictOrigin)` provenance with multiplicity. A Tree with `has_conflicts == true` can be stored, synced, and inspected (`wvn change conflicts`), never approved or landed.
_Avoid_: Conflict markers (text markers exist only when materialized into a **Slot** for editing)

**Blob** (`BlobId`):
Immutable file bytes identified by a self-describing algorithm-tagged **Digest**. A Blob up to 256 KiB is stored whole as an independent `WVNPACK1` frame (`flags = 0x00` raw uncompressed for `<= 64` B or incompressible payloads, or `0x01`/`0x03` single-frame RFC 8878 zstd with explicit `Frame_Content_Size`, optionally using a raw `depth = 0`, dictionary-free per-**Repository** 64 KiB zstd dictionary Blob), while a larger Blob (`>= 262,145` B) is represented by a `ChunkManifest` over pinned two-level normalized FastCDC chunks (`256 KiB` min, `~1 MiB` avg, `4 MiB` max).
_Avoid_: Object (reserve for S3 objects† in a **Pack store**; use Blob when referring to file bytes)

**Digest & PQC key** (`Digest`, `HashAlg`, `VerifyingKey`, `KeyId`, `SigAlg`, `RotateKey`):
Every hash, public key, and signature in `wvn` carries an explicit algorithm discriminant for multi-decade cryptographic migration with zero classical elliptic-curve cryptography (`A-PurePQC`): `Digest = [hash_alg, bytes]` (`1 = Blake3_256` fast 32-B default; `2 = Sha384` and `3 = Sha512` FIPS 180-4 CNSA 2.0 hashes), while enrolled keys bind `KeyId = Digest(hash_alg, "wvn-pubkey-v1\0" || cbor(VerifyingKey))` over two independent NIST Level-5 post-quantum signature families—`1 = MlDsa87` (FIPS 204 module-lattice, CNSA 2.0 default) and `2 = SlhDsaShake256s` (FIPS 205 stateless hash-based `SHAKE256` hedge). All four key-bearing entities (`Principal`, `TokenIssuer`, `Runner`, and `WriterNode`) can rotate keys and algorithms in place via `RotateKey` (`1..8` active keys) without changing their stable entity IDs.
_Avoid_: Raw untagged 32-byte/64-byte Ed25519 fields

**Content redaction** (`RedactContent`, `RetiredPackRef`, `RetiredWidx`, `ContentRedacted`):
The journaled, `GlobalAdmin`-quorum-signed (`max(1, min(2, |live_global_admins|))`) erasure of one or more leaked secret or personal-data `DataPack` payload **Digests** (`target_member_ids` strictly restricted to `DataPack` kinds `{3, 4, 5}`—`WholeBlob` source files, unlanded `.wvn/policy.cbor` drafts, `IntentRecord.prose_blob`, `description_blob`, `diagnostic_blob`, `EnvFingerprint.expanded_env_blob` (`SaltedEnvMap`), whole or chunked `session_trace_blob` and `log_blob_id` payloads, and Ring 1 `ModuleEvent` prose/ciphertext blobs, plus `FastCDCChunk` and `RawDict0`—while keeping landed `.wvn/policy.cbor` blobs and all `TreePack` structural and cryptographic evidence kinds `{1, 2, 6..16}` intact): `wvnd` persists each retired pack's upload-authenticated `.widx` directory (`retired_refs: 1..256`, `replacement_packs: 1..64`) as a payload-free `TreePack` `RetiredWidx` (`kind = 16`) frame referenced by compact `RetiredPackRef` (`widx_digest`), rewrites affected **Packs** omitting the target payload bytes while preserving surviving `(member_id, kind)` pairs and `RawDict0` dictionaries, permanently rejects re-upload or subsequent landing of redacted digests (`ERR_REDACTED_CONTENT_REINTRODUCED`), durably replays `DeleteIntentRecord`s across restarts to purge pre-redaction `checkpoints/<L>.db.zst`, `cache/<repo_id>/` copies, and retired incarnations, increments `repo_taint_epoch`, and leaves a permanent attested `ContentRedacted` tombstone.
_Avoid_: `git filter-repo`† history rewriting

**Derived data** (`DerivedData`, `SkeletonManifest`, `Fastlog`, `Blame`, `SegmentedChangelog`):
Deterministic, server-computed views derived recursively from **Revisions** and their parents—comprising eager `MerkleTree` (`TreeId`) and clean-room MIT/Apache-2.0 `SegmentedChangelog` DAG indexes (`merge-base`, revsets, `wvn bisect`), plus incremental `SkeletonManifest` (path-only trees), `Fastlog` (`wvn log <path>`), **Intent**- and `TaskRef`-linked `Blame` (`wvn blame`), `TrigramSearch`, `SymbolIndex`, and `GitProjection`.
_Avoid_: Sidecar cache, ad-hoc index

**Taint** (`taint_gen`, `repo_taint_epoch`, `scope_taint_generations`):
A monotonic per-`(RepoId, ScopeDigest)` revocation sum (`repo_taint_epoch + scope_taint_gen`) incremented by `wvn revert <ChangeId>` (across inclusive `LandedRange` tips) or `RedactContent`, committed atomically inside the **Authority journal** before acknowledgement. Authenticated inside **Runner**-signed `ReceiptPayload.taint_gen`, it blocks pre-revert and pre-redaction **Receipts** across **Trees** while allowing fresh reruns at the current generation.
_Avoid_: Blacklist, poison, invalidation

---

### Ring 0 Core — Single-log authority, packs, checkpoints and bundles

**Pack store** (`PackStore`, `S3PackStore`, `LocalPackStore`):
The server-internal durable backend storing per-**Repository** sealed **Packs**, the single ordered **Authority journal** (`journal/<ordinal_u64>.cbor`), disposable SQLite **Checkpoint snapshots** (`checkpoints/<ordinal_u64>.db.zst`), and pre-dispatch delete records (`authority/deletes/`) behind `wvnd`'s byte-budgeted local NVMe cache (`put_if_absent`, `read_range`, `head`, `delete`, `list`). Native clients (`wvn`, `wvn-host`) talk exclusively to `wvnd` over PQC TLS 1.3 (`ML-KEM-1024` or hybrid PQC key establishment; standard TLS 1.3 fallback is permitted only on Ring 1 `/git/` Smart-HTTP for stock OS `git` clients unless `strict_cnsa2_tls = true`) and never access the Pack store directly.
_Avoid_: Blob store, bucket (alone)

**Pack** (`Pack`, `TreePack` `.wtpack`, `DataPack` `.wdpack`, `pack_segments`):
A per-**Repository**, self-describing immutable container (`<= 128 MiB` compressed payload, `entry_count <= 262,144`) addressed physically by `packs/<repo_id>/{trees,data}/<pack_blake3_hex>-<incarnation_ulid>.{wtpack,wdpack}` (mapped bijectively via lowercase `a–p` nibble pairs on `LocalPackStore`; `PS-WIRE-DEL-01`) and cataloged at upload with both `pack_digest` and `widx_digest` (`"wvn-widx-v1\0"`). A `TreePack` indexes `Tree` (`1`), `ChunkManifest` (`2`), `RevisionHeader` (`6`), `IntentRecord` (`7`), `SignedJobSettlement` (`8`), `SignedReceipt` (`9`), `ScopeManifest` (`10`), `CheckSpec` (`11`), `EnvFingerprint` (`12`), `PolicyConfig` (`13`), `ScopeManifestPage` (`14`), `FileChangePage` (`15`), and payload-free `RetiredWidx` (`16`) frames directly by their canonical **Digests**; a `DataPack` holds **Blob** (`3`), FastCDC chunk (`4`), and raw `depth = 0` dictionary (`5`) frames; each Pack ends with a `(member_id, kind)`-verified `.widx` directory and fixed 64-byte `WVNPACK1` footer declaring `pack_hash_alg`.
_Avoid_: Packfile (reserve for Git packfiles†), segment (alone), loose object

**Authority journal** (`AuthorityJournal`, `SignedJournalFrame`, `FrameHeader`, `journal/<ordinal_u64>.cbor`, `WriterEpoch`, `ClaimWriterEpoch`, `ModuleEvent`):
The **sole durable source of truth** for a `wvnd` instance: a single, contiguous, zero-based (`0 <= ordinal < i64::MAX - 2`, `applied_log_len <= i64::MAX - 2`), hash-chained (`prev_frame_digest`) log of PQC-signed `SignedJournalFrame` objects (`<= 16 MiB` encoded CBOR, `1..64` `(read_keys, write_keys)`-disjoint `LogEntry` items hashed into a per-frame binary Merkle root `entries_root` and signed under `"wvn-jframe-sig-v1\0"` by the active `WriterNode` key so raw `PackStore` history cannot be forged) appended by one active writer holding monotonic **`Writer epoch`** (emitting an hourly idle `PublishCheckpoint` heartbeat so quiet weekends advance within the `<= 1 h` autonomous clock step bound without admin intervention). Every administrative action (`SignedRootOperatorCommand`) and **Approval** (`SignedApproval`) embeds its own PQC signature inside the log, every queue eviction and **Release** promotion is recorded explicitly (making `apply_frame` a 100% parser-free pure fold), and namespaced `ModuleEvent` entries (with mandatory `idem_key` replay protection) persist Ring 1 module state (`sys.task`, `sys.vault`, `sys.deploy`) in the same log (`RPO = 0`).

**Writer epoch** (`WriterEpoch`, `writer_epoch`, `WriterNode`, `ClaimWriterEpoch`):
The strictly increasing `PositiveSqlInt` fencing token identifying the sole active `wvnd` `WriterNode`. Taking over appends singleton `ClaimWriterEpoch(prev_epoch + 1)` at tip `journal/<N>.cbor` with `journal_clock_ms >= prev_clock_ms + 10_000`; active servers re-confirm uncontested tip ownership every `<= 10 s` (`WRITER_READ_LEASE_MS = 10_000 ms`) and honor client `min_seen_ordinal` floors—bounding stale reads during an unplanned crash handover to at most `10 s` (and `0 s` after waiting `WRITER_READ_LEASE_MS` before confirming an identity revocation).
_Avoid_: Restore generation, multi-shard barrier

**Storage epoch** (`storage_epoch`):
The monotonic integer advanced in the materialized view on `Pack` activation or `ConsolidatePacks` / `RedactContent` retirement to order local **Reader pins** against physical **Pack** reclamation.
_Avoid_: Generation (reserve for `Pack` tiers, `taint_gen`, and **Claim** generations)

**Compaction plan** (`CompactionPlan`, `SeedPack`, `ConsolidatePacks`, `OwnerId::Plan`):
Volume-gated background consolidation (`OwnerId::Plan(plan_id)`) that writes path-sorted `L2` `TreePack` and `DataPack` **`SeedPacks`** only after thresholded new `L0` landing volume (`>= 100` **Landings** and `>= 64 MiB` new `L0` bytes, never copying idle repositories), registering them additively via `ConsolidatePacks(retired = [])` online or retiring superseded **Packs** once all live non-redacted members retain `<= 2`-hop physical closure in `(active \ retired) ∪ added`.
_Avoid_: GC job, sweep

**Upload session** (`UploadSession`, `upload_sessions`, `pending_uploads`, `OwnerId::Session`):
An ephemeral staging reservation (`<= 30 min` from `created_at_ms`) protecting newly uploaded `L0` `DataPacks` and server-derived `L0` `TreePacks` against the `> 24h` orphan scrub until `PublishRevision` commits their `CatalogedPackMeta` entries into `journal/<ordinal>.cbor`.
_Avoid_: Upload lease, staging pin

**Reader pin** (`ReaderPin`, `reader_pins`, `pin_id`):
An ephemeral local retention record protecting active **Packs** at or after `pinned_epoch` while streaming `<= 16 MiB` frame windows or exporting a **Portable bundle**.
_Avoid_: Backup lease, snapshot lock

**Backup snapshot / Checkpoint snapshot** (`PublishCheckpoint`, `checkpoints/<covered_log_len>.db.zst`):
An untrusted, digest-verified (`compressed_db_digest`, `uncompressed_db_digest`) SQLite materialized-view snapshot taken at exact log prefix `covered_log_len` via the SQLite Online Backup API so cold restarts and stateless failovers replay only `journal[covered_log_len .. N)` in `< 2 s`. Because `journal/0..N` and `packs/**` hold 100% of authoritative state, deleting all checkpoints or upgrading SQLite schemas simply rebuilds the view by folding `journal/0..N` from `0`.
_Avoid_: Authoritative DB dump

**Portable bundle** (`PortableBundle`, `SignedPortableBundleManifest`, `BundleMetaPage`, `wvn bundle export`, `wvn bundle verify`):
A self-contained, multi-decade streamable PQC-signed archive anchored to an out-of-band `genesis_frame_0_digest`, streaming `journal_len: PositiveSqlInt` length-prefixed `<= 16 MiB` `SignedJournalFrame` records (either full or single-**Repository** filtered, replacing foreign-Repository entries with keyed-PRF `[1, [ScopeTag, BodyDigest]]` Merkle stubs under `entries_root` and binding cross-Repository consumer receipts via runner-verifiable `bind_nonce`-keyed `UpstreamBindCommit` `"wvn-upstream-bind-v1\0"` so verifiers prove zero global or own-Repository entries were hidden while leaking zero bits of foreign Repository names—even across shared **Runners**, consumer checks, and co-framed multi-Repository **Landings**), `1..65,536` `<= 16 MiB` (`0..65,536`-row greedy column-ordered, all-filter preflighted) `BundleMetaPage`s (scaling to `4.29B` **Packs** and redaction tombstones without a `65,536`-frame or `65,536`-pack cap while guaranteeing pre-append page fit across the full view and every single-Repository filter), and referenced `WVNPACK1` **Packs**. An engineer in 2050 with zero `wvnd` server, zero SQLite database, and zero `tree-sitter` parser can verify every signature, **Check** command, **Revision**, **Intent record**, **Receipt**, **Approval**, **Release**, and **Content redaction** offline.
_Avoid_: Shallow tarball

---

### Ring 0 Core — Checks, drivers, receipts, approvals, merge train and releases

**Check** (`CheckId`, `CheckSpec`, `[checks.*]`, `wvn check`):
A named verification definition in `.wvn/policy.toml` (stored canonically in `TreePack` as `kind = 11` `CheckSpec` alongside `kind = 13` `PolicyConfig`) specifying `command_argv`, **Input scope**, pinned **Check driver** blobs, platform, assurance tier (`protected` or `guided`), approved `EnvFingerprint`s (`kind = 12`), optional maximum **Receipt** age, and optional `flake_retries` (hermetic `strict_inputs = true` Checks default to `idempotent_hermetic_dup_safe = true`). Policies reference Checks in `ready_checks`, `landing_checks`, `release_checks`, `post_deploy_checks`, and `advisory_checks`.
_Avoid_: Gate, test suite (informal), workflow†

**Check identity** (`CheckIdentity`):
The identity of a **Check** under one policy, comprising `(check_id, check_spec_digest, platform, assurance_tier)` and constraints `(variants, approved_env_fingerprints, max_age_ms, min_discovered_tests)`.
_Avoid_: GateIdentity

**Check driver** (`CheckDriver`, `driver_paths`, `run_dir/driver/`, `WVN_DRIVER_DIR`):
In-tree scripts or configuration files invoked by a **Check**, extracted from the defining policy's **Tree** into sibling `run_dir/driver/` so policy-transition runs execute each policy's exact pinned script bytes against `WVN_CANDIDATE_DIR` (`run_dir/work/`).
_Avoid_: Harness, runner (reserve **Runner** for `wvn-runner` execution services)

**Runner** (`RunnerId`, `wvn-runner`, `wvn-host`):
An execution service enrolled globally without embedding repository lists (`EnrollRunnerSigner`) and authorized per **Repository** via `SetAccessGrant::SetRunnerRepo`, speaking `wvnd`'s open 5-RPC Runner Protocol (`LeaseCheckJob`, `FetchFrames`, `ReportJobHeartbeat`, `RecoverJob`, `SettleJobExecution`), hydrating zero-copy `WVNPACK1` frames into the host's shared NVMe CAS and CoW sibling workdirs, sharing compiled artifacts via **Build cache**, executing jobs inside `protected` (`systemd` slices / Tart VMs / Firecracker / Kubernetes) or `guided` sandboxes, and signing `ML-DSA-87` / `SLH-DSA-SHAKE-256s` `wvn-settlement-v1` settlements and `wvn-receipt-v1` **Receipts**.
_Avoid_: Broker, worker (reserve worker for coding-agent sessions)

**Runner workdir** (`RunnerWorkDir`, `run_dir/work/`, `WVN_CANDIDATE_DIR`):
The isolated working directory containing the candidate **Input scope** projection, with sibling `base/`, `driver/`, and optional `git-compat.git` directories outside `work/`.
_Avoid_: Slot, workspace, checkout

**Input scope** (`InputScope`, `ScopeManifest`, `ScopeManifestPage`, `ScopeDigest`):
The rule selecting the **Tree** entries that affect a **Check**, either `ExactRootTree` (`is_whole_tree = true`, compactly binding `[root_tree_id]` without duplicating whole-tree file lists) or a parity-qualified `HermeticSubtreeScope` with `strict_inputs = true` (`QualifyScope` recorded in the **Authority journal** and checked by `CheckSatisfied`). Paged `ScopeManifestPage`s (`1..64` pages sliced greedily at `<= 65,536` entries/directory listings and `<= 24 MiB` CBOR/page, stored individually as `.widx` `kind = 14` frames referenced by `kind = 10` `ScopeManifest`) scale cleanly up to `1,048,576` DAG-expanded files/directories (`<= 256 MiB` expanded inline bytes).
_Avoid_: Target freshness†, path filter

**Receipt** (`SignedReceipt`, `ReceiptPayload`, `ArtifactDescriptor`, `wvn-receipt-v1`):
The reusable PQC-signed passing execution statement emitted by an enrolled **Runner** over native `wvn` **Digests** (`repo_id`, `signer_key_id`, `check_id`, `check_spec_digest`, `root_tree`, `scope_digest`, `base_scope_digest`, `taint_gen`, normalized `env_fingerprint` referencing a salted redactable `DataPack` `expanded_env_blob`, `discovered_tests`, `artifacts`, whole or chunked `log_blob_id`, `settled_ms`, and optional keyed-PRF `upstream_binding`), indexed in `TreePack` `.widx` as `kind = 9` alongside `CheckSpec` (`11`) and `EnvFingerprint` (`12`) via `RecordSettlement` (`<= 60 s` clock skew bound) and evaluated by the 11-condition `CheckSatisfied` predicate.
_Avoid_: Attestation, stamp, proof (reserve for formal verification)

**Job recovery** (`JobRecovery`, `JobOriginKey`, `DispatchStatefulJob`, `RecordSettlement`):
The reconciliation of an `Uncertain` stateful job (`JobOriginKey` binding `"wvn-job-req-v1\0"` `request_hash`) with its origin **Runner** after disconnect or writer failover before dispatching a replacement attempt elsewhere. Pure `strict_inputs && idempotent_hermetic_dup_safe` **Checks** require zero pre-dispatch log entries; stateful Checks, `Regenerate`, `BuildRelease`, and external-effect jobs append `DispatchStatefulJob` before lease return and require a logged `RecordSettlement` (`TerminalKind = 3` `NeverStarted` fsynced to the Runner's local tombstone ledger first—the sole path allowing automatic replacement `DispatchStatefulJob` for `ExternalEffect` `external_op_id`—or `cleanup_verified == true` for hermetic `JobKind ∈ {0, 1, 2}`) or `RevokeIdentity` revoking both `signer_key_id` and `Runner(runner_id, confirm_terminated = true)`.
_Avoid_: Key reconciliation, blind retry

**Approval** (`SignedApproval`, `ApprovalRecord`, `ApproveRevision`, `ChangeLifecycle::WithdrawApprovals`):
A PQC-signed review attestation (`"wvn-approval-v1\0"`) recorded in the **Authority journal** (in both `ApproveRevision` and `LandedRevisionItem`) binding `(repo_id, change_id, target_branch, approved_rev, approved_tree, approved_base_tree)` on one immutable, unlanded same-**Change** ancestor (`approved_at_ms >= Rev(approved_rev).created_at_ms` and `> change.approvals_cleared_at_ms`, with delegated tokens valid at landing or logged via `ApproveRevision` prior to expiry; explicitly withdrawable before landing via `ChangeLifecycle::WithdrawApprovals`). `approver_actor`, `approver_thread`, signing keys, and delegated token lineage (`all_token_ids`) must be disjoint from all non-`WriterAutonomous` **Revisions** ever published on the **Change** (plus `approver_sponsor` disjoint from all Change sponsors whenever `independent_sponsor_approval = true`). An Approval covers candidate `R_cand` on base `R_{i-1}` of `target_branch` iff all merge inputs are unredacted at landing, zero non-`NeverStarted` unlinked `ExternalEffect` operations exist in `repo_id`, and `T_projected = CleanAutoRestack3Way(R_approved.base_tree, R_approved.tree, R_{i-1}.tree)` succeeds in **one repeatable, parser-free work-bounded Patience+`MyersBudget`+POSIX-`diff3` 3-way text-line merge** (`<= 256 KiB` non-chunked non-NUL regular files, `bisect_left` latest-pile-top anchor tie-break in `O(U)` memory bounded by a shared `1,048,576`-line Patience anchor-scan allowance, and shared `262,144`-unit metered Myers frontier/snake allowance failing closed on exhaustion) with zero **Conflicts** and `diff(T_projected, R_cand.tree)` consists exclusively of policy-enabled `VerifiedRegenerator(Tier1 | Tier2)` outputs (matching `JobKind = 1` `Regenerate` `ReceiptPayload.artifacts`, plus all 4 signed `lockfile_blob_id`-bound closed `LockfileGraph` witnesses on Tier 2, with zero Tier-3 paths) and/or `ProseGuard`-verified `.md` prose deltas (excluding case-insensitive agent instruction files at every depth, exact-length fenced code blocks, and test files).
_Avoid_: `ChangeId`-wide or branch-unbound blanket LGTM

**Regenerator** (`[regenerators.*]`, `VerifiedRegenerator`, `RevisionOrigin::Regenerate`):
An offline `protected` **Runner** step that deterministically refreshes derived files (Tier 1 metadata or Tier 2 constrained-union lockfiles) and binds its output **Blobs** to a **Receipt** via `ReceiptPayload.artifacts`.
_Avoid_: Reconciler (reserved for **Reconcile** of **Divergent** heads), codegen hook

**Merge train** (`MergeTrain`, `wvn queue`):
The two-layer **Branch** landing coordination model separating a minimal permanent Ring 0 admission/authorization state machine (`Enqueue`, caller-only `Withdraw`, exact `CoLandGroupSpec` co-landing, `depends_on_change` ordering, single-entry evidence-backed `EvictToNeedsRepair`, and ordered `CommitLanding`) from a replaceable Ring 1 work-conserving **scope-disjoint parallel and pipelined** scheduler (prioritization, derived blocked status, parallel narrow lanes whenever `ΔPaths` and `IsScopeQualified` `ScopePaths` are disjoint, speculative pipelining, and `⌈log_2(k)⌉` discrete-IVT bisection matching failures and the live 11-condition `CheckSatisfied` veto on `(qadm_id, check_id, check_spec_digest, cand_scope_digest, base_scope_digest)`; `PS-MUT-QUE-01`).
_Avoid_: Merge queue (the CLI command is `wvn queue`)

**Queue entry** (`QueueEntry`, `QueueAdmissionId`, `queue_admission_id`, `CoLandGroupSpec`):
One **Change** admitted to a **Branch**’s **Merge train** via `QueueTransition::Enqueue` (enforcing at most one active `QueueEntry` per `(repo_id, change_id)` across the Repository with `ERR_CHANGE_ALREADY_QUEUED`, recording caller `enqueued_by` credentials and authorizing `WriterAutonomous` `CommitLanding` while the caller remains non-revoked with a live `QueueManage` role until withdrawn, while `Withdraw` and `EvictToNeedsRepair` block `WriterAutonomous` `auto_enqueue` re-entry until explicit caller re-enqueue or new `PublishRevision`, and any Change last queued with a declared `depends_on_change` or in a `CoLandGroupSpec` requires explicit caller unconstrained solo re-enqueue even after fixes) with a monotonic `queue_admission_id` (`qadm_<decimal_i64>`), `expected_rev`, optional `depends_on_change: Option<ChangeId>` stack parent (cycle-free depth `<= 64`, ordered landing after a live surviving landing of `depends_on_change`), and optional `co_land_group: Option<CoLandGroupSpec>` (`[group_id, member_nonce, expected_repos, group_commit]`, `"wvn-coland-v1\0"`, hash-agile under `repo.default_hash_alg`) cryptographically committing exact cross-**Repository** co-landing partners without leaking foreign names in single-Repository bundles. Every `QueueTransition` (`Enqueue`, caller-only `Withdraw`, single-entry `EvictToNeedsRepair`) is strictly repository-local with zero physical cascading across dependents or foreign repositories: revoking one member leaves its approval intact while making dependent/partner landings ineligible until re-coordinated or locally withdrawn.
_Avoid_: LandingTicket (preserve `TicketOnly`† as a formal model identifier)

**Landing** (`wvn land`, `CommitLanding`):
The atomic advancement of a **Branch** (or `1..16` **Branches** across **Repositories** via co-framed per-Repository `CommitLanding` entries sharing one `landing_group_id` inside the same `SignedJournalFrame`, or cutting a new Branch from an existing landed **Revision** subject to the Repository's primary-branch policy movable by a `GlobalAdmin` via `SetAccessGrant::SetPrimaryBranch`) from `expected_tip` (`R_0`) across ordered windows `[R_1 .. R_k]` after verifying active `QueueEntry` admission on `WriterAutonomous` landings, exact `CoLandGroupSpec` partner commitments, `depends_on_change` order, sole heads, conflict-free unredacted **Trees**, tree-bound `.wvn/policy.cbor` (`c_policy_digest == EffectivePolicyDigest(R_k.tree)`, enforcing strict TOML 1.0.0 `.wvn/policy.toml` consistency), branch-bound PQC-signed direct-from-`R_approved` **Approvals**, default-deny `PolicyCut` (with single monotone check-addition exemption or `[SignedRootOperatorCommand]` `PolicyOverride` with separate `waived_checks` and qualified `waived_consumers`), and 11-condition `CheckSatisfied` under both `R_0.policy` and `R_k.policy` (plus `bind_nonce`-bound or co-landed `Required` `R_k.policy.consumers`, or solo `Revert` with full contiguous lineage-suffix `RetractRecord` taint).
_Avoid_: Merge commit, push, promotion

**Release** (`ReleaseId` `rel_<ulid>`, `ReleaseBundle`, `PublishRelease`, `PromoteOrFailRelease`, `wvn release`):
An immutable deliverable bundle recorded in Ring 0 (`PublishRelease`) binding `(repo_id, release_id, track, revision_id, tree_id, build_receipt_id, env_fingerprint, version_meta, provenance, artifacts, required_release_checks)` with complete self-contained `pinned_pack_keys` closure, explicit `PromoteOrFailRelease` transitions, and determinate two-level (`BatchTips -> IntraBatch`) `wvn bisect`.
_Avoid_: Tag† (reserve for Git tags†), build (alone)

**Sequence allocator** (`SequenceAllocator`, `IssueSequence`, `wvn seq next <repo>/<name>`):
A linearizable source of monotonically increasing integers (`issued_value = prev + 1 < i64::MAX`) committed via `IssueSequence` in the **Authority journal** for migration numbers and release build counters (`CFBundleVersion`).
_Avoid_: Lease, ID generator

---

### Ring 0 Core — Actors, sponsors and provenance

**Provenance**:
Attribution attached to each **Revision**, **Intent record**, **Release**, **Claim**, **Slot lease**, and **Resource lease**, with fields `{ actor, sponsor_kind, sponsor, agent, model, thread, lead_thread, task_ref }`.
_Avoid_: Author line (reserve for Git commit headers†)

**Actor** (`actor`, `WVN_ACTOR`):
The principal identifier performing an action (an operator handle or named worker identity).

**Sponsor** (`sponsor`, `PrincipalKind::Human | PrincipalKind::Fleet`):
The mandatory enrolled root principal—either an authenticated `Human` operator (`usr_alice`) for personal/paired agents or an enrolled `Fleet` principal (`fleet_acme`) for shared or autonomous swarms (never `None`)—holding `1..8` active `ML-DSA-87` or `SLH-DSA-SHAKE-256s` `VerifyingKey`s under whose revocable authority an **Agent** or operator executes.

**Agent** (`agent`, `WVN_AGENT`):
The coding-agent client runtime driving a session (`"codex"`, `"claude"`, `"gemini"`, or `None` for direct human CLI invocations), paired with `model` and `thread` (`WVN_THREAD`).
_Avoid_: Agent harness, harness, provider

**Capability token** (`CapabilityToken`, `SignedTokenChain`, `CallerAuth`, `wvn token mint`):
A short-lived, PQC-signed (`"wvn-cap-token-v1\0"`), repository-, write-lane-, and verb-scoped token binding a mandatory root **Sponsor**, ordered `ancestor_token_ids: [bstr(16); 0..8]`, embedded `holder_key` for cold sub-agent delegation, and per-Repository keyed-PRF `repo_grant_commitments: [Digest; 1..64]` committing `(repo_id, allow_write_paths, deny_write_paths)` under `repo_scope_seed[repo_id]` so multi-Repository tokens leak zero foreign Repository names or path rules. Delegated actions open only the target Repository's path rules alongside `SignedTokenChain = [T_0 .. T_d]` (`1..9` signed tokens) inside `CallerAuth` (over cold-recomputable `LoggedRequestPreimage` `req_hash`es and checked against the **Sponsor**'s live `RoleId` permissions), `SignedApproval`, or `ModuleEvent`.
_Avoid_: API key, PAT

---

### Ring 1 Modules — Git frontend, host slots, shared build cache, tasks, vault and deployments

**Git authority & Smart-HTTP frontend** (`wvn-git`, `git clone`, `git push`):
Ring 1 protocol module allowing `wvnd` to serve standard Git Smart-HTTP v2 directly from `DerivedData::GitProjection` (`git clone`/`fetch` for any Git client or package manager; `git push` onto `refs/for/<branch>` or `refs/changes/<id>` creating/updating native **Changes** with synthesized **Intent records**) alongside one-way or bi-directional mirror export for canonical Unicode 17.0.0 NFC **Git trees**†.

**Git commit / Git tree**† (`GitOid`, `GitCommitOid`, `GitTreeOid`):
External Git objects identified by a format-tagged `GitOid = [0, bstr(20)]` (SHA-1) or `[1, bstr(32)]` (SHA-256), distinct from native **Revision** or **Tree** **Digests**.

**Export profile**:
A named Git mirror configuration applying `.wvn/policy.toml` blob rules (`export = "lfs" | "skip"`) and `Human`/`Fleet` attribution mapping (`git_author_mode = "agent_primary" | "sponsor_primary"`).

**Build cache** (`wvn-buildcache`, `WVN_BUILDCACHE_URL`):
Ring 1 two-tier content-addressed compiler/action cache (`sccache` `RUSTC_WRAPPER` with mandatory `--remap-path-prefix=<workdir>=/wvn-src` + `SCCACHE_BASEDIRS` path normalization, paired with CoW-cloned `protected` `target/` seed trees for un-cacheable linked Rust test binaries) hosted on `wvn-host` over its `0700` local NVMe CAS and synced to `wvnd` TTL cache packs: `protected` **Runners** populate the shared `trusted` tier consumed by both **Runners** and **Slots**, while local **Slots** share a separate `slot-local` tier never read by `protected` **Runners**.
_Avoid_: Unbounded per-worktree `target/` copies

**Slot** (`SlotId`, `ws-01..ws-N`, `wvn slot`):
Ring 1 reusable, host-managed `0700` CoW POSIX directory (optionally `--sparse`) backed by `wvn-host`'s `indexedlog` NVMe CAS, `FSEvents`/`fanotify` read hints, full `jwalk`+BLAKE3 `checkpoint`/`submit`, and process-fenced live-BLAKE3 cross-lease resets.
_Avoid_: WorkspaceSlot, workspace (collides with Cargo `[workspace]`† and Bun workspaces†), space (ambiguous across workspace managers), worktree† (Git `.git/worktrees`†), checkout

**Slot lease** (`SlotLease`, `slot_lease_id`):
Exclusive, host-supervised ownership of a **Slot** by a worker, ended via `wvn slot release` and bounding the **Local op-log** and watcher hint cache.
_Avoid_: Workspace lock, worktree lease

**Slot handoff**:
The verification and CoW materialization step in which `wvn-host` confirms live repository token authority and `LiveTreeId == target_tree` before granting worker access to a **Slot**.
_Avoid_: "Slot release" when referring to content delivery

**Slotless command**:
A `wvn` command that operates purely over RPC without acquiring a local **Slot** (`wvn tree ls/cat`, `wvn diff -r`, `wvn blame`, `wvn log`, `wvn search`, `wvn bisect`, `wvn change patch`).
_Avoid_: Checkout-less command, serverless command

**Local op-log** (`LocalOpLog`):
The host journal of safety snapshots keyed by `(slot_id, slot_lease_id)` bounding `wvn undo` to the active **Slot lease** while excluding `ExcludedPaths`.
_Avoid_: `Evolog`, reflog†, stash†

**Ephemeral capture** (`wvn tree capture --ephemeral`):
Hashing live **Slot** files into the Host CAS TTL tier to obtain an exact `TreeId` for guided verification without appending a **Revision** to the **Evolog**.
_Avoid_: Auto-snapshot, index/staging†

**Task** (`TaskRef`, `TaskUid` `tsk_<ulid>`, `TaskKey` `<prefix>-<short>`, `wvn task`):
Ring 0 stores portable `TaskRef = (system, external_id)` links (such as `app-42.1`, GitHub Issues†, or Linear IDs, with zero sibling Repository identifiers) on **Intent records** and **Changes**, while the optional Ring 1 `wvn-task` companion module persists causal task tracking and **Claims** via Ring 0 `ModuleEvent` (`sys.task`) and provides public **Beads**† `.beads/issues.jsonl`† / Format-1 `refs/beads/journal`† import/export.
_Avoid_: Issue (except `.beads/issues.jsonl`† or GitHub Issues†), bead (reserve **Beads**† for compatibility codecs)

**Claim** (`wvn task claim`):
Exclusive, thread-bound ownership of a **Task** managed by Ring 1 `wvn-task`.
_Avoid_: Task lease, lock

**Resource lease** (`ResourceLease`, `resource_lease_id`):
Ephemeral time-limited exclusive access to a shared test or environment fixture over `[acquired_at_ms, expires_at_ms)`.
_Avoid_: Claim, pin, slot lease

**Environment** (`EnvId`, `[environments.*]`, `wvn env`):
Ring 1 delivery target (`single_active | multi_active_track | append_only`) persisted via `ModuleEvent` (`sys.deploy`), consuming verified Ring 0 **Releases**, and recording permanent Ring 0 `RecordIrreversibleEffect` entries.
_Avoid_: Stage, cluster

**Secret** (`SecretId`, `EncryptedSecretEnvelope`, `wvn secret`):
Ring 1 `wvn-vault` credential persisted via `ModuleEvent` (`sys.vault`) and `DataPack` ciphertext blobs, sealed under `AES-256-GCM` DEKs + KMS/host `AES-256` KEK and pure-PQC `ML-KEM-1024` + `HKDF-SHA384` client-to-vault encapsulation (`ProtectedRunnerOnly` or Aho-Corasick `ExecRedacted`), never stored as plaintext inside source **Trees** or Ring 0 history.
_Avoid_: `.env` file, plaintext variable

**Deployment** (`DeploymentId` `dep_<ulid>`, `wvn deploy`):
Ring 1 event-driven rollout of a verified Ring 0 **Release** onto an **Environment**, committing any irreversible schema/contract/store effects to Ring 0 via `RecordIrreversibleEffect`.
_Avoid_: Landing (which advances a source **Branch**), push
