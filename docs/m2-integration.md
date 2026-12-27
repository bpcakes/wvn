# M2 integration draft

The first [M2 milestone](architecture-rfc.md#113-phased-implementation-roadmap) implementation is a read-only Git projection of a fixed, verified repository. Live writes and shared cache delivery remain on hold pending [repeatable storage results](../qualification/README.md#measuring-durable-writes). The [formal register](../formal/COVERAGE.md#L72) tracks the open specification work.

## Read-only Git export

Use an immutable local copy of the complete store. Obtain both witnesses independently. The [exporter](../crates/wvn-git/src/main.rs) requires the same OpenSSL and zstd tools as offline verification, plus Git with support for the selected object format.

```sh
cargo build --locked --release --manifest-path crates/wvn-git/Cargo.toml
crates/wvn-git/target/release/wvn-git export "$STORE" --repo acme \
  --trust-genesis "$GENESIS" --expect-tip "$TIP" \
  --object-format sha1 --output acme.bundle
git bundle list-heads acme.bundle
git clone acme.bundle acme
```

Use `--object-format sha256` for a SHA-256 repository. SHA-1 is the default. Choose a new output path outside the store on a filesystem that supports hard links. The exporter completes both verification passes, builds a private bare repository, runs strict Git object checks and verifies the bundle before publishing it. The source must stay fixed throughout the export. A Git bundle contains ordinary Git objects. Keep the original witnesses and signed store for auditing. Treat exported files as independent copies that a later source redaction cannot revoke.

The [projection](../crates/wvn-git/src/projection.rs) exposes only landed branch tips and reachable landed history in the selected repository. `HEAD` follows the primary branch when it has landed, otherwise the first landed branch in UTF-8 byte order. The landed base is the first parent. Other landed parents retain their original order with duplicates removed. Pending versions stay private. Each synthetic commit uses `wvn <wvn@localhost>`, the revision time rounded down to whole seconds in UTC and a message containing the revision digest.

Projection preserves directory entries, file bytes and executable bits, symlink targets and format-matching gitlinks. It rejects missing or redacted file content, unresolved conflicts, unlanded bases, more than 64 projected parents, blobs above 50 MiB and repositories with no landed branch. This exporter provides a fixed snapshot for local clone. Smart HTTP, push, LFS and byte-exact reconstruction of imported Git commits remain open.

Run the [stock Git checks](../qualification/git_projection.py) with the signed sample from the [qualification guide](../qualification/README.md#reproduce-the-checks).

```sh
cargo test --locked --release --manifest-path crates/wvn-git/Cargo.toml
python3 -B qualification/git_projection.py --sample "$work/reference"
```

## Git projection and push

| Input | Proposed mapping | First check |
| --- | --- | --- |
| Landed branch tip | Advertise the corresponding Git commit under `refs/heads/<branch>` in the selected repository. | Two independent rebuilds advertise identical refs. A pending Change stays out of clone. |
| Canonical imported commit | Preserve the ordered parents and original commit bytes needed to reproduce the object ID. Index by repository, object format and object ID. | Round-trip both Git formats and a merge. Reject a 65th parent. |
| Tree | Preserve modes, symlinks, gitlinks and exact admitted path bytes. Check normalization and case folding before materialization. | Cover all five [admitted modes](../formal/specs/git/GitAdmission.lean), conflicting paths and mixed object widths. |
| Push to `refs/for/main` | Convert commits into Changes with an IntentRecord derived from each message. Report the accepted journal position for the submission. | Interrupt immediately after commit. A retry resolves to the same Change and position. |

An import needs a durable source for the canonical bytes that cannot be reconstructed from a native Revision. Decide which fields may be disclosed, how the bytes survive a projection rebuild, and how redaction invalidates them before claiming byte-exact round trips. For native commits, fix author and committer fields, timestamp offsets, parent order and message encoding independently of host settings.

Authenticate each push and derive its stable request identity before allocating upload sessions. Query [`Writer::retry`](../crates/wvn-server/src/lib.rs) with the repository, actor, idempotency key and request hash. A match recovers the committed result. A conflicting hash terminates the push. After an uncertain response, repeat this lookup against the current owner. Preserve the request identity across reconnects and different physical pack layouts.

## Reader and cache lifetime

Use a bounded local read to prepare each chunk. Release the reader pin before any network wait. For a resumed transfer, recheck authorization, the requested projection and the storage epoch. A change that invalidates the plan requires discarding staged output and restarting negotiation. The delivery design must account for buffers that outlive a pin during erasure.

Count actual range requests, including retries, per host, physical pack and cache epoch. Keep the reservation through eviction. [CacheEpoch.tenth](../formal/specs/delivery/CacheEpoch.lean) shows why combining simultaneous requests alone cannot enforce the nine-read limit. Specify epoch rollover, byte budgets and what to do when a required window is unavailable before enabling refills.

## Slot handoff and review

1. Fence the previous writer and verify termination before reusing a Slot or UID. Reset the live tree, verify its contents and invalidate watcher hints. Repeat the audit after a reboot.
2. Keep protected build outputs in the trusted tier. Give each Slot a private CoW copy of a protected target seed and a separate local cache. Include the toolchain, target, flags and input identity in remapped cache lookups. A protected job must never resolve a local entry.
3. Derive the review tier from the [risk rules](architecture-rfc.md#L189). Show the matched reasons and the reviewed revision. Recompute the decision when the revision or policy changes.

M2 acceptance includes stock Git clone and push on macOS and Linux, interrupted transfers, and 20 concurrent Rust builds in distinct Slot roots. Record cache provenance and verify that modifying a Slot copy leaves the protected seed intact.
