# Durable append latency under competing writes

Local paired trials on 2026-12-27 using the [instrumented writer](https://github.com/bpcakes/wvn/commit/6770c4aa69cdeb49e8839d37dfb4f462b51841f2) and the larger [M1.1 workload](README.md#timing-budgets).

**Continue read-only Git export. Keep live writes and shared cache delivery on hold.** Sixteen of 18 batches met the 250 ms p95 budget. All six macOS batches passed. The Linux overlay missed once with competing writes, and the Linux volume missed once without them. All 18 trials passed publication, retry, SQLite rebuild comparisons and verification by both offline readers. Takeover with reader drain took 0.429–1.438 seconds, within the two-second limit.

Journal publication took the most time in 23 of the 25 Linux requests at or above 250 ms. The next measurement should separate the journal file sync from directory sync on the intended deployment filesystem, then repeat these pairs with the same durability settings.

## What delayed the writer

- On the Linux overlay, loaded p95 climbed from 125.90 to 190.53 to 261.25 ms across three pairs. Eight of the 192 loaded requests took at least 250 ms. Journal publication was the largest component for six, SQLite commit for two. The slowest took 2,378.61 ms, including 2,325.82 ms in the journal.
- In the failing batch, request 63 set the p95. It spent 100.60 ms publishing the journal, 0.31 ms applying the SQLite changes, 146.75 ms committing them and 13.60 ms elsewhere. Either durability phase considered alone would have hidden this miss.
- On the ext4 Docker volume, loaded p95 ranged from 55.97 to 91.24 ms. The third unloaded batch missed at 250.08 ms. Request 6 spent 233.48 ms in the journal and 7.61 ms in SQLite commit.
- On macOS every batch passed, though two loaded requests took over a second. In both cases most time fell outside the three measured phases. That interval includes scheduling, IPC, writer admission, signing, replay and acknowledgement checks. The current measurements cannot separate those costs.

## Batch results

All append times are in milliseconds. Each row represents an independent store and 64 sequential requests. The budget requires the 61st smallest end-to-end time to be below 250 ms **in every batch**. Each phase has its own p95, so the columns need not sum to the total. Load is the measured rate of competing durable publications per second. Zero means the competing writer was disabled. The final column measures takeover with reader drain in seconds, after the competing writer stopped.

| Environment | Pair | Load / s | Journal p95 | SQLite apply p95 | SQLite commit p95 | Other p95 | Total p95 | Max total | ≥250 ms | Takeover (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| macOS | 1 | 0 | 43.24 | 0.31 | 43.71 | 103.23 | 203.83 | 646.34 | 3 | 0.991 |
| macOS | 1 | 18.07 | 42.42 | 0.45 | 20.53 | 68.13 | 96.17 | 1084.01 | 1 | 0.759 |
| macOS | 2 | 17.49 | 29.50 | 0.45 | 16.06 | 40.22 | 79.67 | 1193.94 | 1 | 1.438 |
| macOS | 2 | 0 | 28.19 | 0.30 | 17.35 | 25.19 | 58.08 | 100.17 | 0 | 1.077 |
| macOS | 3 | 0 | 34.75 | 0.30 | 13.00 | 25.17 | 68.32 | 215.55 | 0 | 0.758 |
| macOS | 3 | 18.52 | 39.47 | 0.28 | 17.17 | 31.57 | 88.33 | 112.23 | 0 | 0.521 |
| Linux overlay | 1 | 0 | 73.94 | 0.45 | 39.65 | 15.51 | 124.70 | 695.05 | 2 | 0.598 |
| Linux overlay | 1 | 17.55 | 102.59 | 0.42 | 38.82 | 18.08 | 125.90 | 2378.61 | 1 | 0.500 |
| Linux overlay | 2 | 17.19 | 156.79 | 0.39 | 31.34 | 11.55 | 190.53 | 1155.86 | 3 | 0.534 |
| Linux overlay | 2 | 0 | 37.86 | 0.52 | 13.12 | 12.85 | 59.02 | 65.35 | 0 | 0.518 |
| Linux overlay | 3 | 0 | 28.19 | 0.37 | 16.58 | 13.10 | 62.07 | 689.79 | 1 | 0.502 |
| Linux overlay | 3 | 16.36 | 190.38 | 0.45 | 92.14 | 23.13 | **261.25** | 1479.60 | 4 | 0.708 |
| Linux volume | 1 | 0 | 92.33 | 0.29 | 10.87 | 11.20 | 127.69 | 604.00 | 2 | 0.497 |
| Linux volume | 1 | 18.93 | 47.26 | 0.45 | 27.81 | 17.56 | 91.24 | 283.54 | 1 | 0.468 |
| Linux volume | 2 | 18.54 | 26.57 | 0.30 | 9.13 | 13.43 | 55.97 | 770.92 | 1 | 0.478 |
| Linux volume | 2 | 0 | 229.95 | 0.29 | 9.02 | 9.81 | 248.57 | 361.64 | 3 | 0.620 |
| Linux volume | 3 | 0 | 233.48 | 0.41 | 9.94 | 9.77 | **250.08** | 538.81 | 4 | 0.429 |
| Linux volume | 3 | 18.67 | 80.34 | 0.33 | 24.85 | 14.63 | 90.83 | 566.70 | 3 | 0.630 |

The [per-request CSV](measurements/2026-12-27.csv) preserves all 1,152 measurements in nanoseconds. Group by `platform`, `pair` and `target_hz`, then sort by `total_ns` to reproduce the ranks. The platform codes are `mac` for macOS, `linux` for the overlay and `volume` for the ext4 volume. The row number within each batch is `sequence`.

## Reproduction and limits

Run the [paired workload](README.md#measuring-durable-writes) on the intended filesystem with the default three pairs. Each trial starts with 196 active packs. The competing writer targets 20 publications per second, replacing eight 128 KiB files in rotation and syncing both file and directory. It runs only during the signed sequence batch. The timer excludes caller signing and upload time. A retry checks each issued sequence. Each trial then adds 64 revisions and reaches 263 packs before takeover. Both journal syncs and SQLite WAL with `synchronous=FULL` and `fullfsync=ON` remained enabled.

All profiles used the same signed sample, Rust 1.101.0 release builds and required PQC verification on one Apple M5 Ultra. The profiles ran sequentially, starting with the overlay, followed by macOS and then the volume. Other builds and checks shared the host for part of the run. The two Linux profiles used identical writer and CLI binaries.

| Profile | Filesystem | Environment |
| --- | --- | --- |
| macOS | Local APFS temporary directory | macOS 27.2.1, Python 3.14.9, OpenSSL 4.1.0, zstd 1.6.0 |
| Linux overlay | Container writable layer, `/tmp` | LinuxKit 7.0.14 arm64, Debian 13, 10 CPUs, 13 GiB, Python 3.14.11, OpenSSL 3.5.10, zstd 1.5.7 |
| Linux volume | Docker volume, `TMPDIR=/storage`, ext4 | Same Linux image and resource limits |

The shared host and sequential runs limit comparisons between filesystems. This workload models a single local writer contending with durable file publication. Sustained multi-client traffic, remote filesystems and device power loss remain unqualified.

The [hosted recovery jobs](https://github.com/bpcakes/wvn/actions/runs/52177292777) on `7fc0dd1` each ran one 64-request batch without injected writes. Ubuntu recorded 14.42 ms p95 and macOS recorded 23.83 ms. These separate checks also passed the [Git projection](../docs/m2-integration.md#read-only-git-export) on both hosts, including two independent exports and stock clones for each repository and object format.
