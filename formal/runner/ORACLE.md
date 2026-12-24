# Native decision oracle for v0.34

[Verification guide](../README.md) · [Decision register](../COVERAGE.md) · [Driver](../specs/oracle/Oracle.lean) · [Wire types](../specs/oracle/OracleCbor.lean) · [Differential tests](oracle.py)

The [Stage 1 run](../../docs/architecture-rfc.md#L231-L239) builds one native `wvn-spec-oracle` from the audited Lean sources. It reuses that executable for the decision corpus and the two graph traversals. For development, run `python3 formal/check.py --oracle` with a binary stdin stream or use `--build-oracle` to test and keep an executable. Choose an unused destination outside `formal/`. The standalone binary does not need a repository or a network connection.

```sh
python3 formal/check.py --build-oracle ./wvn-spec-oracle
printf '\000\000\000\007\204\001\030\313\000\101\200' | ./wvn-spec-oracle | od -An -tx1
```

This sends `[1,203,0,h'80']`. The inner byte string encodes an empty canonical array. The expected reply is `00 00 00 04 83 01 00 f5`, or `[1,0,true]` after its length prefix.

## Transport

Every message is a four-byte unsigned big-endian size followed by exactly one canonical CBOR value of at most 4,194,304 bytes. Encode a request as `[1,op,...fields]` in the order shown below. The outer envelope supports integer arguments, booleans, null, byte strings and arrays of at most 4,096 elements at depth at most 16. Use UTF-8 bytes for names. A product record is itself a byte string holding the [companion](../../docs/protocol-spec.md) encoding. Its inner text and maps must satisfy their own schema. A reduced query can use compact identity numbers or length vectors in place of large byte histories.

| Reply | Meaning |
| --- | --- |
| `[1,0,result]` | A computed decision. False and null are possible answers. |
| `[1,1]` | The request body violates the envelope encoding. |
| `[1,2]` | The request version, operation, field shape or argument domain is unsupported. |

The process reads frames in order until EOF. Bad request bodies consume one frame. A partial length prefix, missing payload or oversize length ends the stream with failure. Use the record input fingerprint together with the version. Operation numbers are local test selectors. Only 131–133 and 203–406 are live.

## Choosing the level of comparison

For each candidate, reconstruct the complete input cut in the implementation under test. Compare the returned bytes and the rejection boundary. The [small vectors](core_vectors.py), [decision cases](decision_vectors.py), [boundary matrix](kernel_matrix.py) and [signed histories](log_interop.py) are executable examples. An operation that accepts a projected history assumes that its caller checked the preceding admission steps. A successful shape check alone does not establish authorization.

| Decision domain | Useful entry points |
| --- | --- |
| Pack bytes and bounds | 210–213, 235–236, 262, 281, 336 |
| Repository read and write authority, Bonsai splice | 228–230, 239, 253–254, 264–265, 290, 296, 346, 361, 368, 382–383 |
| CheckSatisfied and eviction | 224, 242–243, 266–269, 294–295, 328, 330, 344, 359–360, 379–381, 390–391, 393–399, 402–406 |
| Approval and Tier 2 | 276–277, 323, 331–333, 350, 353–356, 364–366, 369, 374, 378, 385–387 |
| PolicyCut | 268, 275, 302, 346, 356, 369–370, 375, 388–389 |
| JournalFrame and BoundedSqlInt | 203–209, 234, 244–246, 301, 309, 312, 326–327, 338–341, 362–363, 367, 371–373, 376, 392, 399, 404 |
| Prefix and regression search | 221–223, 250–251, 280, 294, 324, 357, 377, 384, 400–401 |

## Common inputs

A Digest is `[algorithm,bytes]`. A hash observation is `[algorithm,fullPreimage,digestBytes]`. A codec observation is `[?dictionaryBytes,frameBytes,outputLimit,consumedBytes,plainBytes]`. A signature observation is `[sigAlg,publicKeyBytes,context,completeMessage,signatureBytes,verified]`. The context must be empty. A verification request is `[keyId,encodedVerifyingKey,encodedSignature,payload,keyHashObservation,signatureObservation]`. The driver supplies primitive results, checks how they are selected and rejects inconsistent observations where the operation uses a table. Positive interoperability cases come from independent calculations using [the pinned program](../../docs/vectors/verify_ring0_vectors.py) and [the second reader](log_bytes.py).

A Pack pair is `[CatalogedPackMetaBytes,packBytes]`. A reader is `[activePackPairs,redactedDigests,hashes,codec,gear,signatureUses]`. The gear table is 256 little-endian 64-bit words. A Receipt entry is `[slotBytes,encodedVerifyingKey,priorPackPairs,ownAddedPackBytes,writerEpoch,frameClock]`. A positioned entry is `[ordinal,slotIndex,entry]`. Evidence at a historical cut needs the original slot, its own additions and eligibility at the time of use.

A Check decision is `[repo,checkId,policyDigest,snapshot,treeIds,?qualification]`. The snapshot holds `[now,candidateTree,candidateScope,baseTree,baseScope,repoEpoch,scopeGeneration,liveRunnerGrants,qualifiedIdentities]`. A Runner grant is `[repo,runner,signerKeyId,platform,assurance]`. In 295 the clock, tree and scope fields are supplied directly with the identifiers, the history determines the counters and grants, and an optional proof is `[ordinal,slotIndex,tag15Bytes,narrow,parity,negative]` with three positioned entries.

A frame source for 234 includes the algorithm, SignedJournalFrame bytes and public test openings for the relevant Repository seeds. Use the output of the [signed fixture adapter](log_interop.py) when comparing frame or bundle admission. A filter withholds foreign slots. Checking an opaque commitment supplies no right to open it.

## Active operation index

Each source link opens the exact Lean dispatch arm. Follow its decoder for the field types and nesting. Alternative controls explicitly identified below are diagnostic comparisons and confer no authority. The [register](../COVERAGE.md) identifies every open rule.

### Finite graph comparisons

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 131 | model, state, action, next | Whether the numeric projection names an allowed labeled transition. | [Oracle](../specs/oracle/Oracle.lean#L41) |
| 132 | model, state, idle, edges | Compare the full set of labeled successors and the idle flag. | [Oracle](../specs/oracle/Oracle.lean#L43) |
| 133 | model, seeds | Compare the entire projected initial state set. | [Oracle](../specs/oracle/Oracle.lean#L45) |

### Log, physical records and counters

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 203 | selector, raw | Canonical record and selected shape. The ordered registry follows the table. | [LogOracle](../specs/oracle/LogOracle.lean#L59) |
| 204 | raw | LogEntry tag or null. | [LogOracle](../specs/oracle/LogOracle.lean#L62) |
| 205 | raw | SignedJournalFrame tags in order or null. This check covers structural constraints. Signature and hash-chain verification are separate. | [LogOracle](../specs/oracle/LogOracle.lean#L64) |
| 206 | [length, epoch, clock, previous], [ordinal, parent, epoch, clock, tags, claim, digest] | Acceptance at the supplied cursor. Commitments are verified byte symbols. Use null for an absent parent or claim. | [LogOracle](../specs/oracle/LogOracle.lean#L66) |
| 207 | headStart, cursor, heldEpoch, halted, now, minimumLength, tip, activeEpoch | Return lease eligibility and agreement with the supplied tip and epoch. Use zero for no floor or one plus the minimum seen ordinal. | [LogOracle](../specs/oracle/LogOracle.lean#L72) |
| 208 | a, b, oldEpoch, priorClock, newEpoch, now | Optional sum and successor of a, clock bound and takeover eligibility. | [LogOracle](../specs/oracle/LogOracle.lean#L75) |
| 209 | repo, sequence, frames | Frames contain arrays of canonical tag 19 entry bytes. Return the final watermark, number of effects and the values issued in order, or null. | [LogOracle](../specs/oracle/LogOracle.lean#L78) |
| 210 | pack, expected, observed | Footer category, hash algorithm, count, index offset, length and directory rows. Supply the catalog and independently computed footer checksum bytes. | [LogOracle](../specs/oracle/LogOracle.lean#L84) |
| 211 | category, algorithm, kind, plainSize, frame | Flags, dictionary ID width and encoded payload length for a structurally valid envelope. | [LogOracle](../specs/oracle/LogOracle.lean#L91) |
| 212 | gear, count, fp, chunk | FastCDC state, emitted lengths and lengths if this fragment ends the stream. | [LogOracle](../specs/oracle/LogOracle.lean#L97) |
| 213 | raw | Verify the ChunkManifest shape and aggregate size. | [LogOracle](../specs/oracle/LogOracle.lean#L102) |
| 214 | born, expiry, created, now, landings, bytes | Session validity, strict orphan age and demand threshold. | [LogOracle](../specs/oracle/LogOracle.lean#L103) |
| 215 | publicKey, signature | Tagged CBOR record shapes and agreement of the signature family. Signature verification uses the separate library verifier. | [LogOracle](../specs/oracle/LogOracle.lean#L106) |

### Events, train, branch and content decisions

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 216 | event, observations | Check a positional KernelTraceEvent against its encoded state and digests. | [DecisionOracle](../specs/oracle/DecisionOracle.lean#L18) |
| 217 | beforeOrdinal, beforeEpoch, afterOrdinal, afterEpoch | Bounds, order and admissible epoch advance. | [DecisionOracle](../specs/oracle/DecisionOracle.lean#L20) |
| 218 | whole, rules, pathSegments | Last-match glob selection. Text segments and rules use UTF-8 bytes. | [DecisionOracle](../specs/oracle/DecisionOracle.lean#L24) |
| 219 | files, directories | Page-count feasibility and minimum page count before byte limits. | [DecisionOracle](../specs/oracle/DecisionOracle.lean#L26) |
| 220 | kind, strict, duplicateSafe, events | Dispatch requirement and permitted execution attempts under the supplied stop evidence. | [TrainOracle](../specs/oracle/TrainOracle.lean#L15) |
| 221 | target, failures, retries, pass | Distinct accepted failure IDs and eviction eligibility. | [TrainOracle](../specs/oracle/TrainOracle.lean#L21) |
| 222 | tips, windows, requestedBranches | Atomic expected-tip updates returned in query order or null. | [TrainOracle](../specs/oracle/TrainOracle.lean#L28) |
| 223 | observations, batchTips, maxBatch, policies | Exact or ambiguous two-level regression bounds with optional action. | [TrainOracle](../specs/oracle/TrainOracle.lean#L35) |
| 224 | policy, cut, catalog, tombstones, repoGen, scopeGen, rows | Indexed, unredacted, single-row CheckSatisfied. | [TrainOracle](../specs/oracle/TrainOracle.lean#L38) |
| 225 | catalog, tombstones, targets, retired, added | Role-preserving survivor closure and complete removal of targeted indexed copies. | [TrainOracle](../specs/oracle/TrainOracle.lean#L41) |
| 226 | build, checks, verified, ids, passed, failed | Release verdict using evidence pairs. Empty success evidence is permitted exactly when the required list is empty. | [TrainOracle](../specs/oracle/TrainOracle.lean#L44) |
| 227 | selector, raw | Recognize a companion schema by index. See the ordered registry. | [ContentOracle](../specs/oracle/ContentOracle.lean#L56) |
| 228 | claims, ancestors, revokedIds, now, repo | Resolve the ancestry walk over supplied identity facts. Grant openings are handled in 239. | [ContentOracle](../specs/oracle/ContentOracle.lean#L57) |
| 229 | allows, denies, affectedPaths | Authorize every path. The root rule uses null. The affected set must already include descendants touched by replacement. | [ContentOracle](../specs/oracle/ContentOracle.lean#L64) |
| 230 | changes | Head and evolog result for the supplied edits. | [ContentOracle](../specs/oracle/ContentOracle.lean#L67) |
| 231 | principal, activeKeys, signer, added, retired, verified, admins, history | Active and historical keys after an authorized rotation, or null. | [ContentOracle](../specs/oracle/ContentOracle.lean#L71) |
| 232 | liveAdmins, voters | Distinct principal quorum. | [ContentOracle](../specs/oracle/ContentOracle.lean#L79) |
| 233 | lifecycle | Final phase of one incarnation, or null on an invalid transition. | [ContentOracle](../specs/oracle/ContentOracle.lean#L80) |

### Signed evidence and mixed histories

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 234 | repo, name, anchor, frames, observations | Mixed-frame sequence projection. Returns `[len, epoch, clock, watermark, effectCount, values]` or null. | [MixedOracle](../specs/oracle/MixedOracle.lean#L41) |
| 235 | repo, packs, observations, codec, member, kind | Authenticated lookup. Returns the decoded size or null. | [LookupOracle](../specs/oracle/LookupOracle.lean#L54) |
| 236 | repo, packs, observations, codec, blob, representation, size, gear | Whole or chunked file reconstruction. Returns the verified size or null. | [LookupOracle](../specs/oracle/LookupOracle.lean#L59) |
| 237 | domain, request | Binds exact public-key and signature observations for a signed payload. | [EvidenceOracle](../specs/oracle/EvidenceOracle.lean#L64) |
| 238 | request, signer, epoch, clock, tag | Decodes and authorizes a signed operator command at a supplied historical cut. | [EvidenceOracle](../specs/oracle/EvidenceOracle.lean#L66) |
| 239 | snapshot, action, signedChain, openedRulesBytes | Verify opened grants and all token actors, including revoked parent handles. | [DelegationOracle](../specs/oracle/DelegationOracle.lean#L61) |
| 240 | vertices | Rebuild DagSegment rows including adjacent continuation for a 65th parent. | [DerivedOracle](../specs/oracle/DerivedOracle.lean#L93) |
| 241 | revisions, files, key | zero-based blame spans, or null. | [DerivedOracle](../specs/oracle/DerivedOracle.lean#L94) |
| 242 | policy, snapshot, envBytes, entry, active, redacted, hashes, codec, gear, signatures | `[evidencePresent, reusable]` for a signed Passed settlement at the selected prefix. | [ReceiptOracle](../specs/oracle/ReceiptOracle.lean#L55) |
| 243 | period, reports, active, redacted, hashes, codec, signatures | Valid evidence selection for a check eviction. | [QueueOracle](../specs/oracle/QueueOracle.lean#L65) |
| 244 | frame, genesis, previousNode, liveKeys, hashes, signatureUse | Verify a writer signature using GenesisBootstrap or the prior active key set. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L39) |
| 245 | writerEpoch, incarnationBytes | Return [eligible, decodedEpoch, unsignedSerial] or null. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L43) |
| 246 | seen, length, start, now, ack, drift | Refresh guard in both ordinal and length notation, lease admission and the real-time exclusion check. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L48) |
| 247 | selector, raw | RPC envelope. Requests and replies alternate at 0–9 in specification order. SubmitReq is 10. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L52) |
| 248 | leasedJobBytes, checkSpecId, cut, dispatches, hashes | Recompute request and spec commitments. Check the earlier dispatch ordinal and exact body when required. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L53) |
| 249 | sessionEpoch, writerEpoch, created, expires, now, frameClock | Writer-bound upload lifetime and publication cut. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L58) |

### Regression, publication and physical scope

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 250 | inputs, session, report | Two-level regression search. Null denotes an inconsistent session or result. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L60) |
| 251 | inputs, journal, session, report | Also require the exact landing path, tips and changes from the selected branch. | [BoundaryOracle](../specs/oracle/BoundaryOracle.lean#L62) |
| 252 | trees, hashes | Expanded entries, directories and span from authenticated Trees in child-before-parent order. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1275) |
| 253 | raw | Apply the Bonsai projection and verify unchanged paths and authority. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1278) |
| 254 | submit, entry, revision, tree, intent, hashes | Bind the exact request, publication and three indexed records. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1279) |
| 255 | registry, changes, admins, revoked | Multi-owner rotations and final administrator set. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1283) |
| 256 | registry, request, signer, epoch, clock, hashes | Combine the signed operation with authority and historical key state. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1291) |
| 257 | packet, repo, seeds, hashes | Verify disclosed slots and opaque stubs against the header root. An empty repo selects full mode. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1298) |
| 258 | liveAdmins, votes, epoch, catalog, tombstones, targets, retired, added | Check DataPack roles, counts, quorum and role survival. Operation 370 adds the landed-policy guard. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1299) |
| 259 | modified, fenced, now, owner, epoch, length, tip, pending, puts, offers, active | orphan eligibility with explicit outstanding operations. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1303) |
| 260 | steps | Replay one-shot allocation and provider completions across aborts and writer changes. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1307) |
| 261 | prior, own, member, directory, survivors, tombstones | Original membership. Return 0 for present, 1 for redacted, null on missing coverage. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1309) |
| 262 | repo, packs, hashes, codec | Validate every member and dependency, including copies shadowed by earlier lookup results. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1313) |
| 263 | algorithm, n | Return canonical size or null. Zero builds a FetchFrames response with n payload bytes. Algorithms 1–3 build n-chunk manifests. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1320) |
| 264 | prune, raw, trees, hashes | Compare a Bonsai splice. Conforming publication always prunes empty subdirectories. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1322) |
| 265 | steps | Replay admitted parent selections. Return heads and evolog or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1326) |

### Configured policy, qualification and recovery

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 266 | qualificationBytes, context, strictEntry, parityEntry, negativeEntry, reader | Check both signed receipts, negative report and current qualification. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1331) |
| 267 | repo, root, specId, scope, whole, treeIds, reader | Compare selected paths, listings, pages and dependencies to the Tree DAG. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1339) |
| 268 | beforePolicy, afterPolicy | Return both reference-resolution flags and whether the edit is a single permitted tightening. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1346) |
| 269 | decision, entry, reader | Resolve the configured Check and its live evidence at one decision cut. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1351) |
| 270 | publication, branch, landing, decision, buildEntry, reader | Check Release eligibility, per-selected artifact equality and physical pins. Operation 324 also checks the authenticated request and branch history. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1356) |
| 271 | publication, verdict, context, jobs, reader | Align every evidence identifier with the release. Verified needs all required Check receipts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1363) |
| 272 | lanes, checks, firstDelta, secondDelta | Prospective path disjointness and qualified narrow-lane guard. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1370) |
| 273 | repo, branch, entryBytes | Tag 16 replay. Return high-water mark, queue, Approved and NeedsRepair sets or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1375) |
| 274 | scope, epoch, generation, events | Fold taint updates. Return both counters and their checked sum. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1380) |
| 275 | cut, oldPolicy, newPolicy, overrideBytes, hashes, signatures | Bind both waiver lists to the same command, principal quorum and active policy duties. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1387) |
| 276 | grants, target, approvalBytes, hashes, signatures | Direct or delegated approval at the supplied authorization cuts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1393) |
| 277 | stableNodeBytes, graphBytes | Check sorted reachable roots, graph closure, canonical IDs and the Tier 2 union. Extraction is a premise. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1400) |
| 278 | before, after, actions | Check eight action or stutter flags over the 41 coordinates. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1405) |
| 279 | before, after, machineIndex, observations, event | Bind a machine’s positional KernelTraceEvent to both product projections. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1410) |
| 280 | inputs, journal, evalPolicyRev, compiledPolicy, probes, reader, session, report | Also recompute observations, revision headers and policy equality from decision inputs before evaluating 251. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1417) |
| 281 | repo, packs, hashes, codec, blob, representation, size, gear | Perform 236 only after validating the complete physical catalog as in 262. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1425) |
| 282 | fileCount, directoryCount, rowCosts | Check greedy page boundaries using the canonical cost of every row in both columns. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1435) |

### Live authority and historical membership

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 283 | commands, queries | Runner grant at record and use. Each query returns `[atRecord, atUse, strictlyEarlierAndBoth]`. Malformed commands yield null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1437) |
| 284 | commands, recordOrdinal, useCut, decision, entry, reader | Same-tree use with both grants and the configured single-receipt decision. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1440) |
| 285 | priorEpoch, frameBytes, readerEpochs | `[epoch, catalogChangeFlags, drainedThroughEpoch]` under one advance per physical transaction. A malformed frame, counter overflow or future pin returns null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1446) |
| 286 | packet, repo, seeds, hashes | Check the selected label and grant presentations for a mandatory Repository filter. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1454) |
| 287 | repo, kind, memberBytes | Validate permitted references in the supplied IntentRecord or PolicyConfig. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1455) |
| 288 | leaseBytes, specDigest, cut, dispatches, settlementPayloadBytes, hashes | Validate the request witness and match the authenticated payload, including any base Tree. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1458) |
| 289 | period, attempts, reader | Run the signed eviction check in 243 with an issued request witness for every counted failure. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1464) |
| 290 | request, entry, sources, history, signatures | Return all Token IDs read by a Submit decision, or null on rejection. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1469) |
| 291 | repo, packs, hashes, codec, directory | Require the exact member directory of the authenticated Packs. | [ArchiveOracle](../specs/oracle/ArchiveOracle.lean#L91) |
| 292 | repo, directory, priorKeys, ownKeys, survivingPacks, redacted, hashes, codec, role | Require original eligibility. Return `[0, byteLength]` for a current authenticated member, `[1]` for an eligible DataPack tombstone, otherwise null. | [ArchiveOracle](../specs/oracle/ArchiveOracle.lean#L100) |
| 293 | repo, originalImage, laterImages | Check membership preservation through ordered rewrites, including permanent DataPack tombstones. | [ArchiveOracle](../specs/oracle/ArchiveOracle.lean#L111) |
| 294 | decision, liveTarget, first, cut, history, eviction, passes, attempts, reader | Return the live-veto outcome and a negative control that restricts its scan to target-bearing passes. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1471) |
| 295 | frames, context, pass, qualification, reader | Return `[repoTaintEpoch, scopeTaintGen, reusable]` from the admitted prefix, or null on invalid projection. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1480) |

### Caller decisions, recovery and branch groups

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 296 | callerCut, entry, signatures | Distinguish direct, delegated and autonomous authorization at the cut. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1489) |
| 297 | callerCut, entry, signatures | Authorize ModuleEvent and return the Token IDs read. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1491) |
| 298 | previousPolicy, nextPolicy, entry | Check nested consumer references against the union of declarations. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1496) |
| 299 | entry, settlement, spec, cut, epoch, dispatches, hashes | Verify the exact lease, prior dispatch and settlement from cold bytes. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1499) |
| 300 | repo, packs, hashes, codec, raw | Compare the authenticated retained directory to the given inventory. | [ArchiveOracle](../specs/oracle/ArchiveOracle.lean#L84) |
| 301 | frame, anchor, previousWriter, liveKeys, hashes, signature, cursor, offered, winner | Return result code 0 for committed, 1 for passive or 2 for halted, followed by length, epoch and clock. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1503) |
| 302 | slot, tree, child, initialPolicy, candidatePolicy, roles, hashes | Return source, bootstrap-default, tightening and approval flags. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1522) |
| 303 | repoBytes, digestWidth, retired, added, memberCount | Reference, catalog and directory sizes, command lower bound and whether it exceeds 256 KiB. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1531) |
| 304 | start, previous, current | Check the next SymbolSegment and monotone tuple order across the boundary. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1538) |
| 305 | epoch, readers, request, reply | Decode a delete attempt and match an optional completion after reader drain. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1541) |
| 306 | high, admissions | Return the new Repository high-water mark after consecutive admission IDs. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1553) |
| 307 | retract, tipBlocks, scopes | Compare endpoint coverage, full enumeration and the accepted rule with mandatory long-range epoch bump. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1558) |
| 308 | origin, publicKey, report, active, authorized, hash, signature | Authenticate the exact recovery report and check its stop observation. See 347 for replacement authority. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1565) |
| 309 | host, start, finish, minimumOrdinal, fresh, probe | Return the inline-check requirement and the new local read certificate or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1574) |
| 310 | initialTips, entries, branches | Apply a simultaneous overlay after slot evidence. Operation 343 checks fork history separately. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1580) |
| 311 | entries, branch, before, after, hashes, withheld, verified | Compare full consumer membership and the filtered writer-attestation check. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1587) |

### Frame footprints, purge and Release cuts

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 312 | history | Check typed footprints, admission sequence, consumed group IDs and all caller credential and sponsor role reads. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1596) |
| 313 | intent, epoch, present, events | Replay a delete attempt through interruption and recovery. Return stage, existence and optional completion. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1599) |
| 314 | intent, observation, operations | Check a fenced orphan decision with explicit pending uploads and frame offers. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1610) |
| 315 | repo, before, actions, after, retired | Compare final physical roles, tombstones and the complete retained listing after rewrites. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1616) |
| 316 | entry, settlement, cut, member, removed, blob, hashes | Return 0 for denied, 1 for checked, 2 for historical diagnostic attestation. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1625) |
| 317 | jobKind, trace | Return the automatic starts and the optional armed attempt after replaying the Runner ledger. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1636) |
| 318 | frames | Fold the identity history and report the resulting index. Reject subject or key recycling. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1644) |
| 319 | repo, packs, hashes, codec, entries | Check Repository-local membership and nested authorized names across the disclosed slots. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1648) |
| 320 | filter, length, tip, signer, publicKey, envelope, pages, hashes, signature | Check the manifest and return the page, Pack, erasure and retirement counts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1656) |
| 321 | parent, child, parentRules, childRules | Compare attenuation, strict narrowing, path and verb loss, Repository count reduction and the widths of both grants. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1666) |
| 322 | page | Compare exact CBOR size against the two column cost vectors and return all three. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1675) |
| 323 | ordinal, now, prior, vote, atVote, atUse, approved, previous, landed, parent, entry, index, hashes, signatures | Check approval at the original and landing cuts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1683) |
| 324 | publication, finish, reader | Return null for no publication, 0 for a pending Release with no valid verdict, 1 for Verified or 2 for FailedChecks. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1694) |

### Capacity, queue and generator decisions

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 325 | editCosts | Test sorted change-page admission against both entry and byte caps. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1707) |
| 326 | fixed, width, entries, filters | Report 16 MiB admission and the sizes of the all-disclosed, all-foreign and named projections. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1710) |
| 327 | pageIndex, packCosts, erasureCosts, referenceCosts | Return encoded size and conformance to per-column, index and 16 MiB limits. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1718) |
| 328 | decision, frames, entries, reader | Scan every eligible Receipt. Null marks incomplete or unreadable evidence. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1724) |
| 329 | repo, branch, initialHigh, frames | Fold Repository-wide allocation and project the requested branch queue. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1731) |
| 330 | period, attempts, reader | Return waiting, satisfied, repair or infrastructure-blocked as 0–3 followed by deterministic and infrastructure attempt IDs. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1737) |
| 331 | node | Return the injective LockNodeId and whether it fits an encoded endpoint. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1750) |
| 332 | before, after, plan | Check every changed file, its output path, manifests, graph witnesses and prohibited effects. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1754) |
| 333 | branch, generator, decision, event, path, file, reader | Bind the signed protected regeneration to the projected root and named result. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1755) |
| 334 | repo, ordinal, keys, epoch, pins, targets, inFlight, used, stop, jobs | Require a replay-safe completed purge before acknowledgement. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1763) |
| 335 | repo, landingCount, bytes, log | Compute post-seed counters and whether both formation thresholds are met. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1768) |
| 336 | repo, catalog, reference, rawIndex, directory, hashes | Resolve RetiredWidx bytes against both earlier commitments and compare all roles. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1775) |
| 337 | repoCount, rowCount, chainLength, pathRules | Count repeated path bytes and test the outer u32 capacity. Use 326 for frame admission. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1783) |

### Clock, independent replay and landing evidence

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 338 | algorithm, entry, hashes | Recompute LoggedRequestPreimage and return its canonical bytes only when the digest agrees. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1791) |
| 339 | globalMask, localMask, tag | Return effective role numbers and authorization for the tag. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1795) |
| 340 | length, clock, previousLong, nextClock, authority, wall | Compare the pure clock fold and the online wall-clock admission. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1799) |
| 341 | frame, anchor, previousWriter, liveKeys, hashes, signatures, cursor, registry, signers, checkpointTips | Authenticate the writer and any clock override. Return length, epoch, clock and long-step flag. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1805) |
| 342 | runs | Compute the greedy FileChangePage sequence. Return row count and total row bytes per page. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1825) |
| 343 | history, landing, currentTips | Resolve the live tip, authenticated basis and resulting tip, including an omitted BootstrapPolicy digest on a fork. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1833) |
| 344 | history, context, positionedEntry, branch, receiptId, openingBytes, reader | Compare eligibility with and without a nonce-bound upstream opening. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1842) |
| 345 | kind, raw | Return the single optional commitment from a settlement or Receipt. Reject literal upstream tuples. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1854) |
| 346 | repo, algorithm, reader, oldFiles, newFiles | Check co-editing in both directions and the compiled policy’s two physical roles. Return zero or one policy digest. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1857) |
| 347 | origin, publicKey, report, active, authorized, hash, signature, nextAttempt | Require signed evidence allowing this specific automatic replacement. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1864) |
| 348 | ABI, language, construct, regions | Check construct eligibility and return a deterministic merged order. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1872) |
| 349 | raw, binary, index or size, binary, utf8 | Return admission, trigram count and one triple for bytes, or just admission for a size. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1876) |
| 350 | history, frame, index, trees, owners, candidates, reader | Return original, proposed and waived checks at the signed landing. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L704) |
| 351 | packet, repo, seed, index, anchor, previousWriter, liveKeys, cursor, hashes, signature, before, after | Authenticate a filtered landing. Return hidden, co-landed and receipt-reference counts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L715) |

### Inventory, restack and branch history

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 352 | width, packs, erased, references, addPacks, addErased, addReferences | Compute count-only page demand before and after the edit. For byte-aware admission use 362 or 363. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L728) |
| 353 | body or path, driver, before, after | Extract protected blocks from one document, or compare the protected blocks and check every path segment. A bare .md filename fails. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L733) |
| 354 | base, approved, onto | Compute the direct Patience and Myers three-way line merge. A conflict, nontrivial binary input or exhaustion of either work limit returns null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L738) |
| 355 | repo, branch, policy, fiveRoots, trees, drivers, reader | Compare protected paths and prose changes across the five authenticated Trees. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L741) |
| 356 | basePolicy, candidatePolicy, branch, roles, principalKind, independent | Test both established branch policies and the prior owners. Only BootstrapPolicy supplies an absent branch. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L753) |
| 357 | branchKey, entries | Reconstruct the chronological landed list and still-eligible Revisions after inclusive interval retractions. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L761) |
| 358 | revisionIds, parents, encodedRows | Read level-zero DagSegments against dense publication order. Return the rejoined list with numeric head positions, or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L768) |

### Recovery, projections and policy custody

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 359 | events, hashes | Replay ExternalEffect dispatch and settlement at the given ordinals. Each retry needs a prior NeverStarted for the same operation. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L777) |
| 360 | history, entries, branch, oldPolicy, newPolicy, hashes, context, positionedEntry, downstream, receiptId, reader | Resolve the signed Required consumer Receipt against the prior or co-landed target and the upstream opening. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L786) |
| 361 | submit, entry, sources, history, signatures, credit | Compute cumulative actors, Sponsors and threads. WriterAutonomous revisions preserve all three sets. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L807) |
| 362 | pages | Check exact greedy exhaustion in column order for a complete metadata layout. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L815) |
| 363 | request, siblings, fixed, width, entryBytes, full, selected | Check pre-upload limits and both inventory layouts for a one-Repository rewrite. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L818) |
| 364 | base, side | Return ordered matching pairs and normalized half-open hunk coordinates. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L831) |
| 365 | branch, generator, decision, event, before, after, priorApprovedBase, path, manifests, reader | Verify regenerated output and bind the four signed graphs to the supplied Tree roles. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L838) |
| 366 | repo, entries, path | Return 0 for an excluded path, 1 for an unresolved effect binding and 2 for an eligible path under the conservative rule. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L857) |
| 367 | ordinal, previousClock, priorLong, priorHidden, now, admin, slots | Apply the filtered clock rules. Return next length, clock, long-step and hidden flags, or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L868) |
| 368 | selector, repo, digest, reader | Resolve the log (0) and count artifact members, or validate the session trace (1), environment (2) or IntentRecord (3). | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L874) |
| 369 | history, approvalOrdinal, landingBytes, rowIndex, reader or voteBytes, prefixCount, facts, head | Return null on a failed ancestor, actor, thread or freshness check. A Boolean reports Sponsor independence. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L890) |
| 370 | history, repo, treeIds, targets, reader | Rebuild the protected policy set from every landed Tree and reject intersecting DataPack targets. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L910) |
| 371 | roster, inventoryBytes, plans | Compare the three ordered columns from a replay cut with the full inventory and every Repository plan. Enforce greedy partition and capacity. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L918) |
| 372 | frames, hashes, checkpoint | Test the logical operation and attempt reservations, serial retry and restore. Return [usedCheckpoint, admitted]. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L923) |
| 373 | genesisDigest, joinedFrames | Check writer, chain, clock, selectors, job history and all inventory plans on the same prefix. Return the six projection counts. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L943) |
| 374 | base, side, budget or base, approved, onto, budget | Share both counters in the alignment or merge. Return [remainingMyers, pairsOrBytes] or null. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L950) |
| 375 | compiled, declarations | Compare all declared Check and branch fields to the linked PolicyConfig. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L959) |
| 376 | genesisDigest, frames | Rebuild control authority, signers, scope seeds, Runner grants and job history while checking each prospective cut. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L962) |

### Review, publication, queue groups and effect bounds

| Op | Fields | Decision | Lean |
| --- | --- | --- | --- |
| 377 | history, landing, treeIds, scopes, reader or originalTree, landedTrees, resultTree, reader or opening, ordinal, change | Check the three exact retraction forms or compare Release and prerequisite membership across a later erasure. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L967) |
| 378 | history, voteOrdinal, landing, row, treeIds, reader or vote, atVote, ordinal, clock, slot | Check approval history, branch selection, clearing and separation from authors. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L988) |
| 379 | repo, admissions, exits, enqueues | Return [admitted, projectionAgrees, highWater, liveRows] for a local edit block. Each live row gives the admission and expected digest bytes. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1008) |
| 380 | repo, fingerprint, approved, reader | Return `[eligible, opened]` after exact or unredacted environment comparison. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1020) |
| 381 | history, leaseReply, specDigest, hashes | Check all eight lease fields and the nonce-bound opening against dispatch and Repository. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1027) |
| 382 | request, slot, input, context, signatures, history, jobs | Recompute an autonomous restack or compare regeneration with protected prior outputs. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1033) |
| 383 | heads, parents, everLanded or allow, deny, parentDeltas, newBase, resultTree, reader | Select consumed unlanded heads or check the out-of-lane projection of those deltas. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1043) |
| 384 | callerCut, publication, signatures | Bind Release provenance to the direct actor or delegated Sponsor and live grant. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1059) |
| 385 | compiled, branch, count, assurance | Return the selected check duties, the complete prospective checks and the branch assurance decision. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1064) |
| 386 | repo, slots | Check all unlinked external attempts, even on an empty residual. Only a matching NeverStarted is exempt. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1070) |
| 387 | slots, branchKey, parentless, roles, kind, separate, policy, waived, passes, configs, hashes | Check first landing and later primary-branch changes. Return active count, protecting count and new-branch admission. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1077) |
| 388 | compiled, normalizedDocument, checkSources, hashes | Check declared environments and command or digest, including omissions resolved against prior CheckSpecs. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1095) |
| 389 | repo, algorithm, reader, oldFiles, newFiles, text, syntax, optional tag, origin, status or enqueueBytes, activeDigest, reader, text, syntax | Check policy admission or return the active and joint branch decisions at Enqueue. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1101) |
| 390 | live, windows, hashes | Check full co-landing membership, current autonomous authority, expected Revisions and dependencies. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1127) |
| 391 | enqueueBytes, memberTags | Return the member preimage and the group preimage sorted by complete encoded digest across algorithms. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1132) |
| 392 | before, after, frameBytes or runtimeTag | Check effect bounds on the 41 coordinates and the mandatory changes on append. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1139) |
| 393 | live, enqueueBytes, spentIds or exitBytes | Check availability and same-branch dependencies, or compare the bounded parent walk across a local exit. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1147) |
| 394 | live, exitBytes, enqueueBytes or live, enqueueBytes, siblingBlock | Compare serial membership exchange or check the RepoQueueSeq read and spent-ID exclusion against the queue freshness test. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1163) |
| 395 | status, landedRevisionIds, queuedBefore, heads, clearedOrdinal, approvalPairs | Return the status after withdrawal, eviction, abandonment or clearing approvals. Null marks a forbidden action. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1175) |
| 396 | repo, landingOrdinal, fingerprint, approved, packKeys, directories, tombstones, reader | Classify exact, live, historically attested or denied environment reuse. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1183) |
| 397 | repo, live, windows, withheldCount, writerAttests | Check visible authority, dependency order, co-landing count and the Writer attestation for withheld partners. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1193) |
| 398 | repo, blocks, hashes | Compare full and local queue histories, preserving admissions, spent IDs and the high-water mark. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1199) |
| 399 | genesisDigest, frames, repo | Rebuild local queue authority and select the primary branch from signed frames. Compare the full and filtered observations. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1210) |
| 400 | ordinal, fourObservations | Determine availability at the retraction cut. Return null if any observation is invalid. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1219) |
| 401 | badBytes, preBadBytes, tipBytes, outputBytes | Require the exact clean inverse under the metered merge. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1222) |
| 402 | repo, branch, change, prefix, suffix | Compare ordinary and constrained stops after filtered replay and evaluate the automatic retry guard. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1224) |
| 403 | enqueueBytes, links, landedIds, enabled, status, blocked, constrained | Check solo eligibility, both stops and the contiguous Writer ancestry. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1235) |
| 404 | selectorHistory, live, windows, revocations, roleRows | Rebuild initiating credentials and recheck all revocations and the live sponsor role. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1240) |
| 405 | history, repo, branch, change, revision, classifications | Separate past landings, current Release and dependency membership, and abandonment. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1250) |
| 406 | base, queued, tip | Decide MergeConflict for one path using Tree entries and optional payloads. | [RefinementOracle](../specs/oracle/RefinementOracle.lean#L1266) |

## Record selectors

**203 selector order, starting at 0.** Canonical input, Digest, VerifyingKey, Signature, TokenClaims, SignedCapabilityToken, ApprovalRecord, SignedApproval, ReceiptPayload, SignedReceipt, settlement payload, SignedJobSettlement, QueueTarget, IntentRecord, CheckSpec, EnvFingerprint, recovery payload, SignedRecoverJobReport, FrameHeader, ReleaseLifecycle, CatalogedPackMeta, QueueOp, CallerAuth, IntentProse, JobLeaseInputs.

**227 selector order, starting at 0.** Tree, TreeEntry, RevisionHeader, FileChange, ProvenanceRecord, ScopeManifestPage, [manifest, pages], SkeletonManifest, DagSegment, FastlogEntry, BlameSpan, TrigramSegment, SymbolSegment, PolicyConfig, IrreversibleStateKey, DeleteIntentRecord, DeleteDoneRecord, PortableBundleManifest, SignedPortableBundleManifest, ReleaseBundle, RepoLandingWindow, BundleMetaPage, ScopeManifest, RegressionBisectSession, ReleaseCheckRegressed, SubmitReq, FileChangePage, FileChangeSet, DeleteTarget, RetiredPackRef.

## Higher-level use

**131–133 and 278–279** use projected observations. For graph operations the model numbers 23 through 30 correspond in order to the eight machines in [the protocol](../../docs/protocol-spec.md#L170-L177). States use the ordered fields of the [graph adapter](graph.py). For product observations use 41 tagged digests in [coordinate order](../specs/rebuild/ProjectionProduct.lean) and number the eight projections from zero. Graph equality is checked on every reachable state of each declared finite instance.

**237–239 and 296–297** use the zero-based [domain order](protocol_vectors.py) and the [caller examples](caller_vectors.py). The delegation snapshot is `[clock,liveIssuers,sponsorPairs,revokedTokenIds,liveHolders,seeds,hashes,registry,revokedActors]`. The registry contains `[principalId,kind,sponsorId]` rows including earlier enrollments. The last list contains revoked principal IDs, including unenrolled handles. Check the actor on every ancestor as well as the leaf. The complete chain is ordered from root to leaf, with no gaps in `ancestor_token_ids`. A seed row is `[repo,seedBytes,alg]`. The action is `[actor,sponsor,kind,verbBit,repo,affectedPaths]`. Present one to nine signed requests in root-to-leaf order and the matching encoded array of grant openings. The caller cut adds roles, key ownership, writer identity, landing and reconciliation modes. The optional writer context is `[autoEnqueue,origin,?priorStatus,headIds]`. ModuleEvent signatures include the replay key.

**240–241 and 348–349** operate on typed derived inputs. Supply `[revisionId,parentVertices]` rows in publication order for 240. Operation 241 uses `[metadata,?baseVertex,parentVertices]` and files keyed by vertex and path. Its line alignment, like the syntax regions of 348, must be derived before the call. A 65-parent projection uses the adjacent continuation in [DagPages](../specs/derived/DagPages.lean).

**250, 251 and 280** take an encoded path `[id,repo,branch,checkId,evalPolicyRev,tipIndices,points]`. Points are `[revision,changeId,effectivePolicy,?observedPass]`. The journal is `[knownGoodRevision,landingIntervalEntries]` in committed order. A completed diagnostic session uses phase 2 and counts midpoint queries, excluding endpoints. The report and saved session are canonical records.

**290 and 338** separate live publication and replay. Use the actual SubmitReq and tag 10 slot. Supply `[epoch,priorPacks,stagedPackBytes,redacted,hashes,codec,gear]`. History is `[session,callerCut,knownRevisions,publishedRevisions,priorTrees,finalTrees,everLanded]`. Supply both Tree lists children first. The last field includes retracted landings. Session is `[id,ownerEpoch,created,expires,now,reservedKeys,liveHeads]`. The [publication cases](submit_vectors.py) vary physical closure and the grants carried by the signed entry. The session ID is deliberately absent from the logged request preimage.

**294, 328 and 330** use a failure period `[liveTargetBytes,firstEligibleOrdinal,decisionOrdinal,flakeRetries,liveVeto,runnerGrants,evictionEntryBytes]`. Supply all relevant passing evidence for the current cut and preserve the original ordinal of each signed report. The authoritative veto uses the entire readable eligible set. See the [period cases](queue_vectors.py) and [Receipt index](../specs/checks/ReceiptIndex.lean).

**324 and 357** separate an admitted branch projection from a signed release. Pass the publication ordinal, tag 18 bytes, caller cut, branch, all prior frames, the selected landing bytes, build decision, positioned build entry, Tree IDs and the number of active Pack pairs at publication. The finish is `[ordinal,verdict,context,jobs,[publicationIndex,continuation,locations]]`. The continuation starts with the publication frame and excludes the verdict frame. Each job pairs its decision with its entry. Each location is `[ordinal,index,?qualification]`. See [Release examples](release_cuts.py).

**332–333, 350 and 353–356** connect policy, approval and carry-forward decisions. The five Tree roots are the approved base, approved Tree, new predecessor, projected Tree and landed candidate. Use [the residual cases](residual_vectors.py) for the path-to-artifact mapping and [the line and fence tests](restack_vectors.py) for exact byte behavior. A Tier 2 result takes the lock graph projections as inputs. It cannot certify extraction from the source bytes by itself.

**358** exercises the adjacent-row convention in [PS-WIRE-DER-01](../../docs/protocol-spec.md#L88). Supply one distinct full Digest per vertex, a parallel array of parent indices after deduplication and an array of canonical CBOR byte strings. Rows use the newest segment first. For 65 parents the first row holds 64, followed by one row with the same low endpoint, high endpoint and head. Operation 240 emits numeric head positions when the input Revision labels are consecutive zero-based indices.

**359–361** exercise the signed job and publication inputs. A 359 event is `[ordinal,slotBytes,?settlementBytes]`. Operation 360 uses one positioned downstream Receipt witness. The full verifier checks the nonce opening and both policies. Filtered replay uses 351 with signed attestations. Operation 361 adds `[actors,sponsors,threads]` to the publication context used by 290.

**326–327 and 362–363** take byte lengths of already canonical rows. A frame cost is `[scopeOrNull,entrySize]`. A metadata page is `[packs,erasures,retired]` and each column is a list of widths or `[true,count,width]`. Operations 362 and 363 also accept `[false,initialWidths,count,width]`. In 363 supply `[kind,replacementCount,retirementCount]` with `null` for consolidation or `[targetCount,commandSizes]` for redaction. Scope `r` and global entries are supported. The two plans model the all-scope admission rule in [the review](../STORAGE.md). The full-scale arithmetic is checked separately by [InventorySubset](../specs/portable/InventorySubset.lean).

**364–366** use [restack controls](restack_vectors.py) and [physical evidence](residual_vectors.py). Graph roles are prior, approved, base and candidate. The replay check consumes the authenticated graph bytes. The correspondence between an online parser and the signed graphs is a separate concern. A missing operation-to-path link gives a diagnostic result and cannot authorize carry-forward.

**367–370** cover partial clock observations, attachment custody, contributor history and redaction. See [the fixture constructors](submit_vectors.py). Operation 369 accepts either the authenticated history and one recorded approval slot, or a fact projection whose published rows are `[revision,parents,?credit]` and landed rows are `[revision]`. A credit is `[actor,sponsor,thread]`. The signed prefix uses the original header in role 6. Operation 370 checks the policy-specific part of admission and leaves all other erasure checks to the catalog and purge operations.


**371** takes the ordered Repository roster, encoded `[packs, redactions, retired_refs]` and plans `[[?repo, [page_cbor...]]...]` with the full view first, then one per Repository in roster order. The [fixture adapter](product.py) extracts the source from SQLite at each nonempty log prefix, independently of page construction. The result is the all-filter preflight over that cut. The caller must supply the actual post-state roster and ordered source rows. Manifest signatures and digest bindings are checked separately by operation 320.

**372** accepts frames `[[ordinal, [[slotBytes,?settlementBytes]...]]...]` projected onto ExternalEffect jobs. A checkpoint is `[frameCount, bytesOK, cachedFrames]`. An inconsistent checkpoint is ignored. The [replacement cases](boundary_vectors.py) include same-operation and same-attempt pairs, all permutations of independent jobs, a tombstone in the wrong frame, a reordering across ordinals and a mismatched checkpoint.

**373** consumes `[genesisDigest, frames]`. Each frame is `[source, liveKeys, hashes, signatures, registry, signers, settlements, plans]`. The source and key inputs follow 341. Settlements are `[[settlementId, payloadBytes]...]`. Plans use 371. The oracle derives the previous writer, cursor, earlier frame digests, selectors and post-frame inventory by replay. It returns counts for frames, Repositories, active Packs, redactions, retired references and ExternalEffect job events, or null on rejection. [Joined tests](product.py) compare every prefix with SQLite. Authenticated settlement openings, issuer and writer key cuts, seed openings and other domain admissions are independent prerequisites. Operation 376 also replays the authority roster.

**374** accepts a caller-supplied Myers budget. A frontier point and each additional matched snake line cost one unit each. The complete final wave counts. A separate fixed allowance of 1,048,576 Patience visits pays for each nonempty pair of stripped sequences whose combined length exceeds 128. Charge the combined length before looking for anchors, even if none exist. All recursive partitions and both sides of a merge draw from the same two counters. The result remains `[remainingMyers, pairsOrBytes]`. Exhaustion of either counter or an unresolved conflict returns null. **354** uses 262,144 Myers units and the same Patience limit, returning just the merged bytes or null. See the [nested and two-sided cases](restack_vectors.py#L528).

**375** accepts two byte strings containing canonical PolicyConfig and an array of normalized declarations. Each row is `[table, name, field, value]`. Table 0 selects a Check, table 1 a branch. Use the field names and typed values of [PS-WIRE-POL-02](../../docs/protocol-spec.md#L94). Missing fields, unknown names, conflicting declarations and distinct wire types fail. An invalid declarations envelope returns null. The [examples](kernel_matrix.py) include a parsed TOML subset and two typed digest declarations. Source parsing, complete extraction and text-to-digest normalization are front-end assumptions.

**376** takes `[genesisDigest, frames]`. A frame is `[signedFrameBytes, hashes, signatures, members, plans, ...openings]`. Hashes and signatures use the primitive tables described above. Members are `[[digest, kind, rawBytes]...]` for the supplied settlement, receipt and CheckSpec (kinds 8, 9 and 11). Plans follow 371. Each optional branch opening has the format for operation 377. The oracle derives the key ledger, grants, administrator roster, Writer and Repository seeds from those frame bytes. It checks control commands and Runner evidence together with the guards of 373. The output is `[length, epoch, clock, ?writer, keys, repositories, dispatchCount, settlementCount, packCount, redactionCount, retirementCount]` or null. Keys are sorted `[algorithm, digestBytes, owner, active]` rows. The [differential cases](product.py) compare the result with a separate SQLite replay. Pack availability and the remaining slot-specific checks are separate obligations.

**377–378** consume frame prefixes in order. Operation 377 follows the base Revision across forks. The five-field form validates a signed landing against its pre-append lineage. The four-field form compares snapshots alone. The three forms of retraction are full rollback, exact clean inverse and unchanged tip Tree with a distinct earlier target. For 378 an absent vote ordinal selects an inline review that must be valid at landing. The five-argument form isolates one intervening slot. The [restack controls](restack_history.py) check fresh TreePacks and autonomous queue authority.

**377 archive probe** takes `[opening, ordinal, change]` for one retraction on an unretracted branch prefix. The [opening](retract_histories.py) is `[repo, branch, reader, treeIds, affectedScopes, frames]` with authenticated first-pass frames, including any subsequent erasure. Index the landing at `ordinal`. The result is `[rollback, inverse, fixForward, releaseLive, dependencyLive, treeDependencyLive]` or null. The last two fields compare the installed ledger with independent removal by [Tree identity](../STORAGE.md#stable-precedence). The inverse flag may change after an erasure while both membership fields stay fixed. Include the matching Repository and Branch in the per-frame openings for operation 399.

**379, 390 and 391** use canonical entry bytes. Operation 379 treats its supplied admissions as the starting live and allocation history. It returns a pre-frame decision independently of the projection comparison. The Writer may advance a head in place. Operation 390 expects the live rows, landing windows and primitive observations, with an empty earlier landing history. Operation 391 returns two byte strings. The first binds nonce, Repository, branch and Change. The second binds the group ID and 2–16 sorted 32-byte member tags. See the [co-landing cases](group_vectors.py).

**380–381** use the [environment cases](environment_vectors.py) and [upstream cases](upstream_vectors.py). Exact fingerprints need no opening. The seventh field of an eight-field lease reply is null or `[repo,branch,revision,tree,bindNonce]`. The Runner uses the 32-byte nonce to check the commitment. The eighth field is the optional regeneration context.

**382–387** use [branch histories](branch_vectors.py), [caller cuts](caller_vectors.py) and [policy checks](receipt_vectors.py). Operation 383 takes `[heads,parents,everLanded]` and returns parents that are expected heads and have never landed in the Repository. In the six-field form, supply only those `[ownBase,parentTree]` pairs. Out-of-lane paths preserve the new base and every applicable clean projection. For 387 the first landed branch initializes primary protection. A subsequent authorized tag 7 with grant kind 2 selects a landed branch. The current primary constrains the new branch.

**388–389** use the [policy declarations](policy_vectors.py). The parser supplies normalized syntax. A bare driver digest implies executable. A table must provide an explicit boolean. CheckSpec defaults come from prior digest openings. Operation 389 returns the current compiled identifier in a singleton list or an empty list for the bootstrap default. Append all three integers to exercise admission. Only `[10,0,0]` can defer the source check for a Wip publication. Enqueue requires validation. Its five-input form reads `[enqueueBytes,activeDigest,reader,text,syntax]`. A null activeDigest denotes BootstrapPolicy. It follows expected_rev to its header and Tree. The output is `[activeNamesBranch,activeAndCandidateNameBranch]` or null for a malformed or unavailable input. The [signed examples](policy_vectors.py#L428) cover configured and missing branches under an initial bootstrap cut.

**391** consumes the encoded Enqueue and two to sixteen member Digests. The caller supplies each Digest under its own Repository algorithm. Return `[memberPreimage,groupPreimage]`. Sorting uses the complete canonical encoded Digest, preserving equal tags and all widths. Operations 398 and 399 use digest observations for full group checks.

**392** takes complete Digest vectors in the same order as 278 and a source. The raw frame form checks tag-specific effects, including log length, applied length and footprint changes. The integer form covers node state (0), checkpoint (1), upload (2), pin (3), cache (4), lease (5), lane (6), bisect (7), delete record (8), physical Pack (9), no change (10) or restart (11). The [field mutations](product.py) probe every coordinate. These effect checks complement domain preconditions and finite graph replay.

**393** returns `[available, parentAllowed]`. It checks whether the proposed group is live in this Repository or already spent, then tests the parent chain with no previous landings. The full prefix check in 398 also handles earlier landings, allocation and admission uniqueness. With exit bytes instead of spent IDs, return `[afterAllowed,beforeAllowed,editAvoidsReads,beforePath,afterPath]`. This local comparison isolates the visited ancestor set. The actual frame guard is the shared sequence reservation. The [ancestor case](queue_exit_vectors.py#L214) has C, B, X before the edit and C, B after it.

**275 and 350** use two waiver namespaces. The cut for 275 is `[epoch,clock,repo,branch,tip,oldPolicy,newPolicy,revision,owners]`. The four-field override has local Check IDs, qualified consumer triples, votes and a reason. The nine-field command binds both lists. A waiver for a local name cannot discharge a downstream duty with that name.

**365** adds three encoded Tree projections in prior, approved and base order. The fourth role comes from `after`. Each six-field graph includes the blob identifier, or null for absence. The physical checks authenticate the signed evidence and compare all four bindings before confinement.

**394** returns `[exitFirst, enqueueFirst, reservationAllows]`. This isolated form compares the serial membership answers against an occupancy-only reservation. The shared read in 312 is stricter. The [signed S03 history](queue_exit_vectors.py#L102) yields `[true,false,false]`. Check the actual selectors separately with 312 and the journal cut with 399. Supplying a candidate Enqueue and a block as in 398 instead of the two commands returns `[compatible, freshBefore, freshAfter]`. This checks the shared RepoQueueSeq read and group consumption guard. The isolated query treats live rows as the initial allocation history.

**395** checks status recovery. The input flag describes the pre-removal queue. Withdrawal consumes the sole admission, so it cannot return Queued on another Branch. The optional cleared ordinal excludes votes through that cut. Any current head in `landedRevisionIds` protects the Change, even alongside divergent siblings. An older landing of the same Change does not finalize a new head. Each approval pair is `[ordinal,approvedRevision]`. Restoring Approved requires a live vote covering the exact sole head. The four answers give withdrawal, eviction, abandonment and clearing approvals in that order. Clearing approvals excludes a landed head or an abandoned Change and removes the local admission.

**396** uses the [archive controls](environment_vectors.py). Return 0 for refusal, 1 for an exact ID, 2 for a live map comparison and 3 for an earlier attestation supported by later authenticated erasure.

**397–398** consume canonical Enqueue, exit and landing records. Operation 397 checks local windows against the withheld count and Writer attestation. A block for 398 is `[exits,admissions,windows]`. Return `[agree,highWater,seenIds,liveIds,spentGroupIds]` or null on rejection. Group IDs in that response are the locally observed landed groups. [Withdrawal cases](group_vectors.py#L181) replay up to 64 unrelated frames followed by a direct, autonomous, stale or freshly admitted landing attempt.

**399** returns the same observations from [raw journal replay](journal_vectors.py) using the frame layout of 376. Include the kind 6 RevisionHeader and its digest input for every publication. For automatic Enqueue, open the active kind 13 PolicyConfig and provide its digest observation at the admission frame. The [signed constraint cases](permission_vectors.py#L280) include both a successful automatic retry and three distinct denials with that policy enabled. The full fold shares the authority, jobs, inventory, selectors and sequence cut. Admission consults the frozen queue, both stop markers, landed bases and live branch dependencies. Autonomous landing rechecks the recorded caller credentials, including ancestor actors and current sponsor authority. The filtered observer derives its queue and caller credentials from the visible entries and the public issuer index. The first output bit compares the entire local queue projection and the exact credential list. This operation checks the queue component, alongside separate guards for the underlying business decisions. For every retraction or MergeConflict eviction append a branch opening in the three-argument evidence format of 377 to the five frame fields. The signed frames in that opening must equal this complete journal, including every later erasure. The [retraction](retract_histories.py#L321) and [eviction](merge_conflict_vectors.py#L53) histories exercise this check. Supply the original queue admission and branch through the signed slots. A missing opening or missing local erasure record cannot establish a conflict.

**400–401** use the [selective retraction cases](revert_vectors.py). Supply four observations in bad, pre-change, tip and candidate order. Each observation is `[erasureOrdinals, removed, available]` for the matching local member. Operation 400 returns false for four present inputs and true if any valid later erasure permits a skip. It rejects missing evidence, a stale tombstone, inconsistent presence or loss at or before the retraction. Operation 401 handles the comparison when bytes are present. Only byte-for-byte equality to the clean merge succeeds. Whole-Tree rollback and fix-forward are separate checks in 377.

**402–405** exercise [MergeTrain permission](permission_vectors.py). Use UTF-8 bytes for names. Serialize each entry in a history, live queue, window list or revocation list as canonical LogEntry bytes unless a row specifies a selector history.

- **402** returns `[queued, blocked, constrained, sameOnRestart, stopGuardPassed]`. A caller Enqueue declaring a dependency, a group or both sets `constrained`. A caller publication clears `blocked` and preserves `constrained`. Only a caller Enqueue with both fields null or a CommitLanding at the same site clears `constrained`. The first three fields are projections of the supplied events. A false last field means the trace proposed a forbidden automatic entry. Its projected flags cannot be committed.
- **403** uses `[revision,?baseRevision,?writerPredecessor]` links. Traverse the expected Revision through the first caller Revision. Every non-null base on this walk must have landed. Missing or cyclic links, a group or dependency, a disabled policy, NeedsRepair and either stop marker each disallow automatic admission. Supplying a WriterAutonomous Enqueue with either field populated fails row decoding and returns null.
- **404** uses a history in the format of 312 plus encoded live Enqueue rows, CommitLanding entries and RevokeIdentity records. Supply `[?repo, sponsor, roleId, active]` rows in chronological order. Autonomous landing checks the queued Revision and each actor, sponsor, key, token and issuer for revocation. A caller admission requires a current global administrator or local QueueManage grant. Other landing conditions remain separate.
- **405** takes the validated `[landingEntryBytes, rollback, inverse, fixForward]` rows for the retractions on this branch. It returns `[revisionEverLandedInRepo, changeLandedOnBranch, releaseLive, dependencyLive, notAbandoned]`. A later abandoned follow-up can have a live dependency. A selective retraction can retain that dependency while removing Release eligibility.

**406** takes three pairs of `[entryBytesOrNull, payloadBytesOrNull]`. Each first field is a canonical TreeEntry or null for an absent path. A null payload means unavailable. An empty byte string means present. Equal entries on any two sides exclude a conflict. With three distinct entries, any absent, non-regular, chunked, mode-mismatched or unavailable input yields true. Otherwise the result is true exactly when the metered merge fails. This [isolated path decision](revert_vectors.py) assumes well-formed metadata. Operation 399 supplies the authenticated opening, live admission and current tip.
