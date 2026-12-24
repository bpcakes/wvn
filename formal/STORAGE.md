# v0.34 single-log verification notes

**All 21 Ring 0 specification groups are Closed** within the [declared interfaces](COVERAGE.md#external-interfaces). The [restack checks](#shared-restack-budgets) meter both alignment algorithms and restrict Markdown paths at every depth. One admission per Change applies across the Repository. All [implementation groups](COVERAGE.md) remain Open.

## One active admission

[PS-WIRE-LOG-05](../docs/protocol-spec.md#L80) and [PS-MUT-QUE-01](../docs/protocol-spec.md#L149) reserve the active key `(repo_id, change_id)`. The Branch identifies the row a caller withdraws. [QueueCut.alreadyQueued](specs/train/QueueCut.lean#L81) rejects a second admission even on another Branch. [QueueCut.uniqueStep](specs/train/QueueCut.lean#L107) and [QueueCut.uniqueReplay](specs/train/QueueCut.lean#L122) preserve that key across all accepted prefixes from a unique starting state, including the empty queue. [QueueCut.vacated](specs/train/QueueCut.lean#L132) shows that removing the row cannot leave another active admission. [QueueAuthority.withdrawalComplete](specs/train/QueueAuthority.lean#L138) rules out Queued as a withdrawal result.

The [signed cases](runner/queue_exit_vectors.py#L70) keep the Change and Revision fixed. A fresh solo request cannot replace an active grouped admission on the same Branch or another one. It succeeds on the new Branch after the withdrawal commits. The pinned full and filtered readers enforce the rule through the current Change status and report a non-queued-head requirement for a duplicate. The protocol names this condition `ERR_CHANGE_ALREADY_QUEUED`. Operations 398 and 399 compare the decoded blocks and signed journal cuts. The [SQLite check](runner/sqlite_queue.py#L513) verifies the independent key in a second Repository, unchanged votes and allocation on rejection, reader isolation and restart before re-admission.

## Constraints after a fix

A caller queues D behind A. Publishing a fix to D removes the active QueueEntry. While A is still waiting, an automatic solo retry of D would lose the declared dependency. [PS-WIRE-TOK-01](../docs/protocol-spec.md#L73) and [PS-WIRE-LOG-05](../docs/protocol-spec.md#L80) preserve the caller’s decision at the exact `(repo_id, branch, change_id)` site. The stop records that a constraint existed. A later caller can choose a different parent or group. Even if A has since landed, satisfying a dependency and authorizing an automatic retry are separate decisions.

| Last caller Enqueue | `constrained_auto_enq_blocked` after caller fix | Automatic solo retry with all other guards satisfied |
| --- | --- | --- |
| Neither field | Clear | Accepted |
| `depends_on_change` only | Set | Rejected |
| `co_land_group` only | Set | Rejected |
| Both | Set | Rejected |

[QueueStop.callerEnqueue](specs/train/QueueStop.lean#L183) reads both nullable fields directly. [QueueStop.callerReset](specs/train/QueueStop.lean#L196) and [QueueStop.releaseExactly](specs/train/QueueStop.lean#L133) distinguish an explicit unconstrained caller Enqueue from a Writer attempt. Only an unconstrained caller Enqueue or CommitLanding at the same site can clear the constrained stop. Publication and WithdrawApprovals preserve it. The ordinary stop in [QueueStop.cannotReset](specs/train/QueueStop.lean#L91) has its own lifetime.

[QueueStop.history](specs/train/QueueStop.lean#L217) covers arbitrarily many intervening entries. [TrainReplay.requiresRelease](specs/rebuild/TrainReplay.lean#L80) shows that a successful automatic retry must have a release in the intervening log. [QueueJournal.visibleRelease](specs/rebuild/QueueJournal.lean#L77) proves that a single-Repository reader can see that release. A hidden foreign slot cannot supply it.

The [published case](../docs/vectors/verify_ring0_vectors.py#L10610) checks the dependency-only rejection and a caller override. The [independent signed histories](runner/permission_vectors.py#L280) also require an active `auto_enqueue = true` policy and a queued, unlanded parent. Each of the four rows above uses the same fixed Revision and automatic request. Two further histories verify explicit solo admission and a successful automatic retry after that release and a second publication. Both bundle readers check the exact outcome, including `ERR_AUTO_ENQUEUE_BLOCKED` on all three denials. Native operation 399 checks the signed cuts on both sides of each final decision.

The [WAL projection](runner/sqlite_permission.py#L241) tests 24 combinations of the three declarations, four exits and two releases. It checks rollback, reader isolation, restart, the admission counter and unrelated sites. [ParallelMergeTrainGraph.separateStop](specs/train/ParallelMergeTrainGraph.lean#L396) and [ParallelMergeTrainGraph.plainReturn](specs/train/ParallelMergeTrainGraph.lean#L407) cover both outcomes in the finite graph. [The replay guide](traces/README.md) identifies the corresponding witnesses.

## Retraction after erasure

[PS-WIRE-LOG-05](../docs/protocol-spec.md#L80) admits a solo Revert through three tests that can overlap. Release eligibility always loses the entire retracted interval. The dependency index loses either the target alone or the whole interval under the [precedence rule](#stable-precedence).

The [signed example](runner/retract_histories.py#L221) starts at the nine-frame prefix. Each row represents a different Change on `payroll/main`. A constant line separates the two edits in the same file.

| Landing ordinal | Change | First edit | Later edit |
| ---: | --- | --- | --- |
| 11 | `chg_cut0` | `left` | `back` |
| 14 | `chg_cut1` | `bad` | `back` |
| 17 | `chg_cut2` | `bad` | `R` |
| 20 | `chg_cut3` retracts 14 through 17 | `left` | `back` |

At ordinal 20 the candidate restores the Tree from 11. The exact inverse would keep `R`. Only the full rollback passes. At 21 a valid `RedactContent` retires the DataPack containing the file from 14 and authenticates the old directory with `RetiredWidx`. During the [second pass](../docs/protocol-spec.md#L61) the [reader](../docs/vectors/verify_ring0_vectors.py#L7163-L7186) can skip the inverse byte comparison because the recorded local erasure is strictly later. The inverse flag changes. The selected form stays a full rollback.

| Observation | Passing tests | Revision 17 eligible for Release | Revision 17 satisfies dependency |
| --- | --- | --- | --- |
| At ordinal 20 | 1 | No | No |
| Apply ordinal 21 to that state | 1 at the original decision | No | No |
| Rebuild through 21 from surviving Packs | 1 and 2 | No | No |

A child naming `chg_cut2` cannot enter the queue at either cut. The [signed journal queries](runner/retract_histories.py#L321) extend both branches through the dependent landing attempt. The selective inverse control keeps `R` and an independent path. In that case the child can enter and land before and after the erase. Both the full and payroll-filtered readers agree with the native evaluator at each cut.

The [M6 projection checks](runner/retract_histories.py#L181) exercise coordinate 33 on the same erasure frame. [ProjectionGuard.redaction](specs/rebuild/ProjectionGuard.lean#L171) and [ProjectionGuard.restart](specs/rebuild/ProjectionGuard.lean#L178) preserve it across a standalone tag 20 and a local restart. The [WAL test](runner/sqlite_permission.py#L343) rebuilds the two indices for six cases. A weakened control that uses inverse availability to choose the interval reproduces the former error.

## Stable precedence

Use the first matching row after verifying admissibility. A fix-forward match requires a target strictly earlier than the tip.

| Condition | Dependency removal | Release removal |
| --- | --- | --- |
| Shape 3. Distinct target and candidate Tree equals tip Tree | Target only | Full interval |
| Shape 1. Candidate Tree equals target’s base Tree | Full interval | Full interval |
| Shape 2. Exact clean inverse | Target only | Full interval |

The [installed reader](../docs/vectors/verify_ring0_vectors.py#L7186) uses `shape1_ok and not shape3_ok` for full dependency removal. [RevertShape.exclusive](specs/landing/RevertShape.lean#L29) and [DependencyCut.canonical](specs/train/DependencyCut.lean#L69) select one canonical form per admitted entry. [RevertShape.stable](specs/landing/RevertShape.lean#L65) shows that the inverse flag cannot affect removal. [RevertShape.erasureWitness](specs/landing/RevertShape.lean#L84) demonstrates the overlap using binary data.

[RetractionReplay.justified](specs/train/RetractionReplay.lean#L22) requires evidence for any loss of a previously available input. For the same signed Trees, with those bytes preserved or replaced by an authenticated later erasure, [RetractionReplay.replay](specs/train/RetractionReplay.lean#L92) preserves admission and priority. [RetractionReplay.everyPrefix](specs/train/RetractionReplay.lean#L107) relates the corresponding ledgers through every prefix and [RetractionReplay.queue](specs/train/RetractionReplay.lean#L116) gives the same Enqueue and landing decisions for the same queue inputs. [RetractionReplay.removed](specs/train/RetractionReplay.lean#L130) excludes a Change when all its earlier landings are in the removed interval and the window contains no reinstatement.

### Overlaps and compatibility

[Four signed cases](runner/retract_histories.py#L378) distinguish Revision identity from Tree equality. The dependent admission names the later Revision when there are two.

| Target and candidate | Passing tests | Dependency decision |
| --- | --- | --- |
| The target is the tip. It edited the Tree and the candidate keeps that edit. | None | Reject the retraction |
| The target is the tip. It retained its base Tree and the candidate keeps that Tree. | 1 | Remove the sole target |
| A later Revision retained the offending Tree. The candidate restores the earlier base Tree. | 1 and 2 | Remove the whole interval |
| A later Revision already restored the base Tree and the candidate keeps it. | 1, 2 and 3 | Remove only the target |

[RevertPoint.soloInverse](specs/landing/RevertPoint.lean#L246) and [RevertPoint.sameTip](specs/landing/RevertPoint.lean#L268) distinguish the two solo cases. [RevertShape.retainsFix](specs/landing/RevertShape.lean#L69) protects the later fix in the last row. The [queue graph](specs/train/ParallelMergeTrainMachine.tla) tests both overlap orders, including the control that incorrectly prioritizes rollback over an unchanged tip.

## MergeConflict after erasure

A queue eviction requires a live admission with the same number and the current BranchTip. [QueueJournal.eviction](specs/rebuild/QueueJournal.lean#L96), [EvictionProof.current](specs/train/EvictionProof.lean#L157) and [EvictionProof.snapshots](specs/train/EvictionProof.lean#L138) bind those checks to the disclosed slot, the queued Revision and the base, candidate and tip Trees. [EvictionProof.realPath](specs/train/EvictionProof.lean#L112) requires at least one divergent path. [MergeConflict.threeEntries](specs/train/MergeConflict.lean#L39) relates the Boolean comparisons to exact inequality of the decoded entries. Matching entries on any two sides exclude a conflict on that path even if bytes are missing.

| Three different entries | Result for this path |
| --- | --- |
| Any absence, non-regular entry, chunked input or mismatched executable mode | Conflict |
| Any unavailable version established by the authenticated inventory and local erasure | Conflict |
| All bytes available with the same mode | Conflict exactly when the metered merge fails |

[MergeConflict.exact](specs/train/MergeConflict.lean#L79) checks the clean case. [MergeConflict.emptyFile](specs/train/MergeConflict.lean#L90) separates a real empty file from missing bytes. [EvictionProof.complete](specs/train/EvictionProof.lean#L89) and [EvictionProof.inventory](specs/train/EvictionProof.lean#L75) require a local tombstone for a missing regular input. Either an earlier or a later erasure can explain unavailable bytes here. A selective inverse comparison has the stricter timing rule above. [MergeConflict.persistent](specs/train/MergeConflict.lean#L96) and [EvictionProof.stable](specs/train/EvictionProof.lean#L118) preserve a conflict when any subset of the payloads disappears with the required evidence. This is a one-way guarantee about prior evictions. It does not reconstruct the old bytes.

The [signed histories](runner/merge_conflict_vectors.py#L53) hold a conflict and its eviction fixed through one, two and three erasures. Other cases cover an earlier erasure, a real ChunkManifest, clean and identical edits, a stale tip and a stale admission. Operation 399 rejects missing openings and mismatched evidence histories. Operation 406 separately checks 15,872 path decisions. The [WAL test](runner/sqlite_permission.py#L429) distinguishes a missing Pack from a recorded erasure and checks the admission, expected Revision and tip in the removal transaction.

## Reproduce the signed cases

Run `python3 -B -m formal.runner.queue_exit_vectors` at the repository root for full and filtered replay. Run `python3 formal/check.py --sqlite-only` for the WAL comparisons. The full native run also checks the Lean decision procedures and the bounded state graphs.

## The two-slot frame

At the end of ordinal 13 in the [group history](runner/queue_exit_vectors.py#L102), Change X holds group G on `payroll/main` with admission 1. Change Y requests G on `payroll/next` with admission 2. A Repository cannot have two active members of G. Every row below starts from that same cut.

| Proposed suffix | Full reader | Payroll view |
| --- | --- | --- |
| 14 withdraw X and enqueue Y, either order | Reject the conflicting footprints | Reject the conflicting footprints |
| 14 enqueue Y alone | Reject duplicate membership | Reject duplicate membership |
| 14 withdraw X, then 15 enqueue Y | Accept both | Accept both |

[GroupReservation.selectors](specs/train/GroupReservation.lean#L80) rules out both simultaneous orders. [GroupReservation.mismatch](specs/train/GroupReservation.lean#L86) retains the serial example explaining why an implementation that consults a changing queue would disagree. [GroupReservation.nextFrame](specs/train/GroupReservation.lean#L88) covers the fresh check after withdrawal.

## Indirect ancestor reads

The [dependency history](runner/queue_exit_vectors.py#L214) uses one branch and no group. Enqueue X, B depending on X, then C depending on B. Withdraw X. At ordinal 18, B and C remain. Re-admitting X with parent C would close the cycle X → C → B → X.

Clearing B’s approvals would shorten the walk. The signed pair in ordinal 19 fails in either order. Both readers detect the sequence conflict before applying either slot. Clearing B in 19 and admitting X in 20 succeeds. [DependencyReservation.selectors](specs/train/DependencyReservation.lean#L117) and [DependencyReservation.mismatch](specs/train/DependencyReservation.lean#L120) distinguish the admission rule from the two serial walks.

## A single local reservation for both cases

[PS-MUT-00](../docs/protocol-spec.md#L134-L137) gives Enqueue a write on `RepoQueueSeq(repo_id)`. Publication, Abandon, WithdrawApprovals, Withdraw, EvictToNeedsRepair and CommitLanding read the same key. Two such readers can still batch when their other footprints permit it. An otherwise unrelated Enqueue in that Repository must wait for another frame.

- **Raw entries.** [QueueSequence.enter](specs/journal/QueueSequence.lean#L39), [QueueSequence.edit](specs/journal/QueueSequence.lean#L47), [QueueSequence.lifecycle](specs/journal/QueueSequence.lean#L57), [QueueSequence.pop](specs/journal/QueueSequence.lean#L71), [QueueSequence.evict](specs/journal/QueueSequence.lean#L79) and [QueueSequence.land](specs/journal/QueueSequence.lean#L87) derive the access from each variant. [QueueSequence.separated](specs/journal/QueueSequence.lean#L126) excludes an Enqueue paired with a reader in either order, with arbitrary other slots before, between and after them.
- **Other Repositories.** Collect consumed group IDs from the pre-frame rows of all disclosed landing items. [QueueKeys.consumed](specs/access/QueueKeys.lean#L107) and [QueueKeys.orderFree](specs/access/QueueKeys.lean#L114) reject a same-frame Enqueue naming any of those groups. [QueueLineage.spentForever](specs/train/QueueLineage.lean#L105) retains consumption through retraction. The native tests permute both landings with the new admission.
- **Arbitrary prefixes of a permutation.** [QueueAdmissionFence.stable](specs/train/QueueAdmissionFence.lean#L90) preserves the freshness predicate for a compatible block. [QueueAdmissionFence.projected](specs/train/QueueAdmissionFence.lean#L177) and [QueueAdmissionFence.anyOrder](specs/train/QueueAdmissionFence.lean#L211) apply it after any selection of earlier siblings. [QueueAdmissionFence.shared](specs/train/QueueAdmissionFence.lean#L128) preserves the read-only sharing of the sequence reservation.

## Durable MergeTrain authority

The permanent log determines which Revision the Writer may land. Ring 1 chooses the lane, priority, window size and retry schedule.

- **Local removal.** [QueueAuthority.permission](specs/train/QueueAuthority.lean#L60) and [QueueBook.noAutoWithdrawal](specs/train/QueueBook.lean#L120) require a caller for Withdraw. [QueueAuthority.untouched](specs/train/QueueAuthority.lean#L65) and [QueueBook.retainedChild](specs/train/QueueBook.lean#L116) preserve the other rows. A child may wait for a parent without losing its own admission.
- **Stopping and resuming.** Withdrawal, eviction and clearing approvals while queued set `auto_enq_blocked` at that site. [QueueStop.clearWhileQueued](specs/train/QueueStop.lean#L87), [QueueStop.forbidden](specs/train/QueueStop.lean#L104) and [QueueStop.writerRevision](specs/train/QueueStop.lean#L233) cover that stop across intervening events. Caller Enqueue, caller publication and landing reset it. [Declared constraints](#constraints-after-a-fix) survive publication. [QueueRevocation.reentry](specs/train/QueueRevocation.lean#L119) separately requires a current admission for autonomous landing.
- **Autonomous admission.** [QueueOrigin.writerEdge](specs/train/QueueOrigin.lean#L70) opens the predecessor from the authenticated RevisionHeader. [QueueOrigin.complete](specs/train/QueueOrigin.lean#L81) and [QueueOrigin.allBases](specs/train/QueueOrigin.lean#L107) cover the contiguous Writer chain through the first caller Revision. Every non-null base on that walk must have landed. [QueuePermit.mandatory](specs/train/QueuePermit.lean#L114) includes policy enablement, solo admission, status and both stops.
- **Current heads.** [QueueAuthority.anyHead](specs/train/QueueAuthority.lean#L89) and [QueueAuthority.mixed](specs/train/QueueAuthority.lean#L96) protect a landed head even with divergent siblings. [QueueAuthority.followup](specs/train/QueueAuthority.lean#L92) permits an unlanded replacement to remain actionable. [QueueLineage.abandonedFollowup](specs/train/QueueLineage.lean#L96) preserves the earlier live prerequisite when that replacement is abandoned. [QueueAuthority.evidence](specs/train/QueueAuthority.lean#L142) requires a logged approval of the current head after the clearing cut to restore Approved.
- **Landing permission.** [DelegationCut.actorRevoked](specs/access/DelegationCut.lean#L181) checks every token actor, including parent agents and unenrolled handles. [QueueKeys.lineage](specs/access/QueueKeys.lean#L126) and [QueueKeys.roleRead](specs/access/QueueKeys.lean#L156) preserve the initiating credentials and sponsor role reservation. [QueuePermit.checked](specs/train/QueuePermit.lean#L67), [QueuePermit.roleAtLanding](specs/train/QueuePermit.lean#L75) and [QueuePermit.demoted](specs/train/QueuePermit.lean#L90) require live credentials and a qualifying sponsor grant for the autonomous landing of a caller admission. [QueueSequence.credentialFence](specs/journal/QueueSequence.lean#L132) excludes conflicting same-frame edits.
- **Co-landing.** [QueueCohort.agile](specs/train/QueueCohort.lean#L78) and [QueueCohort.canonical](specs/train/QueueCohort.lean#L84) bind each opening to the member algorithm and its complete encoded digest. [QueueCohort.ordered](specs/train/QueueCohort.lean#L107) and [QueueCohort.sameInput](specs/train/QueueCohort.lean#L136) give the same sorted group input under every permutation, even for mixed digest widths. [QueueCohort.exactRoster](specs/train/QueueCohort.lean#L160) checks the roster against the signed commitment at the declared hash interface. A filtered reader relies on the Writer’s attestation for withheld members.
- **Replay.** [TrainReplay.frozen](specs/rebuild/TrainReplay.lean#L51), [TrainReplay.admission](specs/rebuild/TrainReplay.lean#L67) and [TrainReplay.landing](specs/rebuild/TrainReplay.lean#L95) connect these checks to the pre-frame state. [QueueStop.visibleOnly](specs/train/QueueStop.lean#L165), [QueueStop.resume](specs/train/QueueStop.lean#L177), [TrainReplay.projection](specs/rebuild/TrainReplay.lean#L105) and [QueueJournal.restart](specs/rebuild/QueueJournal.lean#L171) cover disclosure and restart. The [SQLite checks](runner/sqlite_permission.py) exercise persistent stops, reauthorization, revoked credentials and live parents. S06 and X01 describe admitted prefixes. They do not certify every rejection path in a separate reader.

### Caller and dependency projection

[QueueDisclosure.batch](specs/journal/QueueDisclosure.lean#L119) derives the exact admission credentials from the checked frame selectors, the public pre-frame issuer registry and the local slots. [TrainView.bundle](specs/rebuild/TrainView.lean#L40) connects this result to the disclosed cells of an authenticated bundle. [TrainView.resume](specs/rebuild/TrainView.lean#L230) covers every split of the prefix. [TrainView.live](specs/rebuild/TrainView.lean#L150) and [TrainView.admission](specs/rebuild/TrainView.lean#L212) preserve live parent decisions and automatic admission under the same policy inputs and corresponding header openings. [TrainView.atCut](specs/rebuild/TrainView.lean#L180) combines parent and credential decisions for any reachable prefix and the same global denials. A comparison at one prefix uses the same admitted retraction classifications in both views. The canonical classification is preserved through erasure under the same signed Tree identities.

Native operation 399 keeps both the full state and a separately updated local queue and credential list. [TrainView.compared](specs/rebuild/TrainView.lean#L267) proves equality at each accepted prefix. [TrainView.accepted](specs/rebuild/TrainView.lean#L280) proves that the paired evaluator cannot accept a frame history rejected by the full queue fold. The global control observations and the separate business predicates remain explicit inputs. [TrainView.sameHistory](specs/rebuild/TrainView.lean#L307) binds the erasure evidence for each retraction and MergeConflict eviction to all signed frames of that replay. The [signed queue history](runner/retract_histories.py#L321) compares admission and landing before and after the erase. Missing openings, longer journals and different bytes in an equal-length suffix must fail.

## Candidate branch at Enqueue

The [signed policy cases](runner/policy_vectors.py#L428) start before any branch tip exists. The acme candidate in frame 4 names only `main`. In frame 6 both the full and acme-filtered readers accept `main` and reject `unconfigured` with `ERR_UNCONFIGURED_BRANCH`. Both names pass on the payroll BootstrapPolicy control. This closes the earlier reader difference.

[EnqueuePolicy.anchored](specs/train/EnqueuePolicy.lean#L78) connects the request to its opened RevisionHeader, Repository, Change, root Tree and policy files. [EnqueuePolicy.dual](specs/train/EnqueuePolicy.lean#L27) and [EnqueuePolicy.rejected](specs/train/EnqueuePolicy.lean#L95) require branch coverage under each non-bootstrap policy. Operation 389 includes missing openings and mismatched TOML. [PolicyDocument.bareDriver](specs/landing/PolicyDocument.lean#L83) requires an executable when the source supplies a bare digest. [PolicyDocument.tableDriver](specs/landing/PolicyDocument.lean#L87) requires the explicit typed flag. The SQLite check verifies that a refusal consumes no admission number.

## Reference verifier differences

**The checked cases show zero reference differences.** The disclosed-slot and exact inverse examples remain regression tests. The full and filtered views agree on duplicate admission, release, constraints, rollback and conflict eviction. The independent restack examples also agree with the pinned reader.

### Filtered frame with two visible queue entries

Drop group G from the [two-slot case](runner/queue_exit_vectors.py#L102). Withdraw X on `payroll/main` and enqueue Y on `payroll/next`. The [visible-entry check](../docs/vectors/verify_ring0_vectors.py#L5280) rejects both orders on the shared sequence in the full and filtered views. Hidden slots cannot excuse a visible overlap.

The independent tests require the same rejection reason in both views, with the slot numbers reversed when appropriate. [QueueAdmissionFence.projected](specs/train/QueueAdmissionFence.lean#L177) preserves the visible restriction.

### Exact inverse with a later clean line

The [signed comparison](runner/retract_histories.py#L107) adds an independent note at the tip. Retaining it excludes a full rollback. The original, prior and tip contents must merge exactly when all bytes are available.

| Candidate at frame 20 | Rule and Lean | Both readers |
| --- | --- | --- |
| Restore the entire pre-change Tree and remove the note | Shape 1 | Accept |
| Keep the note, undo only the offending edit and retain the independent later line | Shape 2 | Accept |
| Keep the note but replace the file with its earlier contents, losing the later line | No matching form | Reject |
| Keep the exact tip Tree for a distinct earlier target | Shape 3 | Accept |
| Supply a manual resolution of a conflicting edit without either exact Tree match | No matching form | Reject |

[RevertPoint.exactMerge](specs/landing/RevertPoint.lean#L156) binds the available input bytes to the metered inverse. [RevertEvidence.conflict](specs/landing/RevertEvidence.lean#L124) rules out a conflicting merge. The signed controls cover LF and CRLF, and the [independent byte grid](runner/revert_vectors.py) checks 7,314 exact decisions.

## Retraction and policy cuts

All three forms use the contiguous base lineage from the offending Revision through the current tip. [ReleaseLineage.fork](specs/releases/ReleaseLineage.lean#L73) and [ReleaseLineage.withdrawn](specs/releases/ReleaseLineage.lean#L116) check inherited history and withdrawn eligibility. The two-endpoint form requires more than 65,536 tips. [DependencyCut.twoIndices](specs/train/DependencyCut.lean#L134) distinguishes the two kinds of removal.

[RevertPoint.forms](specs/landing/RevertPoint.lean#L75) proves the exhaustive alternatives. [RevertPoint.progress](specs/landing/RevertPoint.lean#L104) excludes an empty original delta from Shape 2. [RevertPoint.untouched](specs/landing/RevertPoint.lean#L116) preserves unrelated paths and [RevertPoint.fixForward](specs/landing/RevertPoint.lean#L133) preserves an existing clean repair. [RevertPoint.modeConflict](specs/landing/RevertPoint.lean#L141) and [RevertPoint.intermediate](specs/landing/RevertPoint.lean#L147) enforce the non-chunked regular-file and matching-mode restrictions for a path modified by both edits. [RevertPoint.forward](specs/landing/RevertPoint.lean#L94) requires a distinct target for Shape 3.

The initial landing establishes a primary branch. [RootAction.primary](specs/access/RootAction.lean#L118), [ControlAccess.selectPrimary](specs/journal/ControlAccess.lean#L96) and [BranchProtection.selected](specs/landing/BranchProtection.lean#L84) require administrator authority, a landed target and the branch-tip reservation for a subsequent selection. A signed administrator command to an existing branch succeeds. The [journal cases](runner/journal_vectors.py) reject an unknown branch and a non-administrator.

[PolicyAdmission.onlyDraft](specs/landing/PolicyAdmission.lean#L57) confines the publication exception to a Wip checkpoint. Enqueue always checks both policy representations. [PolicyDocument.declares](specs/landing/PolicyDocument.lean#L332), [PolicyDocument.priorOpening](specs/landing/PolicyDocument.lean#L338) and [PolicyDocument.omitted](specs/landing/PolicyDocument.lean#L342) check explicit allowed environments, a digest or command and defaults from the prior CheckSpec. The [signed policy cases](runner/policy_vectors.py) exercise missing checks, omitted defaults, driver tables and TOML version boundaries. The native predicate consumes the typed parse result. The reference tests exercise the source parser.

## Frame admission and recovery

[PS-MUT-00](../docs/protocol-spec.md#L134) specifies pairwise read and write conflicts on one cut. The Receipt wildcard excludes a passing insertion during an eviction scan. Retractions write the taint key even with no named scopes. A standalone consumer reads its branch tip. A holder-issued child inherits the nearest enrolled TokenIssuer. See [FrameSelectors.insertFenced](specs/journal/FrameSelectors.lean#L131), [JobAccess.protectedScan](specs/journal/JobAccess.lean#L92), [WorkAccess.releaseCut](specs/journal/WorkAccess.lean#L152), [WorkAccess.downstream](specs/journal/WorkAccess.lean#L225) and [IssuerPath.total](specs/access/IssuerPath.lean#L59).

**Module replay and external attempts.** [PS-WIRE-LOG-06](../docs/protocol-spec.md#L81) now uses the same `Idem(scope, actor_or_node, idem_key)` at admission and replay. [WorkAccess.moduleActor](specs/journal/WorkAccess.lean#L174) and [ModuleReplay.protectedCell](specs/journal/ModuleReplay.lean#L125) check this. [EffectJournal.conflictAcrossAttempts](specs/jobs/EffectJournal.lean#L139) reserves one logical operation key even when dispatch attempts differ. Settlement resolves the key through the earlier dispatch. [WorkAccess.projectedScan](specs/journal/WorkAccess.lean#L79) protects a projected landing from any simultaneous operation or irreversible-state update in the Repository. An irreversible record with a Release ID also reads that Release.

[EffectBatch.serialOrder](specs/jobs/EffectBatch.lean#L88) and [EffectBatch.future](specs/jobs/EffectBatch.lean#L110) prove that permutations of independent events pass serially and admit the same future decisions. [EffectBatch.restart](specs/jobs/EffectBatch.lean#L191) derives `dispatch < NeverStarted < retry` from each earlier same-operation dispatch after checking the checkpoint against its prefix. [Operation 372](runner/ORACLE.md) covers 65 frame and restore cases. It assumes authenticated settlement evidence at the corresponding cut.

**Updated read selectors.** Every token link reads both `Principal` and `GlobalId` for its actor, including an absent actor. A new-branch landing reads the Repository-wide branch-tip wildcard. A withdrawal reads its branch queue and writes its Change. See [CallerEvidence.actorReservation](specs/access/CallerEvidence.lean#L84), [WorkAccess.newBranchCut](specs/journal/WorkAccess.lean#L113) and [WorkAccess.queuedWithdrawal](specs/journal/WorkAccess.lean#L204).

## Inventory and frame capacity

[PS-CORE-03](../docs/protocol-spec.md#L35) and [PS-WIRE-REL-01](../docs/protocol-spec.md#L95) require full and filtered preflight. The former overflow case remains a rejection test for a planner that measures only the full inventory. It explains why the filtered test matters.

**Removing a row changes the boundary.** Start with one foreign Pack row of 198 bytes, one local row of 206 bytes, then 65,535 local rows of 209 bytes. All redactions belong to the local Repository and use 47 bytes each. The filter removes the 198-byte row and pulls the next 209-byte row into page zero. The first column grows by 11 bytes.

| Page zero | Pack rows | Redactions | Retired references | Encoded bytes |
| --- | ---: | ---: | ---: | ---: |
| Full view | 65,536 | 65,536 | 0 | 16,777,216 |
| Filtered, trying the same counts | 65,536 | 65,536 | 0 | 16,777,227 |
| Filtered, greedy cut | 65,536 | 65,535 | 0 | 16,777,178 |

The two-byte change in the redaction array header accounts for the rest of the 49-byte drop. The remaining 38 bytes cannot hold a 160-byte retirement. [InventorySubset.rows](specs/portable/InventorySubset.lean#L31) and [InventorySubset.boundary](specs/portable/InventorySubset.lean#L36) establish the encoded lengths. The [physical check](runner/scenario_vectors.py) builds and decodes five real Packs, including a 256-entry DataPack and the TreePack that holds its retired directory. It measures the three Pack row widths above, a 207-byte archive row, a 160-byte retirement and all 256 redaction rows. The optional [literal fixture](runner/scenario_vectors.py) serializes these three first pages with two independent encoders.

Set the redaction total to the permitted `2^32`. There are exactly 65,536 full redaction columns of 65,536 rows each. Include 16,777,216 retired references and the same number of archive TreePacks. This allows one 13,568-byte directory per retirement of a 256-entry DataPack. Later pages have at most one remaining 209-byte row and otherwise at most 207 bytes per Pack. Each can take all remaining redactions up to the per-column maximum and at least 818 references until those run out. [InventorySubset.archival](specs/portable/InventorySubset.lean#L44), [InventorySubset.later](specs/portable/InventorySubset.lean#L56), [InventorySubset.finished](specs/portable/InventorySubset.lean#L88) and [InventorySubset.full](specs/portable/InventorySubset.lean#L66) check those simultaneous budgets.

The filtered view loses one redaction slot on page zero. Even with maximum occupancy thereafter it can encode only `65,535 + 65,535 × 65,536 = 4,294,967,295` redactions. Page 65,537 is mandatory. [InventorySubset.repacked](specs/portable/InventorySubset.lean#L100) and [InventorySubset.rejected](specs/portable/InventorySubset.lean#L113) establish that no permitted tail recovers the lost slot. This is a counterexample to the **capacity implication** at the level of legal row widths and counts. The [scale test](runner/scenario_vectors.py) executes both greedy schedules over run lengths. It does not construct a four-billion-row signed journal.

**Adopted rule.** Sort active Packs by physical key. Keep redactions and retired references in journal order. Fill each page in column order with the 65,536-row and 16,777,216-byte caps. Apply the 65,536-page test to the full inventory and every affected filter. [InventoryCut.unchanged](specs/portable/InventoryCut.lean#L130) permits reuse of a previous plan only when all three selected sequences agree.

**Frame budget.** Check the bare frame and its all-disclosed stream encoding, each named scope and the distinct all-foreign class. Each disclosed slot adds two bytes. A short omitted slot can also grow when replaced by a commitment. [ProjectionBudget.unfiltered](specs/portable/ProjectionBudget.lean#L96) and [ProjectionBudget.mustCountStubs](specs/portable/ProjectionBudget.lean#L139) isolate the length arithmetic. [ProjectionBudget.complete](specs/portable/ProjectionBudget.lean#L57) and [ExportAdmission.allFrames](specs/rebuild/ExportAdmission.lean#L54) cover the possible filters, including Repositories created after an earlier frame.

## Approval, policy and direct restack

### Shared restack budgets

[PS-CORE-03](../docs/protocol-spec.md#L42) and [PS-MUT-LAND-01](../docs/protocol-spec.md#L150) assign two counters to one nontrivial merge. Stripping the common prefix and suffix leaves a pair of line sequences. An empty side needs no anchor scan. [MyersBudget.smallMiddle](specs/landing/MyersBudget.lean#L246) shows that up to 128 lines in total consume no Patience visits. Larger nonempty pairs require a scan. Charge the sum of both lengths **before** finding anchors. [MyersBudget.paidFallback](specs/landing/MyersBudget.lean#L257) keeps that charge even when none exist. The Patience limit is 1,048,576 line visits.

Myers takes over on gaps without anchors. It spends one unit per frontier point and per matched snake line, including the complete final wave. [MyersCost.quadratic](specs/landing/MyersCost.lean#L51) explains why the separate 262,144-unit limit matters. The counters cover these line operations. They exclude wall time, byte comparisons, prefix and suffix stripping, and subsequent hunk processing.

[MyersBudget.shared](specs/landing/MyersBudget.lean#L213) composes the recursive partitions from left to right. [MyersBudget.matchCost](specs/landing/MyersBudget.lean#L331) relates successful execution to the unmetered matching pairs and the exact sum of scan lengths. [MyersBudget.clean](specs/landing/MyersBudget.lean#L379) threads both remaining amounts from the first alignment into the second. [MyersBudget.patienceExhausted](specs/landing/MyersBudget.lean#L241) rejects an unaffordable scan. [MyersBudget.mergeExhausted](specs/landing/MyersBudget.lean#L427) rejects a combined overrun even when each side fits in isolation. [MyersBudget.transfer](specs/landing/MyersBudget.lean#L401) and [MyersBudget.noApproval](specs/landing/MyersBudget.lean#L440) preserve the underlying merge result on success and preserve rejection on conflict. After the three equality shortcuts, [MyersBudget.binaryConflict](specs/landing/MyersBudget.lean#L450) and [MyersBudget.nontrivial](specs/landing/MyersBudget.lean#L460) require bounded, non-NUL inputs.

The [nested cases](runner/restack_vectors.py#L528) expose one new unique line per level. Each level scans `6k + 262` lines and the final disjoint gap scans another 260. The [independent count](runner/restack_vectors.py#L511) for depth `n` is `3n² + 265n + 260`. These counts describe the complete alignment. Failed runs stop before the first unaffordable scan.

| Input | Required Patience visits | Required Myers units | Result |
| --- | ---: | ---: | --- |
| 500 levels | 882,760 | 37,191 | Merge |
| 1,000 levels | 3,265,260 | 40,191 | Reject |
| 398 and 353 levels on opposite sides, one extra line | 1,048,575 | 72,892 | Merge |
| Same, two extra lines | 1,048,576 | 72,897 | Merge |
| Same, three extra lines | 1,048,577 | 72,903 | Reject |

The [reference check](runner/restack_vectors.py#L572) reruns both single-sided examples with exactly enough fuel and with one fewer Patience visit. The [native oracle](runner/ORACLE.md) keeps the existing operation 374 response. Only remaining Myers units are returned. Both operations 354 and 374 return null on exhaustion.

**Markdown paths.** [ProseGuard.nonemptyStem](specs/landing/ProseGuard.lean#L31) excludes a bare `.md` filename. [ProseGuard.protectedSegment](specs/landing/ProseGuard.lean#L37) rejects a folded `agents`, `claude`, `gemini`, `skill`, `copilot` or `cursor` prefix followed by any suffix ending in `.md` in any segment. [Operation 353 controls](runner/restack_vectors.py#L395) cover parent names such as `CLAUDE.md/sub/readme.md` and nearby allowed paths such as `doc/claude.md.in/sub/ok.md`.

**External effects.** Even an empty residual must pass [CarryAudit.complete](specs/landing/CarryAudit.lean#L59). A logged irreversible path or an unlinked external dispatch bars reuse. [TierThree.stopped](specs/landing/TierThree.lean#L117) discharges only the exact attempt with a NeverStarted settlement. [TierThree.replacement](specs/landing/TierThree.lean#L113) and [TierThree.unknown](specs/landing/TierThree.lean#L120) retain the obligation for an unlinked replacement.

**Lockfile evidence.** The prior, approved, base and candidate graphs each commit the blob at their own Tree path or state absence. [VerifiedRestack.fourRoles](specs/landing/VerifiedRestack.lean#L75) and [LockGraphs.atRole](specs/landing/LockGraphs.lean#L77) check each role before [LockTier.discharged](specs/landing/LockTier.lean#L130) confines both workspace and external nodes to the approved and base union. Source parser conformance remains a Stage 2 task. [Reference comparisons](runner/restack_vectors.py) also cover 8,103 metered cases, 1,148 alignments, 3,651 merges and 846 Markdown decisions.

**Approval provenance.** The 12-field record binds the target Branch. [EntryLinks.approvalBinding](specs/records/EntryLinks.lean#L193) and [ReviewHistory.named](specs/landing/ReviewHistory.lean#L119) check it against landing and policy. [ApprovalTrail.ancestor](specs/landing/ApprovalTrail.lean#L100) and [ReviewHistory.ancestor](specs/landing/ReviewHistory.lean#L44) exclude contributing authors, Sponsors and their token lineages. [DelegationCut.noImpersonation](specs/access/DelegationCut.lean#L166) checks all actors. [PairedApproval.priorOrLive](specs/landing/PairedApproval.lean#L140) and [PairedApproval.noRevival](specs/landing/PairedApproval.lean#L82) allow the expiry exception for an exact earlier logged approval while rechecking revocation and live roles. An inline approval cannot claim that earlier cut. [ReviewHistory.withdrawnCut](specs/landing/ReviewHistory.lean#L149) and [ReviewHistory.noReuse](specs/landing/ReviewHistory.lean#L89) check both the clock and ordinal of the latest clearing. [SQLite tests](runner/sqlite_queue.py) include a same-tick withdrawal.

**Primary policy.** [BranchProtection.latest](specs/landing/BranchProtection.lean#L106) tracks the most recent explicit selection after initialization. [BranchProtection.onlyPrimary](specs/landing/BranchProtection.lean#L111) excludes stale secondary cuts. [BranchProtection.noDowngrade](specs/landing/BranchProtection.lean#L180) requires preservation of the active primary rules when a new branch is created. [PolicySource.exactField](specs/landing/PolicySource.lean#L46), [PolicyDocument.specification](specs/landing/PolicyDocument.lean#L313) and [PolicyAdmission.mandatory](specs/landing/PolicyAdmission.lean#L85) check declarations, CheckSpec and both physical copies. [FirstLanding.commentOnly](specs/landing/FirstLanding.lean#L101) permits comments with no semantic change.

**Waivers.** [WaiverEvidence.qualified](specs/landing/WaiverEvidence.lean#L130) and [WaiverEvidence.scope](specs/landing/WaiverEvidence.lean#L148) distinguish base checks from downstream Repository, branch and Check triples. The four-field waiver record and nine-field command bind both lists to the same decision. Operations 275 and 350 cover role and consumer combinations. Operations 375, 388 and 389 cover normalized declarations and their admission.

## Projection and replay boundaries

**Verified inventory rule.** [InventoryCut.projected](specs/portable/InventoryCut.lean#L102) proves equality to the exact selected subsequence of each full column, including order. [InventoryCut.included](specs/portable/InventoryCut.lean#L107) checks the owner of every projected row. [InventoryCut.unchanged](specs/portable/InventoryCut.lean#L130) permits reuse when all three selected sequences agree. [InventoryCut.everyCut](specs/portable/InventoryCut.lean#L162), [InventoryCut.restart](specs/portable/InventoryCut.lean#L168) and [InventoryCut.exported](specs/portable/InventoryCut.lean#L174) preserve the bound across each accepted prefix and a validated checkpoint. These results assume the post-state roster and ordered input rows came from the same authoritative fold. [Oracle operation 371](runner/ORACLE.md) compares 297 signed plans with the SQLite inventories at all 78 nonempty prefixes. The 167 rejection cases include equal-width substitutions, omissions, duplication and reordering.

**From signed frame to export cut.** [Operation 373](runner/ORACLE.md) rebuilds the roster and inventory directly from the ordered frames. It sorts active Pack keys and preserves the reference exporter's journal order for redactions and retirement rows. [InventoryFold.preFrame](specs/portable/InventoryFold.lean#L102) and [InventoryFold.noReuse](specs/portable/InventoryFold.lean#L111) require an exact pre-frame reference and prevent reuse of its physical address. [InventoryFold.historyOrder](specs/portable/InventoryFold.lean#L138) preserves the append order. The [SQLite comparison](runner/sqlite_core.py) cross-checks each tuple by ordinal, slot and position within its list. It includes a fixture with 256 deliberately reversed digests and five retirements under keys in a different order.

[AdmissionView.sameFrame](specs/rebuild/AdmissionView.lean#L190) checks the Merkle commitments, writer, clock, footprints, job guards, frame budgets and exact inventory on one input. [AdmissionView.atPrefix](specs/rebuild/AdmissionView.lean#L173) and [AdmissionView.recovery](specs/rebuild/AdmissionView.lean#L180) preserve the admission guards at every committed prefix and a validated checkpoint. The five histories give 83 cuts including the empty ones. The oracle compares every cut to a separate SQLite replay and runs 49 rejection probes, including a stale inventory, missing scope and altered settlement.

**From signed controls to Runner evidence.** [Operation 376](runner/ORACLE.md) takes raw frame bytes, primitive observations, Pack member openings and inventory pages. [AuthorizedView.oneFrame](specs/rebuild/AuthorizedView.lean#L68) checks the Writer, active keys, clock voters, grants and settlement signatures against the pre-frame authorities. The same frame can commit a Repository’s first scope seed inside its signed creation command. [AuthorizedView.rosterAt](specs/rebuild/AuthorizedView.lean#L103) checks that the post-frame seeds cover exactly the current Repository roster. [AuthorityPrefix.issuedOnce](specs/access/AuthorityPrefix.lean#L102) and [ControlPrefix.authenticated](specs/access/ControlPrefix.lean#L148) bind permanent key history and command authority. [ControlPrefix.newAdmin](specs/access/ControlPrefix.lean#L166) requires a live signing key after each update. [PrefixJobs.inspected](specs/jobs/PrefixJobs.lean#L131) and [PrefixJobs.earlier](specs/jobs/PrefixJobs.lean#L147) bind the signed settlement to the Runner grant and dispatch history. [RetryProvenance.afterRestart](specs/jobs/RetryProvenance.lean#L154) locates the actual signed NeverStarted slot in that same prefix between the dispatch and its retry, including after validated checkpoint recovery.

[AuthorizedView.samePrefix](specs/rebuild/AuthorizedView.lean#L142) and [AuthorizedView.recovery](specs/rebuild/AuthorizedView.lean#L136) preserve those checks. Across the same 83 SQLite cuts the test compares active and historical key ownership, cursor, writer, Repository names and dispatch, settlement and inventory counts. The 320 rejection cases cover missing and altered records, absent primitive observations, negative signature results and broken prefix order. The empty SQL cursor reserves epoch 1 for initialization. The pre-genesis oracle uses zero and neither view has a Writer.

[ExportAdmission.throughout](specs/rebuild/ExportAdmission.lean#L87) and [ExportAdmission.reopen](specs/rebuild/ExportAdmission.lean#L94) combine those guards with all-frame size coverage and the roster-indexed capacity result. They establish that the encoded exports fit. The disclosed-queue argument above separately establishes local content agreement.

[Operation 392](runner/ORACLE.md) compares 41 committed fields against independently derived append or runtime effects. [ProjectionGuard.appendEvents](specs/rebuild/ProjectionGuard.lean#L162) proves that both length projections change. [ProjectionGuard.unrelated](specs/rebuild/ProjectionGuard.lean#L157) and [ProjectionGuard.runtimePreserves](specs/rebuild/ProjectionGuard.lean#L140) prove stuttering outside the allowed writes. [ProjectionGuard.path](specs/rebuild/ProjectionGuard.lean#L136) instantiates the product simulation for this effect relation. A footprint test alone cannot validate a domain action. The queue checks above derive the next local observations from the pre-frame rows and visible commands. The separate domain guards in [the register](COVERAGE.md) define the specification interfaces. No correspondence to an implementation is claimed.

[FiniteGraph.paths](specs/rebuild/FiniteGraph.lean#L77), [TraceSpec.reverse](specs/rebuild/TraceSpec.lean#L117) and the [trace corpus](traces/README.md) check the configured finite instances and observation rules. Each full traversal exercises 16,457 states and 42,570 changing edges, summed over eight distinct model graphs. These counts measure the bounded instances.

## Other checked boundaries

**Publication.** [SubmitJoin.parentProtection](specs/integration/SubmitJoin.lean#L149) and [ParentLane.retained](specs/integration/ParentLane.lean#L96) require each path outside the delegated lane to match the new base if no parent changed it, or to agree with the clean projection of each modifying parent from its own base. [ParentLane.eligible](specs/integration/ParentLane.lean#L22) restricts that set to consumed expected heads that have never landed, including checking retracted landings. [SubmitJoin.sourceBefore](specs/integration/SubmitJoin.lean#L181) checks a prior authenticated copy source. A copy changes the destination. It need not write the source. [WriterPublication.single](specs/integration/WriterPublication.lean#L113), [WriterPublication.repeats](specs/integration/WriterPublication.lean#L128) and [WriterPublication.allFiles](specs/integration/WriterPublication.lean#L148) bind the original Intent, recomputed restack or evidenced regeneration.

**Environment redaction.** [EnvironmentReplay.live](specs/checks/EnvironmentReplay.lean#L95) checks current normalized map equality. [EnvironmentReplay.historical](specs/checks/EnvironmentReplay.lean#L137) and [EnvironmentReplay.erasedLater](specs/checks/EnvironmentReplay.lean#L66) distinguish later erasure from a missing live opening. An opening must already have been authorized at the decision cut. Later supply alone cannot establish that membership. The historical exception requires authenticated prior membership and a subsequent tombstone.

**S04 and V01.** [PS-WIRE-TREE-02](../docs/protocol-spec.md#L86) now orders encoded RepoPath keys across every page. [ChangePages.globalPaths](specs/changes/ChangePages.lean#L114) and [ChangeLimit.greedyUpper](specs/changes/ChangeLimit.lean#L164) connect the order, count and byte caps. [ChangeLimit.tight](specs/changes/ChangeLimit.lean#L200) proves the 26-page maximum. Two separately materialized million-change fixtures require 18 and 26 pages respectively. [PublicationState.ordinary](specs/integration/PublicationState.lean#L95) and [PublicationState.collapse](specs/integration/PublicationState.lean#L98) reserve consumption of multiple live heads for HeadReconcile, permit extra parents and derive the correct status from the resulting head count. The [signed branch probes](runner/branch_vectors.py) also check the pre-append retraction span and the strict boundary for two-endpoint compression.

The Tree charge counts every expanded path and directory, including 32 bytes per directory. [TreeCatalog.inlineBytes](specs/changes/TreeCatalog.lean#L37) and [TreeLimit.directories](specs/changes/TreeLimit.lean#L44) cover the entry formulas. For the repeated-subtree fixture, increasing the directory name from 145 to 146 bytes moves the charge from 267,723,808 to 268,903,456 and crosses the 256 MiB threshold. [ScopeLimit.covers](specs/scopes/ScopeLimit.lean#L141) uses the corrected charge. [Unicode parity](runner/unicode_data.py) compares the pinned function with the simple-fold table at all 1,114,112 code points, keeping `ß` distinct from `ss`.

**S05.** [PS-WIRE-TOK-02](../docs/protocol-spec.md#L74) limits one redaction to 256 targets, 64 replacements and 256 retirements. Under the maximum name, digest and integer widths, [WireCapacity.layout](specs/compaction/WireCapacity.lean#L74) and [WireCapacity.commandBound](specs/compaction/WireCapacity.lean#L87) give at most 162,992 bytes of `cmd_cbor`. The measured high-width fixture uses 161,695 bytes. Both are below the 262,144-byte command limit. The frame also carries repeated votes and signatures. [WireCapacity.frameRoom](specs/compaction/WireCapacity.lean#L107) and [RewriteAdmission.beforeUpload](specs/portable/RewriteAdmission.lean#L46) check the separate frame limit and actual sizes. [RecoveredIndex.layout](specs/compaction/RecoveredIndex.lean#L85) verifies the recovered directory against the original size, offset and length.

[PolicyArchive.stillLive](specs/compaction/PolicyArchive.lean#L68) protects the compiled WholeBlob from **every** landed Tree, including an interior or retracted Revision. [PolicyArchive.bothCopies](specs/compaction/PolicyArchive.lean#L100) identifies a separate retention limit. A draft can lose its DataPack WholeBlob while the exact same bytes remain in immutable TreePack kind 13. Treat this as role-specific removal. A compiled draft’s bytes may remain recoverable in the typed copy. [PurgeRecovery.acknowledged](specs/compaction/PurgeRecovery.lean#L92) covers the actual purge set. S06 still governs whether a prospective rewrite is exportable.

**S08.** A downstream lease opens the commitment with a 32-byte nonce and four upstream fields. [UpstreamCommit.exactInput](specs/checks/UpstreamCommit.lean#L61), [UpstreamCommit.runner](specs/checks/UpstreamCommit.lean#L70) and [UpstreamCommit.independent](specs/checks/UpstreamCommit.lean#L73) show the Runner can check the recipient-algorithm commitment without the upstream Repository seed. The response has eight fields, including an optional regeneration context after the candidate. A consumer reference carries the same nonce in its fourth position. [UpstreamDisclosure.opaqueField](specs/portable/UpstreamDisclosure.lean#L29) checks the signed record types. [FilteredLanding.requiredCheck](specs/portable/FilteredLanding.lean#L198) and [ConsumerCheck.bothEndpoints](specs/checks/ConsumerCheck.lean#L102) check Required evidence. The filtered verifier relies on the Writer for hidden facts. This claim concerns typed disclosures. It excludes arbitrary user-authored bytes and traffic analysis.

**V03.** [PS-WIRE-DER-01](../docs/protocol-spec.md#L88) now gives a 65th distinct parent its own immediately adjacent row with the same level, vertex bounds and head. [DagReader.identified](specs/derived/DagReader.lean#L223), [DagReader.exact](specs/derived/DagReader.lean#L143) and [DagPages.exact](specs/derived/DagPages.lean#L66) check the actual RevisionId and ordered reconstruction. The 1,248 reader decisions include missing, repeated and out-of-order continuations.

**Replay checks.** The signed corpus covers the published chain, delegation, erasure, consolidation and a NeverStarted retry. [QualificationEvidence.distinctFixture](specs/checks/QualificationEvidence.lean#L162) and [QualificationEvidence.preFrame](specs/checks/QualificationEvidence.lean#L157) require distinct strict negative evidence and exact pinned metadata at qualification. [EvidenceClosure.assembled](specs/checks/EvidenceClosure.lean#L218), [SubmitClosure.chunkedTrace](specs/integration/SubmitClosure.lean#L119) and [ReceiptCut.expansion](specs/checks/ReceiptCut.lean#L76) cover log, trace and environment custody. The clock cases bind the preceding long-step flag and actual administrator votes. See [ClockAuthority.joined](specs/journal/ClockAuthority.lean#L172) and [FilteredClock.resumes](specs/portable/FilteredClock.lean#L71). Under a possible 500 ms elapsed-time overestimate, 11,001 local milliseconds suffice for a real wait strictly over 10,500 ms. [ReadDecision.conservative](specs/journal/ReadDecision.lean#L121) and [ReadDecision.providerDrain](specs/journal/ReadDecision.lean#L126) make those assumptions explicit.

Run `python3 formal/check.py --record` for the normal native, signed, SQLite and bounded checks. With the generator’s Python dependencies available, `python3 -B -m formal.runner.scenario_vectors` separately materializes the two large change fixtures and the first inventory pages. It needs substantial memory. The permanent suite checks the large counts using run lengths and independent byte measurements. See the [trust assumptions](COVERAGE.md#external-interfaces) before interpreting a successful run.
