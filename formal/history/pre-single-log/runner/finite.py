"""Injective encodings for the bounded Lean successor relations.

Each action and enum uses its zero-based position below. All the TLC
state fields are mandatory. No transition guards live in this adapter.
"""
from collections import defaultdict
import json


def words(s):
    return tuple(s.split())


def enum(names):
    options = words(names)

    def convert(x):
        return [options.index(x)]
    return convert


def mask(names):
    options = words(names)

    def convert(x):
        if set(x) != {"set"} or len(x["set"]) != len(set(x["set"])):
            raise ValueError("Invalid small set")
        return [sum(1 << options.index(t) for t in x["set"])]
    return convert


def bit(x):
    if type(x) is not bool:
        raise ValueError("Expected Boolean")
    return [int(x)]


def nat(x):
    if type(x) is not int or x < 0:
        raise ValueError("Expected natural number")
    return [x]


def seq(x):
    if set(x) != {"tuple"}:
        raise ValueError("Expected tuple")
    return x["tuple"]


def fixed(n, convert):
    def flatten(x):
        items = seq(x)
        if len(items) != n:
            raise ValueError("Unexpected tuple length")
        return [k for item in items for k in convert(item)]
    return flatten


def reports(x):
    if len(seq(x)) not in (1, 2):
        raise ValueError("Unexpected number of reports")
    return [k for item in seq(x) for k in fixed(2, nat)(item)]


def sequence(x):
    return [v for i in seq(x) for v in nat(i)]


def small_set(size):
    def convert(x):
        if set(x) == {"interval"}:
            lo, hi = x["interval"]
            if type(lo) is not int or type(hi) is not int or not 1 <= lo <= hi <= size:
                raise ValueError("Invalid interval")
            nums = range(lo, hi + 1)
        elif set(x) == {"set"}:
            nums = x["set"]
            if len(nums) != len(set(nums)) or any(type(i) is not int or not 1 <= i <= size for i in nums):
                raise ValueError("Invalid numeric set")
        else:
            raise ValueError("Expected finite set")
        return [sum(1 << (i-1) for i in nums)]
    return convert


class Schema:
    def __init__(self, number, actions, fields, **conversions):
        self.number = number
        self.actions = words(actions)
        self.fields = words(fields)
        self.convert = conversions
        if (len(set(self.actions)) != len(self.actions) or len(set(self.fields)) != len(self.fields)
                or not self.convert.keys() <= set(self.fields)):
            raise ValueError("Ambiguous state encoding")

    def state(self, raw):
        if raw.keys() != set(self.fields):
            raise ValueError("Unexpected finite model fields")
        return [v for k in self.fields for v in self.convert.get(k, nat)(raw[k])]

    def edge(self, action, before, after):
        return 131, [self.number, self.state(before), self.actions.index(action), self.state(after)], True


OUTCOMES = words("pass fail infra uncertain")
cell = enum("empty commit abort other revoke barrier none rejected")
MODELS = {
    "LogAppenderMachine": Schema(23,
        "Offer Claim RejectOld Revoke Tick Refresh Halt Serve Deny Acknowledge",
        "len epoch clock tick cursor last halted overlap offered revoked read minimum width claimed ack",
        halted=bit, overlap=bit, offered=bit, revoked=bit, minimum=bit, ack=bit),
    "FailoverCheckpointMachine": Schema(24,
        "Boot Project Extend Purge Crash Claim Scan",
        "len cp cursor view started crashed serving scanned",
        started=bit, crashed=bit, serving=bit),
    "IdentityTokenMachine": Schema(25,
        "Promote Remove Rotate Retire Revoke ApplyRole Discard Authorize Deny Report",
        "alice bob activeKey parentKnown revoked runner delayed child receipt attenuated",
        alice=bit, bob=bit, parentKnown=bit, revoked=bit, runner=bit, attenuated=bit),
    "PackRedactionMachine": Schema(26,
        "Reserve Put Expire Age Redact Drain Intent Remove Receipt PurgeCache PurgeCheckpoint Restart Acknowledge DeliverPut ResolveLoss ResolveWin ConfirmTip",
        "phase correct pinned target deleting absent finished cache checkpoint crashed ack offer pendingPut late tip",
        correct=bit, pinned=bit, target=bit, deleting=bit, absent=bit, finished=bit, cache=bit, checkpoint=bit, crashed=bit, ack=bit, offer=bit, pendingPut=bit, late=bit, tip=bit),
    "CheckSettlementMachine": Schema(27,
        "Dispatch Start NeverStarted Terminate Replace BeginNext Delayed Publish SettleActive SettleOwn Qualify BumpRepo BumpScope Reuse Reject PublishPage",
        "job stop late index settled qualified repoTaint scopeTaint verdict page dispatched",
        late=bit, settled=bit, qualified=bit, repoTaint=bit, scopeTaint=bit, page=bit, dispatched=bit),
    "ParallelMergeTrainMachine": Schema(28,
        "Sibling ScopeChange Pass Expire Fail Evict Race Review Commit",
        "tip scope fails period veto queued winner other approval raced qualified blocked",
        tip=bit, scope=bit, queued=bit, winner=bit, other=bit, approval=bit, raced=bit, qualified=bit, blocked=bit),
    "ReleaseBisectMachine": Schema(29,
        "Issue Publish Verify FailChecks RecordEffect PassMid FailMid Unknown Decide Rebuild Receipts Failures",
        "high issued status promotion effect ever lo hi stage policy restart passIds failIds",
        effect=bit, ever=bit, policy=bit, restart=bit, passIds=bit, failIds=bit),
    "BundleVerifyMachine": Schema(30,
        "Anchor Manifest Prove Catalog Audience Accept Reject",
        "filtered fault step anchor signer merkle packs localOnly visible audited pages seeded",
        filtered=bit, anchor=bit, signer=bit, merkle=bit, packs=bit, localOnly=bit, visible=bit, audited=bit, pages=bit, seeded=bit),
    "Coframe": Schema(0, "Put Crash Project Retry",
                      "kind s k a phase count owners ledger received replayed",
                      kind=enum("enroll issue claim"), s=bit, k=bit, a=bit,
                      phase=enum("check stored restore current answered"), replayed=bit),
    "QueueReplay": Schema(1, "Leave Reenter Complete Deliver Duplicate",
                          "phase admission head high children forwarded status events stack again leftQueue reports",
                          phase=enum("issued gone new received applied done"), children=fixed(2, nat),
                          status=enum("Queued Landed Approved NeedsRepair"), stack=enum("Queued BlockedOnParentStack"),
                          again=bit, leftQueue=bit, reports=reports),
    "RetryInstall": Schema(2, "BeginRestoreBarrier GenerationStop SyncControl RepoBarrier FinalizeRevoke "
                           "FinalizeRestoreBarrier ClockStop Crash Install",
                           "stage c r pending missing paid starts barriers finishes original generation peak ceiling failed",
                           stage=enum("scan sync settle sealed ready blocked")),
    "OfflineWindow": Schema(3, "Seed Admit Prepare Win Project Crash Recover Collect",
                            "phase block built active allocated won old bytes outcome",
                            phase=enum("online check offline checked won applied restart replayed done blocked denied"),
                            block=enum("none traffic actor upload landing reader quarantine exhausted"),
                            built=mask("A C H"), active=mask("old seed new"), won=bit, old=bit,
                            bytes=mask("old seed new"), outcome=enum("none normal replayed pre")),
    "ExportRecovery": Schema(4, "Cancel Revoke Expire Savepoint GroupWalCommit Flush SealSavepoint SealCommit "
                             "Release ParentFlush Finish Close Stop ParentFailure Crash Sweep SweepFlush",
                             "kind phase auth live cancel temp exposed certified complete terminal removed stopped "
                             "crashed sealed parent flushed ack", kind=enum("file stream"),
                             phase=enum("private pending ready flushed sealing sealed published acknowledged sweep "
                                        "swept done error quarantine reopened"),
                             terminal=enum("none error reset"), auth=bit, live=bit, cancel=bit, temp=bit, exposed=bit,
                             certified=bit, complete=bit, removed=bit, stopped=bit, crashed=bit, sealed=bit,
                             flushed=bit, ack=bit),
    "PrefixBisect": Schema(5, "Split Zero ReceiveLanding Observe Retry",
                           "pass lo hi phase actual fresh budget outcome child grandchild probes retried landed",
                           phase=enum("search actual retry done"), actual=enum(" ".join(OUTCOMES)),
                           fresh=enum(" ".join(OUTCOMES)), outcome=enum("waiting broken wait stale evict pass"),
                           child=enum("queued blocked"), grandchild=enum("queued blocked"), retried=bit, landed=bit,
                           **{"pass": fixed(3, bit)}),
    "ShardIO": Schema(6, "OpenA OpenB OpenC Restart PutA PutB PutC Project",
                      "a b c aa bb pa pb wal stale log", stale=bit, log=sequence,
                      **{k: enum("waiting busy late won collision") for k in ("a", "b", "c")}),
    "Watched": Schema(7, "Visit", "op hint change path scanned hashed kept logged done",
                      op=enum("read checkpoint submit ephemeral reset"),
                      hint=enum("event dropped overflow differentLease"),
                      change=enum("stat mtimeEqual ctimeEqual hardlink clean"),
                      path=enum("visible denied outside excluded"),
                      scanned=bit, hashed=bit, kept=bit, logged=bit, done=bit),
    "AttemptRace": Schema(8, "FailOne FailTwo Pass Duplicate Wrong Retired Receipt",
                          "inbox ledger reusable evicted emitted repeated stale afterPass afterReuse",
                          inbox=small_set(7), ledger=small_set(3), reusable=bit, evicted=bit,
                          repeated=bit, stale=bit, afterPass=bit, afterReuse=bit),
    "PassExpiry": Schema(9, "Pass Delay Recover Land Fail",
                         "phase cause recorded live failures landed evicted recovered",
                         phase=enum("queued waiting attempt retry evicted finished"),
                         cause=enum("none expired tainted generation"),
                         recorded=bit, live=bit, landed=bit, evicted=bit, recovered=bit),
    "QueueRestore": Schema(10, "Win Publish Restore Replay Serve Retry Admit OldReport Exhaust",
                           "phase high active cut requests retired fired shard assigned",
                           phase=enum("issued won published restoring online retried live reported done"),
                           active=fixed(2, nat), fired=bit, shard=lambda x: [len(seq(x)), *sequence(x)],
                           assigned=sequence),
    "InheritedReplay": Schema(11, "BeginRevoke FinalizeRevoke CreateRepository Append BeginRestoreBarrier "
                              "Interrupt SyncControl RepoBarrier Refuse",
                              "phase older pending head start opens prior paid frames lost restarted",
                              phase=enum("prior online scan done offline"), pending=bit, restarted=bit,
                              opens=small_set(2), prior=small_set(2), paid=small_set(2)),
    "SweepRace": Schema(12, "ReserveL1 Crash LoseOwner Tick Compete CommitLanding Replay Retry Reject "
                        "PutBeforeBind Inspect StaleInspect Decide AbortLanding Project Clear DelayedCommit",
                        "phase boot now log checked held seen outcome retried captured late cursor decided due "
                        "sampled owner retries orphan", phase=enum("ready held read offer rescan project clear "
                        "released finished offline"), log=fixed(2, cell), seen=cell, outcome=cell, boot=bit,
                        held=bit, retried=bit, late=bit, owner=bit, orphan=bit),
    "AsyncRetention": Schema(13, "Lease Persist Promote Restore",
                      "phase amended pureJob required same later closed current dispatched retained verified replayed",
                      amended=bit, pureJob=bit, required=bit, same=bit, later=bit, closed=bit,
                      current=bit, dispatched=bit, retained=bit, verified=bit, replayed=bit),
    "RunnerLedger": Schema(14, "Query Commit Reply Offer Finish Reboot Replace",
                      "state pending launched crashed signedNever finished leaseSeen replaced",
                      state=enum("empty running never settled"), pending=bit, launched=bit, crashed=bit,
                      signedNever=bit, finished=bit, leaseSeen=bit, replaced=bit),
    "PromotionOrder": Schema(15, "Admit Project Restore",
                      "phase peer amended reverse together current promoted reconstructed",
                      amended=bit, reverse=bit, together=bit, current=bit, promoted=bit,
                      reconstructed=bit),
    "ReleaseBisect": Schema(16, "Split Report",
                      "results phase lo hi automatic emit selected batch candidates drift probes",
                      results=fixed(3, enum("pass fail skip")),
                      phase=enum("batch inside located unknown done"), automatic=bit, emit=bit,
                      candidates=small_set(4), drift=bit),
    "DrainRace": Schema(17, "Tick Revoke Install Renew Acquire Drain Deploy Finish",
                      "phase gen now granted epoch owner start stop denied deadline",
                      granted=bit, denied=bit),
    "SlotRecovery": Schema(18, "Boot Audit Prepare Interrupt Handoff",
                      "phase per restricted stopped spare blocker uid retired fence hints again issued",
                      per=bit, restricted=bit, stopped=bit, retired=bit, fence=bit, hints=bit, again=bit, issued=bit),
    "TraceLineage": Schema(19, "Project Clear RestoreLineageReset",
                      "phase old size restored fresh generation outbox mark delta delivered"),
    "DeleteRestore": Schema(20, "LogAny MirrorAny SendAny CompleteAny RecordAny TimeoutAny InstallOldCut Replay Upload",
                      "phase due intent issued applied definitive lost copy present", phase=enum("online offline ready"),
                      due=small_set(2), intent=small_set(2), issued=small_set(2), applied=small_set(2),
                      definitive=small_set(2), lost=small_set(2), copy=bit, present=bit),
    "SettlementCleanup": Schema(21, "Append Reopen Decide",
                      "phase reported same proof fences deploy effect fresh recorded available retry",
                      reported=enum("failed cancelled never"), same=bit, proof=bit, deploy=bit, effect=bit,
                      fresh=bit, recorded=bit, available=bit, retry=bit),
    "ReleaseIds": Schema(22, "ReserveA ReserveB WinA WinB Restart Install",
                      "generation high a b putA putB reboot lateA lateB",
                      putA=bit, putB=bit, reboot=bit, lateA=bit, lateB=bit),
}


def observations(name, actions, initial, terminal, edges):
    """Check all starting states and both inclusions at every reachable state.

    graph.parse verifies closure, reachability and terminal stutters.
    Check injectivity over that domain before reducing to natural numbers.
    """
    schema = MODELS[name]
    if tuple(actions) != schema.actions:
        raise RuntimeError(f"Unreviewed action list for {name}")
    states = set(initial) | set(terminal)
    for src, _, dst in edges:
        states.update((src, dst))
    rows = {s: schema.state(json.loads(s)) for s in sorted(states)}
    if len({tuple(row) for row in rows.values()}) != len(rows):
        raise RuntimeError(f"State alias in {name}")
    start = [rows[s] for s in initial]
    n = schema.number
    yield 133, [n, start], True
    yield 133, [n, start[1:]], False
    moves = defaultdict(list)
    for src, action, dst in edges:
        moves[src].append([schema.actions.index(action), *rows[dst]])
    final = set(terminal)
    for s, row in rows.items():
        changes = moves[s]
        done = s in final
        if done == bool(changes):
            raise RuntimeError(f"Missing successor or spurious terminal in {name}")
        yield 132, [n, row, done, changes], True
        yield 132, [n, row, not done, changes], False
        if changes:
            yield 132, [n, row, done, changes[1:]], False
            # A spurious self-loop is distinguishable even with the right label.
            tag = changes[0][0]
            yield 131, [n, row, tag, row], False
            yield 132, [n, row, done, [*changes, [tag, *row]]], False
