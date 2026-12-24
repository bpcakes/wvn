"""Injective encodings for the bounded Lean successor relations.

Each action and enum uses its zero-based position below. All the TLC
state fields are mandatory. No transition guards live in this adapter.
"""

from collections import defaultdict
import json


def words(s):
    return tuple(s.split())


def bit(x):
    if type(x) is not bool:
        raise ValueError("Expected Boolean")
    return [int(x)]


def nat(x):
    if type(x) is not int or x < 0:
        raise ValueError("Expected natural number")
    return [x]


class Schema:
    def __init__(self, number, actions, fields, **conversions):
        self.number = number
        self.actions = words(actions)
        self.fields = words(fields)
        self.convert = conversions
        if (
            len(set(self.actions)) != len(self.actions)
            or len(set(self.fields)) != len(self.fields)
            or not self.convert.keys() <= set(self.fields)
        ):
            raise ValueError("Ambiguous state encoding")

    def state(self, raw):
        if raw.keys() != set(self.fields):
            raise ValueError("Unexpected finite model fields")
        return [v for k in self.fields for v in self.convert.get(k, nat)(raw[k])]

    def edge(self, action, before, after):
        return (
            131,
            [
                self.number,
                self.state(before),
                self.actions.index(action),
                self.state(after),
            ],
            True,
        )


MODELS = {
    "LogAppenderMachine": Schema(
        23,
        "Offer Claim RejectOld Revoke Tick Refresh Halt Serve Deny Acknowledge",
        "len epoch clock tick cursor last halted overlap offered revoked read minimum width claimed ack",
        halted=bit,
        overlap=bit,
        offered=bit,
        revoked=bit,
        minimum=bit,
        ack=bit,
    ),
    "FailoverCheckpointMachine": Schema(
        24,
        "Boot Project Extend Purge Crash Claim Scan",
        "len cp cursor view started crashed serving scanned",
        started=bit,
        crashed=bit,
        serving=bit,
    ),
    "IdentityTokenMachine": Schema(
        25,
        "Promote Remove Rotate Retire Revoke ApplyRole Discard Authorize Deny Report IssuerLoss",
        "alice bob activeKey parentKnown revoked runner delayed child receipt attenuated issuerLive",
        alice=bit,
        bob=bit,
        parentKnown=bit,
        revoked=bit,
        runner=bit,
        attenuated=bit,
        issuerLive=bit,
    ),
    "PackRedactionMachine": Schema(
        26,
        "Reserve Put Expire Age Redact Drain Intent Remove Receipt PurgeCache PurgeCheckpoint Restart Acknowledge DeliverPut ResolveLoss ResolveWin ConfirmTip",
        "phase correct pinned target deleting absent finished cache checkpoint crashed ack offer pendingPut late tip",
        correct=bit,
        pinned=bit,
        target=bit,
        deleting=bit,
        absent=bit,
        finished=bit,
        cache=bit,
        checkpoint=bit,
        crashed=bit,
        ack=bit,
        offer=bit,
        pendingPut=bit,
        late=bit,
        tip=bit,
    ),
    "CheckSettlementMachine": Schema(
        27,
        "Dispatch Start NeverStarted Terminate Replace BeginNext Delayed Publish SettleActive SettleOwn Qualify BumpRepo BumpScope Reuse Reject PublishPage OfferEffect ObserveStop RecordNever RecordOther Redispatch FinishOther RecoverLedger",
        "job stop late index settled qualified repoTaint scopeTaint verdict page dispatched loss terminal",
        late=bit,
        settled=bit,
        qualified=bit,
        repoTaint=bit,
        scopeTaint=bit,
        page=bit,
        dispatched=bit,
    ),
    "ParallelMergeTrainMachine": Schema(
        28,
        "Sibling ScopeChange Pass Expire Fail Evict Race Review Commit JoinPair WithdrawLeft ClearRight EvictLeft RestartPair RequeueOne WithdrawAgain LandPair AdvanceHead AttemptRevoked ObserveExchange JoinStack WithdrawRoot ObserveDependency ClearAncestor RetryRoot OpenSolo StopSolo RestackSolo ResumeSolo AttemptAuto CallerReturns RevokeCaller RetractParent DecideSolo ObserveNeutral ObserveConsumed ObserveStack DeclareConstraints PublishAfterEntry SoloAttempt ExplicitSolo LoseGrant AbandonHead FollowupChild RetractRange EraseLater RebuildRange ErasedAtCut ObserveEdit DecideEdit ReplayEdit ExitBeforeFix LandAdmitted ResumeAfterFix",
        "tip scope fails period veto queued winner other approval raced qualified blocked phase high leftLive rightLive rightView expected withheld sameId caller eviction exact head used leftFirst rightFirst accepted stopped callerLive parentLive cause constrained denial trial archiveLive metadataLive releaseLive",
        tip=bit,
        scope=bit,
        queued=bit,
        winner=bit,
        other=bit,
        approval=bit,
        raced=bit,
        blocked=bit,
        leftLive=bit,
        rightLive=bit,
        rightView=bit,
        sameId=bit,
        caller=bit,
        eviction=bit,
        exact=bit,
        leftFirst=bit,
        rightFirst=bit,
        accepted=bit,
        stopped=bit,
        callerLive=bit,
        parentLive=bit,
        constrained=bit,
        archiveLive=bit,
        metadataLive=bit,
        releaseLive=bit,
    ),
    "ReleaseBisectMachine": Schema(
        29,
        "Issue Publish Verify FailChecks RecordEffect PassMid FailMid Unknown Decide Rebuild Receipts Failures",
        "high issued status promotion effect ever lo hi stage policy restart passIds failIds",
        effect=bit,
        ever=bit,
        policy=bit,
        restart=bit,
        passIds=bit,
        failIds=bit,
    ),
    "BundleVerifyMachine": Schema(
        30,
        "Anchor Manifest Prove Catalog Audience Accept Reject",
        "filtered fault step anchor signer merkle packs localOnly visible audited pages seeded",
        filtered=bit,
        anchor=bit,
        signer=bit,
        merkle=bit,
        packs=bit,
        localOnly=bit,
        visible=bit,
        audited=bit,
        pages=bit,
        seeded=bit,
    ),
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
