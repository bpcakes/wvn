"""Cross-check selected Safe TLC decisions against executable Lean projections.

Each adapter is specific to its model's finite scope. Keep every unknown
projection out of the acceptance gate. Never treat a control as a Safe input.
"""
from collections import Counter
import json
import hashlib

from . import rings, corpus, finite, oracle


def members(value):
    if set(value) == {"set"}:
        return set(value["set"])
    if set(value) == {"interval"}:
        lo, hi = value["interval"]
        if not 0 <= lo <= hi <= 10:
            raise RuntimeError("Unexpected small-model interval")
        return set(range(lo, hi+1))
    raise RuntimeError("Expected a finite set")


def operation(i):
    # A stable symbolic id, subject and begin ordinal for each toy operation.
    return [i, 0, i, i]


def inherited(action, before, after):
    """Shift the model's upper endpoint 10 to i64::MAX, preserving remaining room."""
    limit = 2**63 - 1
    if action in ("BeginRevoke", "FinalizeRevoke", "CreateRepository"):
        # Reserve zero for GenesisBootstrap. As in InheritedSync, use
        # issuer denials before any Repository exists. The intervening
        # third frame enrolls the next issuer. Op 63 takes just denials.
        def prefix(s):
            count = 2*s["older"] + int(s["pending"])
            return [[3*(i//2)+1+i%2, i%2 == 1, 3+i//2, 4, 1+i//2, 3*(i//2)+1]
                    for i in range(count)]

        past = prefix(before)
        n = 3*before["older"] + 1 + int(before["pending"])
        proposed = prefix(after)[len(past):]
        if len(proposed) != int(action != "CreateRepository"):
            raise RuntimeError("Unexpected pre-creation denial count")
        tag = {"BeginRevoke": 6, "FinalizeRevoke": 3, "CreateRepository": 2}[action]
        header = [None, n, 0, 0, [], n, 0, 0, False, int(before["pending"])]
        yield 61, [header, [[tag, None, n, True, [], []]]], True
        yield 63, [n, past, proposed], int(after["pending"])
        return
    if action == "Append":
        # The model's last normal length is five. The real length is
        # capped at M - 8194. Preserve distance to that normal limit.
        n = limit - 8194 - 5 + before["head"]
        h = [1, n, 0, 0, [1], n, 0, 0, False, 0]
        yield 61, [h, [[0, 1, n, True, [], []]]], after["head"] == before["head"]+1
        return
    if action not in ("SyncControl", "RepoBarrier", "BeginRestoreBarrier", "Interrupt"):
        return
    cut = after if action == "BeginRestoreBarrier" else before
    active = members(cut["opens"])
    paid = members(cut["paid"])
    synced = paid | members(cut["prior"])
    delta = members(after["paid"]) - paid

    def ops(ids):
        # These are local signer denials after the latest creation
        # in the small model. The inherited issuer IDs are disjoint.
        return [[n, 0, n, 30+n] for n in sorted(ids)]

    if action in ("BeginRestoreBarrier", "Interrupt"):
        left = sorted(members(after["opens"]) - members(after["prior"]) - members(after["paid"]))
        yield 66, [limit-10+after["head"], ops(active), ops(synced), []], [left, not left]
        return
    if (bool(delta) != (action == "SyncControl") or after["head"] != before["head"]+1
            or before["phase"] != "scan" or (action == "RepoBarrier") != (after["phase"] == "done")):
        raise RuntimeError("Incorrect Repository payment or barrier projection")
    cursor = limit - 10 + before["head"]
    left = sorted(active - synced)
    yield 66, [cursor, ops(active), ops(synced), ops(delta)], [left, True]
    h = [1, cursor, 0, 0, [1], cursor, 0, 0, True, len(left)]
    rows = [[[7, 1, cursor, True, [], [x[0]]], x] for x in ops(delta)]
    rows = rows or [[[8, 1, cursor, True, [], []], None]]
    yield 67, [1, h, ops(active), ops(synced), rows], True


def install(action, before, after):
    """RetryInstall counts one ceiling increment as 60,000 ms and uses limit 16."""
    limit = 2**63 - 1
    shift = limit - 16
    n = before["pending"]
    if action in ("BeginRestoreBarrier", "GenerationStop", "Crash", "FinalizeRevoke"):
        # Number the still-open operations 1..n. Settle the largest ID
        # first. Control and Repository projections use the same order.
        log = [[i, False, i, 0, i, i] for i in (1, 2)]
        log.extend([5-i, True, i, 0, i, i] for i in range(2, n, -1))
        if action == "FinalizeRevoke":
            log.append([shift+before["c"], True, n, 0, n, n])
        left = after["pending"]
        cursor = after["c"] if action == "FinalizeRevoke" else before["c"]
        yield 62, [shift+cursor, log], [left, cursor+2+left < 16]
    if action in ("BeginRestoreBarrier", "GenerationStop"):
        header = shift+before["generation"]
        proposed = None if after["stage"] == "blocked" else shift+after["generation"]
        yield 64, [header, [[header, shift+before["peak"]]]], proposed
    if action in ("ClockStop", "FinalizeRestoreBarrier"):
        floor = limit - 60000 * (16-before["ceiling"])
        new = limit - 60000 * (16-after["ceiling"])
        yield 65, [1, 1, [], [floor]], None if after["stage"] == "blocked" else [floor, new]
    if action in ("RepoBarrier", "SyncControl", "Crash"):
        first, last = before["missing"], after["missing"]
        if first-last != int(action == "SyncControl") or after["r"] != before["r"] + int(action != "Crash"):
            raise RuntimeError("Unexpected restore payment")
        active = [operation(i) for i in range(1, n+1)]
        local = [operation(i) for i in range(first+1, 3)]
        batch = [operation(first)] if last < first else []
        can_offer = action != "Crash" or last == 0
        yield 66, [shift+before["r"], active, local, batch], [list(range(1, first+1)), can_offer]


PHASES = ("ready", "held", "read", "offer", "rescan", "project", "clear", "released", "finished", "offline")
CELLS = ("empty", "commit", "abort", "other", "revoke", "barrier", "none", "rejected")
EVENTS = ("ReserveL1", "Crash", "LoseOwner", "Tick", "other", "revoke", "barrier", "CommitLanding",
          "Replay", "Retry", "Reject", "Inspect", "Decide", "AbortLanding", "Project", "Clear", "DelayedCommit",
          "StaleInspect")


def state_value(row):
    x, y = row["log"]["tuple"]
    fields = {"phase", "boot", "now", "log", "checked", "held", "seen", "outcome", "retried",
              "captured", "late", "cursor", "decided", "due", "sampled", "owner", "retries", "orphan"}
    if set(row) != fields:
        raise RuntimeError("Unreviewed SweepRace fields")
    return [PHASES.index(row["phase"]), row["boot"], row["now"], CELLS.index(x), CELLS.index(y),
            row["checked"], row["held"], CELLS.index(row["seen"]), CELLS.index(row["outcome"]),
            row["retried"], row["captured"], row["late"], row["cursor"], row["decided"], row["due"],
            row["sampled"], row["owner"], row["retries"], row["orphan"]]


def choice(action, after):
    return EVENTS.index(after["log"]["tuple"][0] if action == "Compete" else action)


def disabled(initial, terminal, edges):
    """Test the complement of the enabled labels, including terminal states."""
    enabled = {s: set() for s in initial + terminal}
    for src, action, dst in edges:
        ids = enabled.setdefault(src, set())
        tag = choice(action, json.loads(dst))
        if tag in ids:
            raise RuntimeError(f"SweepRace choice {action} has two outcomes")
        ids.add(tag)
    for i, s in enumerate(sorted(enabled)):
        state = state_value(json.loads(s))
        for tag, action in enumerate(EVENTS):
            if tag not in enabled[s]:
                yield (f"SweepRace state {i} disabled {action}", oracle.encode([1, 97, tag, state]),
                       oracle.encode([1, 0, None]))


def atomic(initial, terminal, edges):
    """Expand one L3 WAL commit to the model's unique Project then Clear.

    The intermediate state is private to the expansion. No other edge or
    crash may originate there. Check both availability and exact endpoints.
    """
    next_changes = {s: [] for s in initial + terminal}
    for src, label, dst in edges:
        next_changes.setdefault(src, []).append((label, dst))
    for i, state in enumerate(sorted(next_changes)):
        successors = next_changes[state]
        projections = [dst for action, dst in successors if action == "Project"]
        response = None
        if projections:
            if len(successors) != 1:
                raise RuntimeError("Interleaving at Project")
            mid, = projections
            outgoing = next_changes.get(mid, [])
            if len(outgoing) != 1 or outgoing[0][0] != "Clear" or mid in initial or mid in terminal:
                raise RuntimeError("Project needs exactly one private Clear")
            response = [state_value(json.loads(mid)), state_value(json.loads(outgoing[0][1]))]
        yield (f"SweepRace state {i} atomic L3", oracle.encode([1, 102, state_value(json.loads(state))]),
               oracle.encode([1, 0, response]))


def sweep(action, before, after):
    """Project the reservation under one fixed Repository and Landing ID."""
    yield 97, [choice(action, after), state_value(before)], state_value(after)

    def hold(state):
        return [1, 7, state["checked"], state["decided"], state["due"]]

    seen = {"other": [0], "revoke": [0], "commit": [1, 7],
            "abort": [2, 7], "barrier": [3], "empty": [5]}
    old = hold(before)
    worker = [before["boot"], before["owner"], before["retries"], 20]
    if action == "ReserveL1":
        if (after["checked"], after["decided"], after["due"], after["retries"]) != (
                before["cursor"], before["now"], before["now"]+2, 0):
            raise RuntimeError("Reservation fields differ from the committed snapshot")
        yield 94, [worker, hold(after), before["now"]], [1, before["cursor"]]
    if action == "Crash" and not (after["boot"] and not after["owner"] and
                                  old == hold(after) and before["retries"] == after["retries"]):
        raise RuntimeError("Crash changed a durable reservation or retained an owner")
    if action in ("CommitLanding", "AbortLanding", "Compete", "DelayedCommit"):
        # The model's two-slot log starts at ordinal one. The abort uses
        # the captured ordinal, which may have lost to an earlier winner.
        checked = before["captured" if action == "AbortLanding" else "checked"]
        entries = before["log"]["tuple"]
        head = entries.index("empty") + 1 if "empty" in entries else len(entries)+1
        won = after["late"] if action == "DelayedCommit" else before["log"] != after["log"]
        yield 68, [checked, head], won
    if action == "StaleInspect":
        yield 78, [[1, 7, 1, 8, 10], False, before["now"], None], [1]
    if action == "Inspect":
        yield 78, [old, before["boot"], before["now"], None], [1]
    if action == "Decide" and before["captured"] != before["checked"]:
        if after["phase"] != "held":
            raise RuntimeError("Stale sweep did not preserve the rebound hold")
        # Only the key is relevant to a stale observation. The initial
        # timing fields are those captured before the first rebind.
        prior = [1, 7, before["captured"], 8, 10]
        yield 75, [prior, old, [1, prior[2], []], None], [0]
    elif action == "Decide":
        result = {"project": {"commit": [3], "abort": [4]}.get(before["seen"]),
                  "offline": [6], "rescan": [5], "offer": [2, before["checked"]]}
        yield 78, [old, before["boot"], before["now"], seen[before["seen"]]], result[after["phase"]]
    if action not in ("Retry", "Reject", "Replay", "Project", "Clear"):
        return
    pos = before["checked"] - 1
    log = before["log"]["tuple"]
    frames = [[seen[x]] for x in log[pos:after["cursor"]-1]]
    tape = [1, before["checked"], frames]
    if action == "Replay":
        yield 75, [old, old, tape, None], [1]
    elif action in ("Project", "Clear"):
        yield 75, [old, old, tape, None], {"commit": [3], "abort": [4]}[after["outcome"]]
    else:
        retry = [before["now"], 2, log[pos] != "revoke"]
        if after["retries"] != before["retries"] + int(action == "Retry"):
            raise RuntimeError("The retry count did not follow compare-and-rebind")
        yield 93, [False, worker, old, old, tape, before["cursor"], retry], (
            [6, hold(after)] if after["held"] else [5])
        if after["held"]:
            yield 75, [old, hold(after), tape, None], [0]


def delivery(action, before, after):
    """Two distinct symbolic attempts share the model's fixed base, Check and candidate."""
    if action == "Leave":
        prior = [1, 4, 3, before["admission"], before["head"]]
        live = prior if after["status"] == "Queued" else None
        yield 73, [live, prior, [prior]], False
    if action == "Reenter":
        # One parent and two dependents withdraw and then re-enter.
        values = [1, 2, 3, after["admission"], *after["children"]["tuple"]]
        rows = [[1, i, n] for i, n in enumerate(values, 1)]
        yield 77, [1, rows, list(range(1, 7))], [after["high"], values]
    if action not in ("Deliver", "Duplicate"):
        return
    live = [1, 4, 3, before["admission"], before["head"]] if before["status"] == "Queued" else None
    target = [[1, 4, 3, before["forwarded"], before["head"]], 80, 11, 17, 81, 31, 1]
    reports = []
    for attempt, report in enumerate(before["reports"]["tuple"], 1):
        admission, head = report["tuple"]
        fields = [[1, 4, 3, admission, head], 80, 11, 17, attempt]
        reports.append([fields, attempt, 11, 81, 31, True])
    delta = after["events"] - before["events"]
    accepted = delta == 3
    wanted = ("NeedsRepair", "BlockedOnParentStack") if accepted else (before["status"], before["stack"])
    if delta not in (0, 3) or (after["status"], after["stack"]) != wanted:
        raise RuntimeError("Failure delivery split its parent, stack or events")
    yield 76, [live, target, reports], accepted
    logs = [[3, 30, False], [4, 40, False]]
    queue = [[3, 20, None], [4, 30, 3], [5, 40, 4]] if live else []
    yield 79, [live, target, reports, logs, queue], [[3, True], [4, False], [5, False]] if accepted else []


def allocator(action, before, after):
    """The tuple index starting at one represents the idempotency key."""
    shard = after["shard"]["tuple"]
    if action in ("Win", "Replay", "Restore"):
        # Recover just the projected prefix. A remote win can extend the
        # durable shard first, without changing SQLite's visible ledger.
        n = {"Win": before["high"], "Replay": before["high"]+1, "Restore": after["cut"]}[action]
        shard = shard[:n]
    keys = list(range(1, len(shard)+1))
    rows = [[1, k, v] for k, v in zip(keys, shard)]
    yield 77, [1, rows, keys], [after["high"], after["assigned"]["tuple"]]
    if action == "Retry":
        yield 77, [1, rows, [1]], [after["high"], [after["requests"]]]
    if action == "OldReport":
        branch, admission = before["active"]["tuple"]
        old = [1, 1, 3, 1, 30]
        yield 73, [[1, branch, 3, admission, 30], old, [old]], after["fired"]


def coframe(action, before, after):
    """Compare the global and actor-keyed checks with Coframe."""
    kind = before["kind"]
    scope, key, actor = (1 if before[k] else 2 for k in ("s", "k", "a"))
    if action == "Put":
        if kind == "enroll":
            declared = not (before["s"] and before["k"])
            yield 91, [[1, 2], 7, [], [[1, 1, 1], [scope, key, actor]]], [declared, after["count"] == 2]
        else:
            if kind == "issue":
                pairs = [[[19, 1, 1], [20, 1]], [[19, actor, key], [20, scope]]]
            else:
                pairs = [[[19, 1, 1], [21, 1], [22, 1]], [[19, actor, key], [21, scope], [22, 2]]]
            yield 90, [[[keys, keys] for keys in pairs]], after["count"] == 2
            if kind == "issue" and not before["s"]:
                ledger = [[1, 1, 1, 21, 1], [scope, actor, key, 22, 1]]
                yield 92, [ledger, 1, 1, 21], [2, 1] if after["count"] == 2 else None
    if action in ("Project", "Retry") and kind == "issue":
        ledger = [[1, 1, 1, 21, 1], [scope, actor, key, 22, 1]][:before["count"]]
        if after["owners"] != len(ledger) or after["ledger"] != len(ledger):
            raise RuntimeError("The projection lost a per-entry owner")
        for _, user, idem, digest, value in ledger:
            yield 92, [ledger, user, idem, digest], [2, value]
            yield 92, [ledger, user, idem, digest+20], [1]


def export_recovery(action, before, after):
    """Private final interval. Reset and cleanup may be independently required."""
    if action in ("Savepoint", "GroupWalCommit", "Stop", "SealSavepoint", "SealCommit"):
        committed = action in ("GroupWalCommit", "SealCommit")
        yield 95, [9, 10 if before["live"] else 9, 20, 21, 1, committed,
                   before["auth"], True, before["cancel"], True, True, True, 16777216], committed and after["certified"]
    if action == "Stop" and before["kind"] == "stream":
        yield 96, [after["terminal"] == "error", False, False], [after["terminal"] == "reset", True]
    if action == "Sweep":
        yield 96, [True, before["temp"], not after["temp"]], [False, after["phase"] == "swept"]
    if action == "SweepFlush":
        yield 111, [before["temp"], False, after["parent"] != 3], after["phase"] == "reopened"
    if action in ("Release", "ParentFlush", "ParentFailure", "Finish") and after["kind"] == "file":
        output = [after["flushed"], after["flushed"], after["sealed"], after["complete"],
                  after["flushed"], after["parent"] >= 1, after["parent"] == 2]
        yield 110, output, after["phase"] in ("published", "acknowledged") and after["parent"] == 2


def attempts(action, before, after):
    """Fixed live actual-base case and full 3-entry stack from AttemptProof."""
    if action == "Receipt":
        policy = [1, 11, 17, 10, True]
        rule = [policy, True, True, True, 1, 5, [1], [6]]
        context = [31, 81, 100, 12, 13, 1, [8], [], [policy]]
        receipt = [policy, True, 0, True, True, 1, 8, 1, True, 12, 13, 1, 6, 99, 31]
        yield 30, [rule, context, []], before["reusable"]
        yield 31, [rule, context, [receipt]], after["reusable"]
        return
    msg = {"FailOne": 1, "FailTwo": 2, "Pass": 3, "Duplicate": 4, "Wrong": 5, "Retired": 6}[action]
    if members(before["inbox"])-members(after["inbox"]) != {msg}:
        raise RuntimeError("Attempt inbox lost its order")
    previous = sorted(members(before["ledger"]))
    post = members(after["ledger"])
    attempt = 1 if msg == 4 else msg
    key = [1, 4, 3, 7, 30]
    target = [key, 80, 11, 17, 81, 31, 1]
    def row(i):
        return [key if i != 6 else [1, 4, 3, 6, 30], 79 if i == 5 else 80, 11, 17, i, i == 3]
    live = None if before["evicted"] else key
    fire = after["evicted"] and not before["evicted"]
    recorded = ([attempt] if post-set(previous) else []) + previous
    if set(recorded) != post or after["emitted"]-before["emitted"] != (3 if fire else 0):
        raise RuntimeError("Attempt ledger or event delta mismatch")
    logs = [[3, 30, False], [4, 40, False]]
    queue = [[3, 20, None], [4, 30, 3], [5, 40, 4]] if live else []
    # In AttemptRace every Passed row remains eligible throughout this bounded schedule.
    effective = before["reusable"] or 3 in previous
    previous = sorted(previous, key=lambda x: x != 3)
    recorded = ([attempt] if post-set(previous) else []) + previous
    unguarded = bool(live and attempt in (1, 2) and attempt not in previous and previous in ([1], [2]))
    args = [live, target, 80, True, effective, [row(i) for i in previous], row(attempt), logs, queue]
    events = [[3, True], [4, False], [5, False]] if fire else []
    yield 98, args, [recorded, fire, 3 in post, unguarded, events]


def offline(action, before, after):
    """Compare the barrier guards at the actual admission edge."""
    if action == "Admit":
        block = before["block"]
        epoch = 2**63-2 if block == "exhausted" else 7
        pins = [[6, 11]] if block == "reader" else [[7, 10]]
        args = [block == "traffic", block != "actor", int(block == "upload"),
                int(block == "landing"), block == "quarantine", epoch, 10, epoch+1, pins]
        yield 116, args, [after["phase"] == "offline", False, True]


def pass_expiry(action, before, after):
    """Use one real CheckDecision fixture, including its scope and age."""
    key = [1, 4, 3, 7, 30]
    target = [key, 80, 11, 17, 81, 31, 1]
    definition = [1, 11, 17, 10, True]
    rule = [definition, True, True, True, 1, 5, [1], [6]]
    reason = after["cause"] if action != "Pass" else "none"
    context = [31, 81, 105 if reason == "expired" else 100, 12, 13,
               2 if reason == "generation" else 1, [8], [8] if reason == "tainted" else [], [definition]]
    receipt = [definition, True, 0, True, True, 1, 8, 1, True, 12, 13, 1, 6, 99, 31]
    if action in ("Delay", "Land"):
        yield 30, [rule, context, [receipt]], after["live"]
        return
    passed = [key, 80, 11, 17, 1, True]
    report = [key, 80, 11, 17, 2 if before["phase"] == "attempt" else 3, False]
    message = {"Pass": passed, "Fail": report, "Recover": 0}[action]
    previous = ([[*report[:4], 2, False]] if before["failures"] else []) + (
        [passed] if before["recorded"] else [])
    ids = list(range(1+after["failures"], 0, -1)) if after["recorded"] else []
    decision = 0 if action == "Recover" else (3 if after["evicted"] else 2)
    yield 117, [key, target, 80, True, rule, context, [receipt], previous, message], [
        ids, decision, after["live"]]


def watched(action, before, after):
    if action != "Visit":
        raise RuntimeError(f"Unexpected Watched action {action}")
    kind = ("read", "checkpoint", "submit", "ephemeral", "reset").index(before["op"])
    change = before["change"]
    hint = before["hint"]
    path = before["path"]
    current = [1, 2, 3, 4, int(change == "mtimeEqual"), int(change == "ctimeEqual"),
               1 + int(change == "hardlink")]
    cached = current.copy()
    cached[3] += int(change == "stat")
    args = [kind, hint != "differentLease", cached, current, 1, hint == "overflow",
            hint == "event", path != "denied", path != "outside", path == "excluded"]
    yield 121, args, [after[tag] for tag in ("scanned", "kept", "hashed", "logged")]


def shard_io(action, before, after):
    log = before["log"]["tuple"]
    n = len(log)
    if action in ("OpenC", "PutC"):
        yield 127, [action == "PutC", 0, 0, 0, 0], [action == "OpenC", True, False]
    elif action in ("OpenA", "OpenB"):
        who = action[-1].lower()
        other = "a" if who == "b" else "b"
        tag = after["p"+who]
        if after[2*who] != before["wal"] or after[who] != "busy":
            raise RuntimeError("Unexpected appender admission")
        yield 127, [before[other] == "busy", before["wal"], n, tag, log[-1] if n else 0], [
            True, True, False]
    elif action in ("PutA", "PutB"):
        who = action[-1].lower()
        address = before[2*who]
        tag = before["p"+who]
        outcome = after[who] == "won"
        if len(after["log"]["tuple"]) != n + int(outcome):
            raise RuntimeError("PUT outcome and length disagree")
        yield 127, [True, address, n, tag, log[-1] if n else 0], [False, outcome, address < n]
    elif action == "Restart":
        if before["a"] != "busy" or after["a"] != "late":
            raise RuntimeError("Expected crash with unconfirmed PUT")
        yield 127, [after["a"] == "busy", before["wal"], n, 0, 0], [True, True, False]
    elif action == "Project":
        yield 127, [False, before["wal"], n, 0, 0], [False, False, after["wal"] == before["wal"]+1]
    else:
        raise RuntimeError(f"Unknown ShardIO action {action}")


def prefix(action, before, after):
    """The final split and fresh-base decisions are also checked by the unbounded kernels."""
    if action == "Zero":
        yield 70, [[True, *before["pass"]["tuple"], False]], after["lo"]
    if action == "Observe" or (action == "Zero" and after["phase"] == "done"):
        expected = {"waiting": 2, "broken": 1, "wait": 0, "stale": None, "evict": 5, "pass": 4}
        yield 71, [not before["landed"], before["lo"], finite.OUTCOMES.index(before["fresh"]),
                   finite.OUTCOMES.index(before["actual"]), before["budget"]], expected[after["outcome"]]


def async_retention(action, before, after):
    """Use a real CheckSpec and eight-field job identity at the storage step."""
    if action != "Persist":
        return
    from . import wave3_vectors as w
    spec = w.change(w.SPEC, [6], before["pureJob"])
    job = w.PASS[1]
    settlement = [job if before["same"] else w.NEG[1], 0,
                  [w.RECEIPT_ID, [], [w.DP]] if before["closed"] else None]
    args = [before["required"], 4, 5 if before["later"] else 4,
            w.encode(job), w.encode(spec), w.encode(settlement)]
    valid = before["same"] and before["later"] and before["closed"]
    literal = valid and not before["pureJob"]
    amended = valid and (not before["pureJob"] or before["required"])
    if after["retained"] != (amended if before["amended"] else literal):
        raise RuntimeError("Async Check DispatchJobRecord mismatch")
    yield 153, args, [before["pureJob"], literal, amended]


def ledger(action, before, after):
    """The graph relation checks each edge. Also query its scalar ledger step."""
    events = {"Offer": 0, "Commit": 1, "Finish": 2, "Reboot": 3}
    if action in events:
        names = ("empty", "running", "never", "settled")
        yield 154, [names.index(before["state"]), events[action]], names.index(after["state"])


def promotion(action, before, after):
    """Compare the exact typed selectors, then audit the two-signer Check decision."""
    if action == "Admit":
        peer = before["peer"]
        amended = before["amended"]
        allowed = peer == 8 if amended else peer != 1
        if after["together"] != allowed:
            raise RuntimeError("Async promotion selector mismatch")
        yield 161, [peer, amended], [allowed, peer != 1, peer == 8]
    if action == "Project" and before["peer"] == 0:
        yield 162, [before["together"], before["reverse"]], after["promoted"]


def bisect_search(action, before, after):
    """Build the terminal wire session and original history for the TLC report."""
    if action != "Report":
        return
    from . import wave3_vectors as w
    observed = [True, *[{"pass": True, "fail": False, "skip": None}[i]
                        for i in finite.seq(before["results"])], False]
    tips = [0, 2, 4]
    lo, hi, outer, inner = w.probe_path(tips, observed)
    if (after["lo"], after["hi"], after["probes"]) != (lo, hi, len(outer)+len(inner)):
        raise RuntimeError("Two-level search drift")
    revs = [bytes([i])*32 for i in range(5)]
    drift = before["drift"]
    policy = w.encode(w.POLICY_CHECK)
    rows = [[[f"c{i}", rev, w.BOB, w.BOB, 9, rev, revs[i-1] if i else None, w.TREE, 10, i in tips],
             None if drift and i == 2 else policy] for i, rev in enumerate(revs)]
    doc = [1, w.ULID, "ds", "main", w.CHECK, revs[-1], drift, revs, tips, observed,
           2, lo, hi, after["probes"]]
    event = ([0, [hi, revs[hi], f"c{hi}", after["selected"] == hi]] if hi == lo+1 else
             [1, [lo+1, hi, revs[lo+1:hi+1]]])
    yield 165, [4, w.encode(doc), w.encode(rows), before["automatic"]], [
        outer, inner, drift, w.encode(event)]


def drain_race(action, before, after):
    """Check acquisition or renewal at the cut from the race model."""
    if action not in ("Acquire", "Renew", "Drain", "Deploy"):
        return
    s = before
    owner = s["owner"]
    epoch = s["epoch"]
    args = [[s["gen"], s["now"], s["granted"], s["phase"] != 0],
            [epoch, owner, owner, s["start"], s["stop"]], [1, 1, 1 if action == "Renew" else 2],
            owner, 3 if action == "Renew" else 4]
    live = epoch == s["gen"] and s["start"] <= s["now"] < s["stop"]
    # Restrict to actions at which the alternate operation cannot succeed.
    if action == "Renew":
        yield 166, args, [True, [1, 1, 1, 1, after["stop"]], None]
    if action == "Acquire":
        yield 166, args, [False, None, [s["gen"], 2, 2, s["now"], after["stop"]]]
    if action == "Deploy":
        yield 166, args, [False, None, None]
    if action == "Drain":
        args[0][3] = True
        yield 166, args, [live, None, None]

def slot_recovery(action, before, after):
    """Check each handoff against the independent survivor predicate."""
    if action == "Handoff":
        s = before
        good = [s["blocker"] != i for i in range(1, 5)]
        args = [s["per"], s["restricted"], s["stopped"], s["retired"],
                s["uid"] == 1, s["uid"] == 4, good[0], good[1], True, good[2], good[3]]
        yield 122, args, [after["issued"], False, after["issued"]]

def lineage(action, before, after):
    prior, end = before["generation"], after["generation"]
    prior_box = [prior]*before["outbox"]
    next_box = [end]*after["outbox"]
    yield 176, [prior, prior_box, end, next_box, action == "RestoreLineageReset"], after["delta"]


def delete_restore(_, before, after):
    """Distinguish provider observers from the fields available on reopen."""
    def visible(s):
        return [("online", "offline", "ready").index(s["phase"]),
                bool(members(s["due"])), bool(members(s["intent"])-members(s["definitive"])),
                s["copy"], s["present"]]

    def outcome(s):
        late = members(s["issued"]) - members(s["applied"])
        fenced = members(s["intent"]) - members(s["definitive"])
        return [visible(s), late <= fenced,
                s["phase"] == "offline" or late <= members(s["due"])]
    schema = finite.MODELS["DeleteRestore"]
    yield 191, [schema.state(before), schema.state(after)], [
        *outcome(after), visible(before) == visible(after)]


def cleanup(_, before, after):
    labels = ("failed", "cancelled", "never")
    args = [labels.index(before["reported"]), before["same"], before["proof"], before["fences"],
            before["deploy"], before["effect"], before["fresh"]]
    # The oracle decides all three stages at once. Check the prefix
    # actually emitted on this edge without supplying expected decisions.
    yield 195, [*args, after["phase"]], [after["recorded"], after["available"], after["retry"]]


def release_ids(action, before, after):
    if action in ("ReserveA", "ReserveB"):
        # The model embeds the toy coordinate at 4*generation+serial.
        # Compare with the real 26-character encoding and its inverse.
        key = after["a" if action == "ReserveA" else "b"]
        gen, serial = divmod(key, 4)
        width = b"0"*12
        name = width + bytes([48+gen]) + width + bytes([48+serial])
        yield 160, [before["generation"], before["high"]], [name, after["high"], gen, serial]
    else:
        schema = finite.MODELS["ReleaseIds"]
        yield 202, [schema.state(after)], [
            after["generation"], after["high"], after["lateA"] or after["lateB"],
            after["putA"] and after["putB"], not after["a"] or not after["b"] or after["a"] != after["b"]]


ADAPTERS = {"ReleaseIds": release_ids, "SettlementCleanup": cleanup, "DeleteRestore": delete_restore, "TraceLineage": lineage, "SlotRecovery": slot_recovery, "DrainRace": drain_race, "ReleaseBisect": bisect_search, "PromotionOrder": promotion, "RunnerLedger": ledger, "AsyncRetention": async_retention, "PrefixBisect": prefix, "ShardIO": shard_io, "Watched": watched, "PassExpiry": pass_expiry, "OfflineWindow": offline, "AttemptRace": attempts, "Coframe": coframe, "ExportRecovery": export_recovery, "InheritedReplay": inherited, "RetryInstall": install, "SweepRace": sweep,
            "QueueReplay": delivery, "QueueRestore": allocator}


def graph_only(action, before, after):
    """These machines compare full, typed successors via finite.MODELS."""
    return ()


ADAPTERS.update(dict.fromkeys(rings.MACHINES, graph_only))


def decisions(name, action, before, after, label):
    try:
        calls = list(ADAPTERS[name](action, before, after))
        if name in finite.MODELS:
            # TLC reports Log(i), etc. Work exposes the existential LogAny
            # labels to the graph traversal. Preserve i in the corpus and
            # normalize only for the finite relation on the two full states.
            tag = action
            if name == "DeleteRestore" and action in corpus.KEYS[name]:
                corpus.arguments(name, action, before, after)
                tag += "Any"
            calls.append(finite.MODELS[name].edge(tag, before, after))
        for op, args, expected in calls:
            yield f"{label} {action} op={op}", oracle.encode([1, op, *args]), oracle.encode([1, 0, expected])
    except (TypeError, KeyError, IndexError, ValueError) as err:
        raise RuntimeError(f"Unmapped decision in {label}") from err


def fixtures(rows):
    for row in corpus.by_id(rows):
        if row["model"] not in ADAPTERS or row["kind"] != "witness":
            continue
        if row["mode"] != "Safe":
            raise RuntimeError("Expected a Safe witness")
        count = 0
        steps = row["steps"]
        for i, (src, dst) in enumerate(zip(steps, steps[1:]), 1):
            for case in decisions(row["model"], dst["action"], src["state"], dst["state"],
                                  f"{row['id']} step {i}"):
                yield case
                count += 1
        if not count:
            raise RuntimeError(f"No projected decisions for {row['id']}")


def summary(rows):
    witnesses = Counter(row["model"] for row in rows if row["model"] in ADAPTERS and row["kind"] == "witness")
    cases = list(fixtures(rows))
    content = b"".join(oracle.frame(raw) + oracle.frame(expected) for _, raw, expected in cases)
    return (f"PASS projections  {len(cases)} Lean decisions from {sum(witnesses.values())} Safe paths "
            f"in {len(witnesses)} models, SHA-256 {hashlib.sha256(content).hexdigest()}")
