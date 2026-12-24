import EffectDecision
import EffectSettlement
/- §§3.1 Step 4, 6.4 and 9.4. One attempt's projection of the
   authenticated, contiguous Repository journal. Unrelated records
   are routed elsewhere. Malformed target records fail replay closed.
   A separate retry history preserves the operation and attempt IDs. -/
namespace Wvn.TargetLedger
open JobBinding JobRecords EffectDecision

abbrev Key := EffectSettlement.Key
structure Row where
  key : Key
  issued : Nat
  cursor : Nat
  terminal : Option TerminalKind
  phase : Phase

def issue (d : DispatchJobRecord) (n : Nat) : Option Row := do
  let b ← d.deployEffect
  guard (d.origin.kind = .deployStep ∧
    b.externalOpId = ⟨d.origin.repo,b.depId,d.origin.job,b.targetReleaseId⟩)
  return ⟨⟨d.origin,b.externalOpId,b.envId⟩,n,n,none,.pending⟩

theorem dispatch (ok : Dispatch q d) (field : d.deployEffect = some b) :
    issue d n = some ⟨⟨origin q,b.externalOpId,b.envId⟩,n,n,none,.pending⟩ := by
  obtain ⟨key,_⟩ := stepName ok field
  have shape := (deployOnly ok).mp ⟨b,field⟩
  have target := (exactTarget ok field).1
  rw [ok.1] at key
  have same := congrArg ExternalOp.stepName target
  simp only [origin] at key
  simp only at same
  have eq := key.trans same
  simp [issue,guard,field,ok.1,origin,shape,eq,←target]

def outstanding (r : Row) := r.phase = .pending ∨ r.phase = .halted

inductive Record where
  | settle (r : SettleJobRecord) (ordinal : Nat)
  | decideTarget (key : Key) (ordinal : Nat) (e : Evidence) (decision : Decision)

def applyRecord (r : Row) : Record → Option Row
  | .settle s n => do
    guard (s.origin = r.key.origin ∧ r.cursor < n ∧ r.terminal.isNone)
    return {r with cursor := n, terminal := some s.terminalKind}
  | .decideTarget k n e d => do
    guard (k = r.key ∧ r.cursor < n)
    let p ← decideEffect r.phase e d
    return {r with cursor := n, phase := p}

def replay (prior : Option Row) (events : List Record) :=
  events.foldl (fun row event => row.bind fun r => applyRecord r event) prior

theorem cut (events : List Record) (p : Option Row) (n : Nat) :
    replay (replay p (events.take n)) (events.drop n) = replay p events := by
  simp only [replay,← List.foldl_append,List.take_append_drop]

theorem failClosed (events : List Record) : replay none events = none := by
  induction events with
  | nil => rfl
  | cons _ xs ih => exact ih

theorem settlement (ok : applyRecord r (.settle s n) = some next) :
    s.origin = r.key.origin ∧ r.cursor < n ∧ r.terminal.isNone = true ∧
    next.terminal = some s.terminalKind ∧ next.phase = r.phase ∧ next.key = r.key ∧
    next.cursor = n ∧ next.issued = r.issued := by
  simp [applyRecord,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨same,later,openJob⟩,rfl⟩ := ok
  exact ⟨same,later,by simpa using openJob,rfl,rfl,rfl,rfl,rfl⟩

theorem independent (ok : applyRecord r (.settle s n) = some next) :
    outstanding next ↔ outstanding r := by
  simp [outstanding,(settlement ok).2.2.2.2.1]

theorem resolution (ok : applyRecord r (.decideTarget k n e d) = some next) :
    k = r.key ∧ r.cursor < n ∧ decideEffect r.phase e d = some next.phase ∧
    next.cursor = n ∧ next.key = r.key ∧ next.issued = r.issued ∧ next.terminal = r.terminal := by
  simp [applyRecord,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨same,later⟩,p,decision,rfl⟩ := ok
  exact ⟨same,later,decision,rfl,rfl,rfl,rfl⟩

theorem newer (inv : r.issued ≤ r.cursor) (ok : applyRecord r a = some next) :
    r.cursor < next.cursor ∧ next.issued = r.issued ∧ next.issued < next.cursor := by
  cases a with
  | settle =>
    obtain ⟨_,lt,_,_,_,_,now,same⟩ := settlement ok
    omega
  | decideTarget =>
    obtain ⟨_,lt,_,now,_,same,_⟩ := resolution ok
    omega

theorem halt (ok : applyRecord r (.decideTarget k n e .unknown) = some next) :
    outstanding next ∧ next.phase = .halted ∧ next.cursor = n := by
  obtain ⟨_,_,dec,newer,_⟩ := resolution ok
  have held : next.phase = .halted := (EffectDecision.exact.mp dec).2.2.2.2
  exact ⟨.inr held,held,newer⟩

theorem requiresReview (held : r.phase = .halted)
    (ok : applyRecord r (.decideTarget k n e d) = some next) :
    r.cursor < n ∧ stopped e.stopped = true ∧
    ∃ reason, e.operator = some reason ∧ reason.hasReason = true ∧ reason.approvers ≠ [] ∧
      ∀ a ∈ reason.approvers, a ∈ e.allowed ∧ a ∉ e.revoked := by
  obtain ⟨_,later,yes,_⟩ := resolution ok
  rw [held] at yes
  exact ⟨later,(EffectDecision.exact.mp yes).1,afterUnknown yes⟩

theorem retryProof (ok : applyRecord r (.decideTarget k n e d) = some next)
    (auth : next.phase = .authorized) :
    r.cursor < n ∧ k = r.key ∧ stopped e.stopped = true ∧
      (e.native = true ∨ (e.stopped = .never ∧ e.signedNever = true) ∨
        ∃ o, e.observation = some o ∧ o.applied = none ∧ o.excludesLate = true) := by
  obtain ⟨same,lt,yes,_⟩ := resolution ok
  rw [auth] at yes
  refine ⟨lt,same,(EffectDecision.exact.mp yes).1,?_⟩
  rcases allowedRetry yes with native | absence
  · exact .inl native.2
  · exact .inr absence.2

-- The row consulted here is the tip after replaying *all* decisions.
def retry (r : Row) (used : List Nat) (d : DispatchJobRecord) (n : Nat) : Option Row := do
  guard (r.phase = .authorized ∧ r.cursor < n ∧ r.key.origin.attempt ∈ used ∧ d.origin.attempt ∉ used)
  let fresh ← issue d n
  guard (fresh.key.op = r.key.op ∧ fresh.key.env = r.key.env)
  return fresh

theorem noEarly (no : r.phase ≠ .authorized) : retry r used d n = none := by
  simp [retry,guard,no]

theorem supersedes (ok : applyRecord r (.decideTarget k n e .unknown) = some next) :
    retry next used d j = none := noEarly (by simp [(halt ok).2.1])

theorem fresh (ok : retry r used d n = some next) :
    r.phase = .authorized ∧ r.cursor < n ∧ r.key.origin.attempt ∈ used ∧
    d.origin.attempt ∉ used ∧ issue d n = some next ∧ next.key.op = r.key.op ∧ next.key.env = r.key.env := by
  simp [retry,guard,Option.bind_eq_some_iff] at ok
  simpa only [and_assoc] using ok

theorem dispatchShape (ok : issue d n = some row) :
    row.key.origin = d.origin ∧ row.key.origin.job = row.key.op.stepName ∧
    row.key.origin.kind = .deployStep ∧ row.phase = .pending ∧
    row.terminal = none ∧ row.cursor = n ∧ row.issued = n := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨b,_,⟨deploy,shape⟩,rfl⟩ := ok
  exact ⟨rfl,by simp [shape],deploy,rfl,rfl,rfl,rfl⟩

theorem differentAttempt (ok : retry r used d n = some next) :
    next.key.origin.attempt ≠ r.key.origin.attempt ∧ next.phase = .pending ∧
    next.key.op = r.key.op ∧ next.key.env = r.key.env := by
  obtain ⟨_,_,known,newID,issued,stable⟩ := fresh ok
  obtain ⟨eq,_,_,pending,_⟩ := dispatchShape issued
  exact ⟨by rw [eq]; exact fun same => newID (same.symm ▸ known),pending,stable⟩

def jobKey : Key := ⟨origin DeliveryExample.deploy,⟨1,72,16,63⟩,5⟩
def absent : Evidence := ⟨.clean,false,none,some ⟨none,true⟩,false,none,[3],[]⟩
def late : Evidence := {absent with observation := some ⟨none,false⟩}
def operatorEvidence : Evidence := {absent with operator := some ⟨[3],true⟩}
def start := issue dispatchExample 5
def history : List Record :=
  [.settle (EffectSettlement.failed DeliveryExample.deploy) 7,
   .decideTarget jobKey 8 absent (.notApplied true true),
   .decideTarget jobKey 9 late .unknown]
def projection (events : List Record) := (replay start events).map Row.phase

theorem mixedExample :
    projection (history.take 1) = some .pending ∧
    projection (history.take 2) = some .authorized ∧
    projection history = some .halted ∧
    projection (history ++ [.decideTarget jobKey 10 absent (.notApplied true true)]) = none ∧
    projection (history ++ [.decideTarget jobKey 10 operatorEvidence (.notApplied true true)])
      = some .authorized ∧
    projection (history ++ [.decideTarget jobKey 10 {operatorEvidence with revoked := [3]}
      (.notApplied true true)]) = none := by decide

#print axioms dispatch
#print axioms cut
#print axioms failClosed
#print axioms settlement
#print axioms independent
#print axioms resolution
#print axioms newer
#print axioms halt
#print axioms requiresReview
#print axioms retryProof
#print axioms noEarly
#print axioms supersedes
#print axioms fresh
#print axioms dispatchShape
#print axioms differentAttempt
#print axioms mixedExample
end Wvn.TargetLedger
