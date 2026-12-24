import TargetLedger
import ShardedReplay
/- §§3.1 Step 4, 6.4 and 9.4. Use one Repository projection for
   local Runner and target state. A malformed target history makes
   the projection unusable. Evidence is normalized by an explicitly
   supplied authority and driver view at the winning decision. -/
namespace Wvn.EffectJournal
open JournalProjection EffectRecord JobBinding

def GoodRow (op : ExternalOp) (r : Row) :=
  r.key.op = op ∧ r.key.origin.kind = .deployStep ∧
  r.key.origin.job = op.stepName ∧ r.key.origin.repo = op.repo ∧
  r.issued ≤ r.cursor ∧ r.cursor < JournalFrame.maxSQL-1 ∧
  r.used.Nodup ∧ r.key.origin.attempt ∈ r.used

def Good (t : Table) := ∀ op r, t op = some r → GoodRow op r

def Consistent (s : State) := ∀ t, s.targets = some t → Good t
def Usable (s : State) := ∃ t, s.targets = some t ∧ Good t

theorem initial : Usable ({} : State) := by
  exact ⟨_,rfl,by simp [Good]⟩

theorem wrote (ok : Good t) (fresh : GoodRow op r) : Good (put t op r) := by
  intro target row hit
  by_cases same : target = op
  · subst target
    simp [put] at hit
    exact hit ▸ fresh
  · exact ok target row (by simpa [put,same] using hit)

theorem started (kind : q.kind = .deployStep) (owner : op.repo = q.binding.repo)
    (stepName : op.stepName = q.key.1) (bound : n < JournalFrame.maxSQL-1)
    (unique : used.Nodup) (fresh : q.key.2 ∉ used) :
    GoodRow op (start ⟨origin q,op,q.target⟩ n used) := by
  exact ⟨rfl,kind,stepName.symm,owner.symm,Nat.le_refl _,bound,
    List.nodup_cons.mpr ⟨fresh,unique⟩,.head _⟩

theorem onIssue (ok : Good t) (hit : dispatch (some t) q n = some u) : Good u := by
  by_cases kind : q.kind = .deployStep
  · simp [dispatch,kind,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨op,_,⟨owner,_,name,bound⟩,prior⟩ := hit
    cases old : t op with
    | none =>
      rw [old] at prior
      simp at prior
      subst u
      apply wrote ok
      exact started kind owner name (by omega) (by simp) (by simp)
    | some past =>
      rw [old] at prior
      simp [Option.bind_eq_some_iff] at prior
      obtain ⟨r,prior,rfl⟩ := prior
      apply wrote ok
      have hist := (ok _ _ old).2.2.2.2.2.2.1
      have new := (singleUse prior).2.2.2.2.1
      simp [replace,guard,Option.bind_eq_some_iff] at prior
      rw [←prior.2]
      exact started kind owner name (by omega) hist new
  · rw [ordinary kind] at hit
    exact Option.some.inj hit ▸ ok

theorem onDecision (ok : Good t) (hit : resolve (some t) e = some u) : Good u := by
  simp [resolve,Option.bind_eq_some_iff] at hit
  obtain ⟨prev,read,next,winner,rfl⟩ := hit
  obtain ⟨op,kind,name,repo,time,_,unique,used⟩ := ok _ _ read
  obtain ⟨_,later,bound,_,_,_,rfl⟩ := recorded winner
  apply wrote ok
  exact ⟨op,kind,name,repo,Nat.le_trans time (Nat.le_of_lt later),bound,unique,used⟩

theorem preserve (ok : Consistent s) (cmd : Entry) : Consistent (step s cmd) := by
  intro t hit
  cases cmd with
  | dispatchJob q n =>
    change dispatch s.targets q n = some t at hit
    cases h : s.targets with
    | none => rw [h] at hit; contradiction
    | some earlier => exact onIssue (ok _ h) (by rwa [h] at hit)
  | decideTargetEffect e =>
    change resolve s.targets e = some t at hit
    cases h : s.targets with
    | none => rw [h] at hit; contradiction
    | some earlier => exact onDecision (ok _ h) (by rwa [h] at hit)
  | forceRelease => simp [step] at hit; split at hit <;> exact ok _ hit
  | _ => apply ok t; simpa [step] using hit

theorem replayConsistent (ok : Consistent s) (log : List Entry) : Consistent (project s log) := by
  induction log generalizing s with
  | nil => exact ok
  | cons cmd rest ih => exact ih (preserve ok cmd)

theorem sticky (bad : s.targets = none) (log : List Entry) :
    (project s log).targets = none := by
  induction log generalizing s with
  | nil => exact bad
  | cons cmd rest ih =>
    apply ih (s := step s cmd)
    cases cmd <;> simp [step,bad,dispatch,resolve]
    split <;> first | rfl | exact bad

-- Facts are supplied at the decision ordinal. Opening a Repository
-- after replay requires both admissible sources and a usable table.
def Authorized (sourceAt : Nat → Key → Source → Option EffectDecision.Evidence)
    (r : Row) (e : Record) :=
  ∃ evidence, sourceAt e.ordinal e.key e.source = some evidence ∧
    evidence.operator = e.source.operator ∧
    EffectDecision.decideEffect r.phase evidence e.decision = some (outcome e.decision)

structure Checked (sourceAt : Nat → Key → Source → Option EffectDecision.Evidence)
    (r : Row) (e : Record) : Prop where
  sameKey : e.key = r.key
  later : r.cursor < e.ordinal
  bound : e.ordinal < JournalFrame.maxSQL-1
  verified : Authorized sourceAt r e

theorem lower (ok : Checked sourceAt r e) :
    accept r e = some {r with latest := some e} := by
  obtain ⟨eq,newer,bound,evidence,_,source,decision⟩ := ok
  obtain ⟨_,follows,_,supported,_⟩ := EffectDecision.exact.mp decision
  have shape : validDecision e.decision = true := by
    cases tag : e.decision with
    | notApplied =>
      rw [tag] at supported
      obtain ⟨a,b,_⟩ := EffectDecision.authoritative supported
      simp [validDecision,a,b]
    | _ => rfl
  have reviewed : r.phase = .halted → e.source.operator ≠ none := by
    intro halted
    rw [halted] at decision
    obtain ⟨actor,has,_⟩ := EffectDecision.afterUnknown decision
    rw [←source,has]
    simp
  unfold accept guard
  rw [if_pos] <;> first | rfl | exact ⟨eq,newer,bound,follows,shape,reviewed⟩

theorem decision (base : s.targets = some t) (read : t e.key.op = some r)
    (ok : Checked sourceAt r e) :
    (step s (.decideTargetEffect e)).targets =
      some (put t e.key.op {r with latest := some e}) ∧
    (step s (.decideTargetEffect e)).pending = s.pending := by
  simp [step,base,resolve,read,lower ok]

theorem localOnly (s : State) (o : Origin) (n : Nat) (pins : ReceiptPacks) :
    (step s (.settleJob o n pins)).targets = s.targets := rfl

theorem afterSettlement (base : s.targets = some t)
    (fresh : t op = none) (deploy : externalBound q op)
    (bound : n < JournalFrame.maxSQL-1) (later : n < j) (cursor : Nat) :
    let log := [Entry.dispatchJob q n,.settleJob (origin q) j pins]
    let db := project (project s (log.take cursor)) (log.drop cursor)
    ¬Recovery.Uncertain db q ∧
    db.targets = some (put t op (start ⟨origin q,op,q.target⟩ n [])) := by
  dsimp only
  rw [JournalProjection.cut]
  constructor
  · have done := JournalProjection.settleLater s q n j pins later
    simp [Recovery.Uncertain,done]
  · change (step (step s (.dispatchJob q n)) (.settleJob _ _ _)).targets = _
    rw [localOnly]
    change dispatch s.targets q n = _
    rw [base,physical deploy bound fresh]

theorem halted (base : s.targets = some t) (read : t e.key.op = some r)
    (ok : Checked sourceAt r e) (unknown : e.decision = .unknown) :
    let db := step s (.decideTargetEffect e)
    ∃ table row, db.targets = some table ∧ table e.key.op = some row ∧
      row.unresolved ∧ row.phase = .halted ∧ ∀ k n, replace row k n = none := by
  have proof := lower ok
  exact ⟨_,_,(decision base read ok).1,by simp [put],
    (blocked (k := e.key) (n := 0) proof unknown).2.1,
    (blocked (k := e.key) (n := 0) proof unknown).1,fun k n => (blocked proof unknown).2.2⟩

theorem noEarly (base : s.targets = some t) (read : t e.key.op = some r)
    (early : e.ordinal ≤ r.cursor) (later : List Entry) :
    ¬Usable (project (step s (.decideTargetEffect e)) later) := by
  have stale : (step s (.decideTargetEffect e)).targets = none := by
    simp [step,resolve,base,read,accept,guard,failure,Option.bind,Nat.not_lt_of_ge early]
  simp [Usable,sticky stale]

theorem resultAtCut (s : State) (logs : List (JournalFrame.Frame ShardedReplay.Fact))
    (cursor : Nat) :
    let restored := ShardedReplay.replay (ShardedReplay.replay s (logs.take cursor))
      (logs.drop cursor)
    (restored.targets,restored.pending) =
     ((ShardedReplay.replay s logs).targets,(ShardedReplay.replay s logs).pending) := by
  simp [ShardedReplay.splitFrame]

abbrev SourceAt := Nat → Key → Source → Option EffectDecision.Evidence

-- This is the target component of admission. The complete transition
-- also needs JobRecords.Dispatch, physical custody and frame validity.
def admissible (sourceAt : SourceAt) (s : State) : Entry → Prop
  | .decideTargetEffect e => ∃ t row, s.targets = some t ∧ t e.key.op = some row ∧
      Checked sourceAt row e
  | .dispatchJob q n => (dispatch s.targets q n).isSome
  | _ => True

inductive Verified (v : SourceAt) : State → List Entry → Prop where
  | empty : Verified v s []
  | next (ok : admissible v s e) (rest : Verified v (step s e) xs) : Verified v s (e :: xs)

theorem usableStep (ready : Usable s) (ok : admissible v s e) : Usable (step s e) := by
  obtain ⟨t,here,good⟩ := ready
  have preserved := preserve (s := s) (by
    intro t' other
    rw [here] at other
    exact Option.some.inj other ▸ good) e
  have live : (step s e).targets.isSome = true := by
    cases e with
    | dispatchJob => exact ok
    | decideTargetEffect record =>
      obtain ⟨table,row,known,prior,authorized⟩ := ok
      rw [(decision known prior authorized).1]
      rfl
    | forceRelease =>
      simp [step,here]
      split <;> simp [here]
    | _ => simp [step,here]
  obtain ⟨next,eq⟩ := Option.isSome_iff_exists.mp live
  exact ⟨next,eq,preserved _ eq⟩

theorem service (ready : Usable s) (ok : Verified v s entries) :
    Usable (project s entries) := by
  induction ok with
  | empty => exact ready
  | next h _ ih => exact ih (usableStep ready h)

theorem resume (ready : Usable s) (ok : Verified v s entries) (cursor : Nat) :
    Usable (project (project s (entries.take cursor)) (entries.drop cursor)) := by
  rw [JournalProjection.cut]
  exact service ready ok

theorem usedOnce (base : s.targets = some t) (read : t op = some old)
    (bound : externalBound q op) (valid : admissible v s (.dispatchJob q n)) :
    old.phase = .authorized ∧ old.cursor < n ∧ q.key.2 ∉ old.used ∧
    ∃ table row, (step s (.dispatchJob q n)).targets = some table ∧ table op = some row ∧
      row.phase = .pending ∧ row.used = q.key.2 :: old.used ∧
      row.key.op = op ∧ row.key.env = old.key.env ∧ ∀ k j, replace row k j = none := by
  obtain ⟨kind,logged,repo,operation,name⟩ := bound
  change (dispatch s.targets q n).isSome = true at valid
  rw [base] at valid
  have enabled : q.kind = .deployStep := kind
  obtain ⟨tab,valid⟩ := Option.isSome_iff_exists.mp valid
  simp [dispatch,kind,logged,repo,operation,name,guard,read,Option.bind_eq_some_iff] at valid
  obtain ⟨time,r,created,_⟩ := valid
  obtain ⟨auth,later,_,env,newId,history,pending,identity,_⟩ := singleUse created
  refine ⟨auth,later,newId,put t op r,r,?_,by simp [put],pending,history,?_,by rw [identity]; exact env,?_⟩
  · have fit : n < JournalFrame.maxSQL-1 := by omega
    simp [step,dispatch,base,enabled,logged,repo,operation,name,guard,read,fit,created]
  · simp [identity]
  · exact fun _ _ => consumed created

#print axioms initial
#print axioms wrote
#print axioms started
#print axioms onIssue
#print axioms onDecision
#print axioms preserve
#print axioms replayConsistent
#print axioms sticky
#print axioms lower
#print axioms decision
#print axioms localOnly
#print axioms afterSettlement
#print axioms halted
#print axioms noEarly
#print axioms resultAtCut
#print axioms usableStep
#print axioms service
#print axioms resume
#print axioms usedOnce
end Wvn.EffectJournal
