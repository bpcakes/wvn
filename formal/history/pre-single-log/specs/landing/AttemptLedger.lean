import FailureSet
/- sharded MUT-QUE-03. A row is already authenticated against the issued
   Check execution. A failure is deterministic with complete output
   and cleanup. Other outcomes never enter this projection. -/
namespace Wvn.AttemptLedger
open FailureSet

structure Record where
  fields : Fields
  passed : Bool
  deriving DecidableEq

abbrev Ledger := List Record

def primary (x : Record) := (x.fields.entry.repo,x.fields.check,x.fields.attempt)

abbrev Unique (xs : Ledger) := (xs.map primary).Nodup

def same (t : Target) (r : Record) := decide (r.fields = bind t r.fields.attempt)

def valid (t : Target) (r : Record) :=
  same t r && decide (QueueAdmission.Valid r.fields.attempt)

def matching (t : Target) (passed : Bool) (xs : Ledger) :=
  xs.filter fun r => valid t r && decide (r.passed = passed)

def pass (t : Target) (xs : Ledger) := !(matching t true xs).isEmpty

def live (key : Option QueueAdmission.Key) (t : Target) (tip : Nat) :=
  decide (key = some t.entry ∧ QueueAdmission.Valid t.entry.admission ∧ tip = t.baseRev)

-- Negative control omitting the CheckSatisfied veto.
def withoutReuse (key : Option QueueAdmission.Key) (t : Target) (tip : Nat)
    (baseOK : Bool) (xs : Ledger) :=
  live key t tip && baseOK && !pass t xs && decide (t.retries < (matching t false xs).length)

-- This kernel takes the current failure period as input. LiveAttempt
-- checks historical uniqueness before applying the live receipt veto.
def guarded (key : Option QueueAdmission.Key) (t : Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) :=
  withoutReuse key t tip baseOK xs && !reusable

def fresh (key : Option QueueAdmission.Key) (t : Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) (r : Record) :=
  live key t tip && valid t r && decide (primary r ∉ xs.map primary) &&
    (r.passed || (baseOK && !pass t xs && !reusable))

def ingest (key : Option QueueAdmission.Key) (t : Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) (r : Record) :=
  if fresh key t tip baseOK reusable xs r then r :: xs else xs

-- Re-evaluate only on a fresh delivery. The authorization to ingest a
-- Pass or failure, policy binding and fresh T_0 evidence come from the caller.
def deliver (key : Option QueueAdmission.Key) (t : Target) (tip : Nat)
    (baseOK reusable : Bool) (xs : Ledger) (r : Record) :=
  if fresh key t tip baseOK reusable xs r then
    (r :: xs,guarded key t tip baseOK reusable (r :: xs))
  else (xs,false)

variable {xs : Ledger} {r : Record} {t : Target}

theorem matched : r ∈ matching t result xs ↔
    r ∈ xs ∧ r.fields = bind t r.fields.attempt ∧
      QueueAdmission.Valid r.fields.attempt ∧ r.passed = result := by
  simp [matching,valid,same,and_assoc]

theorem passing : pass t xs = true ↔ ∃ r ∈ xs, r.fields = bind t r.fields.attempt ∧
    QueueAdmission.Valid r.fields.attempt ∧ r.passed = true := by
  have eq : pass t xs = true ↔ ∃ r, r ∈ matching t true xs := by
    unfold pass
    cases matching t true xs <;> simp
  simp only [eq,matched]

theorem unique (u : Unique xs) : Unique (deliver key t tip b c xs r).1 := by
  unfold deliver
  split
  · rename_i h
    simp only [fresh,Bool.and_eq_true,decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨h.1.2,u⟩
  · exact u

theorem stored : (deliver key t tip b c xs r).1 = ingest key t tip b c xs r := by
  simp [deliver,ingest]; split <;> rfl

theorem duplicate (again : primary r ∈ xs.map primary) :
    deliver key t tip b c xs r = (xs,false) := by simp [deliver,fresh,again]

theorem stale (old : key ≠ some t.entry ∨ tip ≠ t.baseRev ∨
    r.fields ≠ bind t r.fields.attempt) :
    deliver key t tip b c xs r = (xs,false) := by
  rcases old with h|h|h <;> simp [deliver,fresh,live,valid,same,h]

theorem lateFailure (failed : r.passed = false) (veto : pass t xs = true ∨ c = true) :
    deliver key t tip b c xs r = (xs,false) := by
  rcases veto with h|h <;> simp [deliver,fresh,failed,h]

theorem missingBase (failed : r.passed = false) :
    deliver key t tip false c xs r = (xs,false) := by simp [deliver,fresh,failed]

theorem onPass (ok : r.passed = true) : (deliver key t tip b c xs r).2 = false := by
  unfold deliver
  split
  · rename_i h
    have counted : pass t (r :: xs) = true := by
      simp only [fresh,valid,same,Bool.and_eq_true,decide_eq_true_eq] at h
      exact passing.mpr ⟨r,.head _,h.1.1.2.1,h.1.1.2.2,ok⟩
    simp [guarded,withoutReuse,counted]
  · rfl

theorem observed (hit : r ∈ xs) :
    r ∈ (deliver key t tip b c xs x).1 := by
  unfold deliver; split <;> simp [hit]

theorem persists (prior : pass t xs = true) :
    pass t (deliver key t tip b c xs x).1 = true := by
  obtain ⟨z,mem,e⟩ := passing.mp prior
  exact passing.mpr ⟨z,observed mem,e⟩

theorem evicts : (deliver key t tip b c xs r).2 = true ↔
    fresh key t tip b c xs r = true ∧ key = some t.entry ∧
    QueueAdmission.Valid t.entry.admission ∧ tip = t.baseRev ∧ b = true ∧
    pass t (r :: xs) = false ∧ t.retries + 1 ≤ (matching t false (r :: xs)).length ∧
    c = false := by
  unfold deliver
  split <;> simp_all [guarded,withoutReuse,live,and_assoc]
  intros; rfl

theorem differentAttempts (u : Unique xs) :
    ((matching t v xs).map fun x => x.fields.attempt).Nodup := by
  have keys : (matching t v xs).Pairwise (fun a b => primary a ≠ primary b) :=
    List.Pairwise.filter _ (List.pairwise_map.mp u)
  apply List.pairwise_map.mpr
  refine keys.imp_of_mem ?_
  intro a b ha hb ne eq
  have aok := (matched.mp ha).2.1
  have bok := (matched.mp hb).2.1
  apply ne
  unfold primary
  rw [aok,bok,eq]

def row (t : Target) (x : Record) : Row :=
  ⟨x.fields,x.fields.attempt,t.check,t.baseTree,t.candidate,true⟩

def select (t : Target) (xs : Ledger) :=
  ((matching t false xs).take (t.retries + 1)).map (row t)

theorem subset (hit : x ∈ select t xs) :
    matchesTarget t x ∧ ∃ a ∈ xs, a.passed = false ∧ row t a = x := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨seen,h,_,v⟩ := matched.mp (List.mem_of_mem_take mem)
  exact ⟨⟨h,rfl,rfl,rfl,rfl⟩,a,seen,v,rfl⟩

theorem threshold (u : Unique xs) :
    accept key t (select t xs) = true ↔ key = some t.entry ∧
    QueueAdmission.Valid t.entry.admission ∧ t.retries < (matching t false xs).length := by
  rw [FailureSet.exact]
  constructor
  · rintro ⟨isLive,validId,size,_⟩
    simp only [select,List.length_map,List.length_take] at size
    exact ⟨isLive,validId,by omega⟩
  · rintro ⟨isLive,validId,enough⟩
    refine ⟨isLive,validId,?_,?_,fun _ h => (subset h).1⟩
    · simp [select,Nat.min_eq_left enough]
    · simp only [select,List.map_map]
      exact List.pairwise_map.mpr (List.Pairwise.take
        (List.pairwise_map.mp (differentAttempts (t := t) (v := false) u)))

theorem compiled (u : Unique xs) :
    guarded key t tip b c xs = true ↔ accept key t (select t xs) = true ∧
      tip = t.baseRev ∧ b = true ∧ pass t xs = false ∧ c = false := by
  simp only [threshold u,guarded,withoutReuse,live,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true']
  exact ⟨fun ⟨⟨⟨⟨⟨a,v,eq⟩,ok⟩,f⟩,n⟩,p⟩ => ⟨⟨a,v,n⟩,eq,ok,f,p⟩,
    fun ⟨⟨a,v,n⟩,eq,ok,f,p⟩ => ⟨⟨⟨⟨⟨a,v,eq⟩,ok⟩,f⟩,n⟩,p⟩⟩

#print axioms matched
#print axioms passing
#print axioms unique
#print axioms stored
#print axioms duplicate
#print axioms stale
#print axioms lateFailure
#print axioms missingBase
#print axioms onPass
#print axioms observed
#print axioms persists
#print axioms evicts
#print axioms differentAttempts
#print axioms subset
#print axioms threshold
#print axioms compiled
end Wvn.AttemptLedger
