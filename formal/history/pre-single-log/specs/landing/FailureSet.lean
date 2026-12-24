import QueueAdmission
/- §7.2. A SignedFailureReport names the base Revision. The execution
   checks the corresponding base Tree and candidate Tree independently.
   The signed projection includes the attempt inside the report, as
   well as the attempt on the outer settlement. -/
namespace Wvn.FailureSet
open QueueAdmission

structure Fields where
  entry : Key
  baseRev : Nat
  check : Nat
  digest : Nat
  attempt : Nat
  deriving DecidableEq

structure Target where
  entry : Key
  baseRev : Nat
  check : Nat
  digest : Nat
  baseTree : Nat
  candidate : Nat
  retries : Nat

def bind (t : Target) (attempt : Nat) : Fields :=
  ⟨t.entry,t.baseRev,t.check,t.digest,attempt⟩

structure Row where
  fields : Fields
  attempt : Nat
  check : Nat
  baseTree : Nat
  candidate : Nat
  verified : Bool
  deriving DecidableEq

abbrev matchesTarget (t : Target) (x : Row) :=
  x.fields = bind t x.attempt ∧ x.check = t.check ∧
  x.baseTree = t.baseTree ∧ x.candidate = t.candidate ∧ x.verified = true

abbrev Eligible (live : Option Key) (t : Target) (rows : List Row) :=
  live = some t.entry ∧ Valid t.entry.admission ∧
  rows.length = t.retries + 1 ∧ (rows.map Row.attempt).Nodup ∧
  ∀ x ∈ rows, matchesTarget t x

def accept (live : Option Key) (t : Target) (rows : List Row) :=
  decide (Eligible live t rows)

theorem exact : accept live t rows = true ↔ Eligible live t rows := by simp [accept]

theorem stale (hit : x ∈ rows) (different : x.fields ≠ bind t x.attempt) :
    accept live t rows = false :=
  Bool.eq_false_iff.mpr fun ok => different (((exact.mp ok).2.2.2.2 x hit).1)

theorem duplicated (again : ¬ (rows.map Row.attempt).Nodup) :
    accept live t rows = false :=
  Bool.eq_false_iff.mpr fun ok => again (exact.mp ok).2.2.2.1

theorem consumed (ok : accept live t rows = true) :
    matchesLive live t.entry (rows.map fun x => x.fields.entry) = true := by
  obtain ⟨isLive,valid,enough,_,all⟩ := exact.mp ok
  refine QueueAdmission.exact.mpr ⟨isLive,valid,?_,?_⟩
  · intro empty
    have := congrArg List.length empty
    simp only [List.length_map,List.length_nil] at this
    omega
  · intro k member
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp member
    rw [(all x hit).1]
    rfl

#print axioms exact
#print axioms stale
#print axioms duplicated
#print axioms consumed
end Wvn.FailureSet
