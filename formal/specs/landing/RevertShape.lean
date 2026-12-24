import RevertEvidence

/- PS-WIRE-LOG-05, PS-PROJ-02/06. Admission is the union of three
   tests. A dependency cut uses the tip match first and the full
   rollback match second. Neither requires retained file contents. -/
namespace Wvn.RevertShape
open RevertEvidence (compare)

structure Result where
  rollback : Bool
  inverse : Bool
  forward : Bool
  deriving DecidableEq

def valid (v : Result) := v.rollback || v.inverse || v.forward

-- Canonical form stored with the queue ledger. Preserve the three
-- observations separately while checking the landing itself.
def priority (v : Result) : Result :=
  ⟨v.rollback && !v.forward, v.inverse && !v.rollback && !v.forward, v.forward⟩

def drop (v : Result) (span : List α) :=
  if v.rollback && !v.forward then span else span.take 1

theorem accepted : valid x = true ↔
    x.rollback = true ∨ x.inverse = true ∨ x.forward = true := by
  simp [valid,or_assoc]

theorem exclusive (ok : valid x = true) :
    priority x = ⟨true,false,false⟩ ∨ priority x = ⟨false,true,false⟩ ∨
    priority x = ⟨false,false,true⟩ := by
  cases x with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> simp_all [valid,priority]

theorem idempotent : priority (priority x) = priority x := by
  cases x with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem first (selective : x.rollback = false ∨ x.forward = true) :
    drop x (bad :: tail) = [bad] := by
  rcases selective with h|h <;> simp [drop,h]

theorem entire (full : x.rollback = true) (edits : x.forward = false) :
    drop x span = span := by simp [drop,full,edits]

theorem interval {span : List α} (size : 1 < span.length) :
    drop x span = span ↔ x.rollback = true ∧ x.forward = false := by
  unfold drop
  split
  · simp_all
  · rename_i h
    have shorter : span.take 1 ≠ span := by
      intro eq
      have e := congrArg List.length eq
      simp [Nat.min_eq_left (Nat.le_of_lt size)] at e
      omega
    simp_all

theorem prefixOfInterval : (drop x span).IsPrefix span := by
  unfold drop; split
  · exact List.prefix_refl _
  · exact List.take_prefix _ _

theorem stable (sameBefore : x.rollback = y.rollback)
    (sameTip : x.forward = y.forward) : drop x span = drop y span := by
  simp only [drop,sameBefore,sameTip]

theorem retainsFix (forward : v.forward = true) : drop v (bad::tail) = [bad] :=
  first (.inr forward)

theorem retainsAdmission (acceptedAtCut : valid x = true)
    (sameBefore : x.rollback = y.rollback) (sameTip : x.forward = y.forward)
    (merge : x.inverse = true → y.inverse = true) : valid y = true := by
  rw [accepted] at acceptedAtCut ⊢
  rcases acceptedAtCut with h|h|h
  · exact .inl (sameBefore.symm.trans h)
  · exact .inr (.inl (merge h))
  · exact .inr (.inr (sameTip.symm.trans h))

-- A binary conflict before the erase switches to a justified skip on
-- rebuild. Both cuts remove the later Revision and preserve the same
-- ledger value even though the inverse observations differ.
theorem erasureWitness :
    let a : TextLines.Raw := [97,0]
    let b : TextLines.Raw := [98,0]
    let t : TextLines.Raw := [99,0]
    let live := Result.mk true (compare (some b) (some a) (some t) (some a)) false
    let cold := Result.mk true (compare none (some a) (some t) (some a)) false
    RevertEvidence.disposition 20 [21] true false = some true ∧
    live.inverse = false ∧ cold.inverse = true ∧ priority live = priority cold ∧
    drop live [14,17] = [14,17] ∧ drop cold [14,17] = [14,17] := by
  decide +kernel

#print axioms accepted
#print axioms exclusive
#print axioms idempotent
#print axioms first
#print axioms entire
#print axioms interval
#print axioms prefixOfInterval
#print axioms stable
#print axioms retainsFix
#print axioms retainsAdmission
#print axioms erasureWitness

end Wvn.RevertShape
