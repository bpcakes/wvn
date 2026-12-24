import BundleScope

/- PS-PROJ-08. Authentication is a distinct premise. PS-WIRE-JF-01
   supplies the global and selected scope commitments. This theorem uses
   the resulting per-slot decisions to prove completeness of the fold. -/
namespace Wvn.BundleCompleteness
open BundleScope

variable {B D S : Type}

def disclosedBit : Slot B D → Bool
  | .openEntry _ => true
  | .stub _ => false

def required (r : String) (entries : List (Entry B)) :=
  entries.map (visible (some r))

def complete (bits : List Bool) (slots : List (Slot B D)) :=
  slots.map disclosedBit == bits

theorem maskComplete (leaf : Nat → Entry B → D) (xs : List (Entry B)) :
    complete (required r xs) (mask leaf (some r) n xs) = true := by
  simp only [complete,beq_iff_eq,required]
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [mask]
    cases test : visible (some r) a <;> simp [disclosedBit,ih,test]

theorem omitted (leaf : Nat → Entry B → D) (visibleHere : visible (some r) entry = true) :
    complete (required r [entry]) [Slot.stub (Body := B) (leaf 0 entry)] = false := by
  simp [complete,required,disclosedBit,visibleHere]

-- Authentication obligations after verifying the header and the per-slot
-- commitment. BoundAll covers every index, including omitted ones.
inductive Bound (leaf : Nat → Entry B → D) (i : Nat) (e : Entry B) : Slot B D → Prop where
  | disclosed : Bound leaf i e (.openEntry e)
  | hidden : Bound leaf i e (.stub (leaf i e))

def BoundAll (leaf : Nat → Entry B → D) (n : Nat) :
    List (Entry B) → List (Slot B D) → Prop
  | [], [] => True
  | e::es, y::ys => Bound leaf n e y ∧ BoundAll leaf (n+1) es ys
  | _,_ => False

theorem uniqueDisclosure (binding : BoundAll leaf n entries slots)
    (all : complete (required r entries) slots = true) :
    slots = mask leaf (some r) n entries := by
  induction entries generalizing n slots with
  | nil => cases slots <;> simp_all [BoundAll,mask]
  | cons x xs ih =>
    cases slots with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hit,tail⟩ := binding
      simp only [complete,beq_iff_eq,required,List.map_cons,List.cons.injEq] at all
      have rest := ih tail (by simpa only [complete,beq_iff_eq,required] using all.2)
      cases hit with
      | disclosed =>
        have vis : visible (some r) x = true := all.1.symm
        simp [mask,rest,vis]
      | hidden =>
        have vis : visible (some r) x = false := all.1.symm
        simp [mask,rest,vis]

def run (step : S → Entry B → S) (s : S) (slots : List (Slot B D)) :=
  slots.foldl (fun t x => match x with | .openEntry e => step t e | .stub _ => t) s

-- A hidden slot may not affect the selected Repository's projection.
-- A multi-Repository event needs a separately verifiable per-repo effect.
theorem projectedReplay (step : S → Entry B → S) (s : S)
    (hidden : ∀ t e, visible (some r) e = false → step t e = t)
    (binding : BoundAll leaf n entries slots)
    (all : complete (required r entries) slots = true) :
    run step s slots = entries.foldl step s := by
  rw [uniqueDisclosure binding all]
  clear all binding
  induction entries generalizing n s with
  | nil => rfl
  | cons a xs ih =>
    rw [mask,List.foldl_cons]
    cases h : visible (some r) a
    · simp only [Bool.false_eq_true,if_false,hidden s a h]
      exact ih (n := n+1) s
    · simp only [if_true]
      exact ih (n := n+1) (step s a)

-- Candidate authorization projection. Repository-private subrecords are
-- disclosed separately, even when the outer action is global.
def select (r : String) (owners : List String) := owners.filter (· == r)

theorem privateFields (m : k ∈ select r owners) : k = r :=
  beq_iff_eq.mp (List.mem_filter.mp m).2

theorem localFields (r : String) (xs ys : List String) :
    select r (xs ++ r::ys) = select r xs ++ r::select r ys := by
  simp [select,List.filter_append]

theorem ownershipConflict (r f : String) {fields : List String} (ne : r ≠ f)
    (full : f ∈ fields) (privacy : ∀ k ∈ fields, k = r) : False :=
  ne (privacy f full).symm

#print axioms maskComplete
#print axioms omitted
#print axioms uniqueDisclosure
#print axioms projectedReplay
#print axioms privateFields
#print axioms localFields
#print axioms ownershipConflict

end Wvn.BundleCompleteness
