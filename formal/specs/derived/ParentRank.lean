import LineHistory

/- PS-WIRE-DER-01. Traverse the base first, then the Evolog edges
   in original order. Keep the first occurrence of each vertex.
   Merge evidence and graph compression have different width limits. -/
namespace Wvn.ParentRank

def unique (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x::xs =>
    if x ∈ seen then unique seen xs else x :: unique (x::seen) xs

def rank (base : Option Nat) (parents : List Nat) := unique [] (base.toList ++ parents)

theorem membership (xs seen : List Nat) : x ∈ unique seen xs ↔ x ∈ xs ∧ x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [unique]
  | cons y ys ih =>
    rw [unique]
    split <;> simp only [ih,List.mem_cons] <;> grind

theorem once (xs seen : List Nat) : (unique seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih _
    · simp [membership,ih]

theorem untouched (fresh : (seen ++ xs).Nodup) : unique seen xs = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.nodup_append,List.nodup_cons,List.mem_cons] at fresh
    have old : x ∉ seen := fun h => fresh.2.2 x h x (Or.inl rfl) rfl
    rw [unique,if_neg old]
    congr 1
    apply ih
    simp only [List.nodup_append,List.nodup_cons,List.mem_cons]
    refine ⟨⟨old,fresh.1⟩,fresh.2.1.2,?_⟩
    intro a m b n eq
    rcases m with rfl|prior
    · exact fresh.2.1.1 (eq.symm ▸ n)
    · exact fresh.2.2 _ prior b (Or.inr n) eq

theorem baseFirst (p : Nat) (xs : List Nat) :
    rank (some p) xs = p :: unique [p] xs ∧ p ∉ unique [p] xs := by
  simp [rank,unique,membership]

theorem append (a b seen : List Nat) :
    ∃ ys, unique seen (a ++ b) = unique seen a ++ ys := by
  induction a generalizing seen with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.cons_append, unique, unique]
    split
    · exact ih _
    · obtain ⟨ys,e⟩ := ih (x::seen)
      exact ⟨ys,by rw [e]; rfl⟩

theorem noSkip (hit : (rank base parents).find? predicate = some v) :
    ∃ earlier later, rank base parents = earlier ++ v::later ∧ predicate v = true ∧
      ∀ p ∈ earlier, predicate p = false := by
  obtain ⟨ok,a,b,h,miss⟩ := List.find?_eq_some_iff_append.mp hit
  exact ⟨a,b,h,ok,by simpa using miss⟩

theorem extraBase :
    (List.range 64).length = 64 ∧ (rank (some 64) (List.range 64)).length = 65 := by
  have good : ([] ++ ([64] ++ List.range 64)).Nodup := by simp [List.nodup_range]
  rw [rank,show (some 64).toList = [64] by rfl,untouched good]
  simp

#print axioms membership
#print axioms once
#print axioms untouched
#print axioms baseFirst
#print axioms append
#print axioms noSkip
#print axioms extraBase

end Wvn.ParentRank
