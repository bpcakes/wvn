import Delivery
/- §3.1. Total bytes of a set of distinct physical cache keys. Include
   the current view, the candidate view and any still-pinned earlier view
   in admission before a swap. Check RAM and NVMe budgets independently. -/
namespace Wvn.Capacity
open Delivery

def cost (size : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => size i + cost size rest

def resident (size : Nat → Nat) (cap : Nat) (need actual : List Nat) :=
  cost size actual ≤ cap ∧ ∀ i, i ∈ need → i ∈ actual

def fits (size : Nat → Nat) (cap : Nat) (need : List Nat) :=
  cost size (flights need) ≤ cap

theorem remove (size : Nat → Nat) (xs : List Nat) (i : Nat) (hit : i ∈ xs) :
    cost size xs = size i + cost size (xs.erase i) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases same : a = i
    · simp [cost,same]
    · have h := (List.mem_cons.mp hit).resolve_left (Ne.symm same)
      rw [List.erase_cons_tail (by simp [same]),cost,cost,ih h]
      omega

theorem needed (size : Nat → Nat) (xs ys : List Nat)
    (unique : xs.Nodup) (subset : ∀ i, i ∈ xs → i ∈ ys) : cost size xs ≤ cost size ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    have present := subset i (.head _)
    have rest : ∀ j, j ∈ xs → j ∈ ys.erase i := by
      intro j h
      have diff : j ≠ i := fun same => unused (same ▸ h)
      exact (List.mem_erase_of_ne diff).mpr (subset j (.tail _ h))
    rw [remove size ys i present,cost]
    exact Nat.add_le_add_left (ih _ tail rest) _

-- The check is necessary and sufficient for some resident set, after
-- evicting completely unpinned entries. Duplicate owners are charged once.
theorem admission (size : Nat → Nat) (cap : Nat) (need : List Nat) :
    fits size cap need ↔ ∃ actual, resident size cap need actual := by
  constructor
  · intro pass
    exact ⟨flights need,pass,fun i => (served need i).mpr⟩
  · rintro ⟨actual,bounded,kept⟩
    exact Nat.le_trans (needed size _ actual (once need)
      (fun i hit => kept i ((served need i).mp hit))) bounded

theorem swap (size : Nat → Nat) (cap : Nat) (old next readers : List Nat)
    (ok : fits size cap (old ++ next ++ readers)) :
    ∃ actual, resident size cap old actual ∧ resident size cap next actual ∧
      resident size cap readers actual := by
  obtain ⟨xs,bound,kept⟩ := (admission _ _ _).mp ok
  simp only [List.mem_append] at kept
  exact ⟨xs,⟨bound,fun i h => kept i (.inl (.inl h))⟩,
    ⟨bound,fun i h => kept i (.inl (.inr h))⟩,bound,fun i h => kept i (.inr h)⟩

theorem twoViews :
    let size := fun (_ : Nat) => 1
    fits size 1 [0] ∧ fits size 1 [1] ∧ fits size 1 [0,0] ∧ ¬fits size 1 [0,1] := by
  simp [fits,flights,cost]

theorem lower (size : Nat → Nat) (positive : ∀ i, 0 < size i) (keys : List Nat) :
    keys.length ≤ cost size keys := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    have h := positive k
    rw [List.length_cons,cost]
    omega

theorem finiteLimit (size : Nat → Nat) (positive : ∀ i, 0 < size i) (cap : Nat) :
    ¬ ∃ actual, resident size cap (List.range (cap+1)) actual := by
  rintro ⟨actual,bound,all⟩
  have n := count List.nodup_range all
  rw [List.length_range] at n
  have total := lower size positive actual
  omega

#print axioms remove
#print axioms needed
#print axioms admission
#print axioms swap
#print axioms twoViews
#print axioms lower
#print axioms finiteLimit
end Wvn.Capacity
