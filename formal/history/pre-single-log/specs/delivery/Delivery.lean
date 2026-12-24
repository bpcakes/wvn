/-
§4.2 and §10.2. A flight is identified by its complete physical request
key. This cold-generation result assumes in-flight and completed entries
are retained through one burst. Eviction or retry starts additional work.
-/
namespace Wvn.Delivery

def flights : List Nat → List Nat
  | [] => []
  | k :: ks => if k ∈ ks then flights ks else k :: flights ks

theorem served (keys : List Nat) (k : Nat) : k ∈ flights keys ↔ k ∈ keys := by
  induction keys with
  | nil => simp [flights]
  | cons a xs ih =>
    by_cases found : a ∈ xs
    · simp [flights,found,ih]
      exact fun same => same.symm ▸ found
    · simp [flights,found,ih]

theorem once (keys : List Nat) : (flights keys).Nodup := by
  induction keys with
  | nil => simp [flights]
  | cons a xs ih =>
    by_cases found : a ∈ xs
    · simpa [flights,found] using ih
    · simp [flights,found,List.nodup_cons,served,ih]

theorem count {xs planned : List Nat} (unique : xs.Nodup)
    (subset : ∀ k, k ∈ xs → k ∈ planned) : xs.length ≤ planned.length := by
  induction xs generalizing planned with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    have present := subset k (.head _)
    have shorter : ∀ j, j ∈ ks → j ∈ planned.erase k := by
      intro j member
      have diff : j ≠ k := fun same => unused (same ▸ member)
      exact (List.mem_erase_of_ne diff).mpr (subset j (.tail _ member))
    have less := ih tail shorter
    rw [List.length_erase_of_mem present] at less
    have positive : planned.length > 0 := by
      cases planned with
      | nil => contradiction
      | cons => exact Nat.succ_pos _
    rw [List.length_cons]
    omega

theorem hydrationBound (keys : List Nat) (packs : List (List Nat)) (limit : Nat)
    (bounded : ∀ requests, requests ∈ packs → requests.length ≤ limit)
    (planned : ∀ k, k ∈ keys → k ∈ packs.flatten) :
    (flights keys).length ≤ packs.length * limit := by
  apply Nat.le_trans (count (once keys) (fun k h => planned k ((served keys k).mp h)))
  clear planned
  induction packs with
  | nil => simp
  | cons requests rest ih =>
    have first := bounded _ (.head _)
    have tail := ih (fun xs hx => bounded xs (.tail _ hx))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

-- With unrestricted distinct byte ranges, even one Pack can have n
-- distinct keys. Exact-range deduplication alone proves no uniform bound.
theorem distinctRanges (n : Nat) : (flights (List.range n)).length = n := by
  have a := count (once (List.range n)) (fun k => (served (List.range n) k).mp)
  have b := count (List.nodup_range (n := n)) (fun k => (served (List.range n) k).mpr)
  rw [List.length_range] at a b
  exact Nat.le_antisymm a b

-- Proposed cursor semantics within one authority lineage. A cursor counts
-- the consumed prefix of the committed append-only stream. Visibility
-- filtering must advance this cursor even if a page yields no visible item.
variable {E : Type}

def page (log : List E) (cursor size : Nat) := (log.drop cursor).take size

theorem contiguous (log : List E) (cursor a b : Nat) :
    page log cursor a ++ page log (cursor+a) b = page log cursor (a+b) := by
  unfold page
  rw [List.take_add,List.drop_drop]

theorem reconnect (old appended : List E) : (old ++ appended).drop old.length = appended :=
  List.drop_left

theorem visiblePages (log : List E) (allowed : E → Bool) (cursor a b : Nat) :
    (page log cursor a).filter allowed ++ (page log (cursor+a) b).filter allowed =
    (page log cursor (a+b)).filter allowed := by
  rw [← List.filter_append,contiguous]

#print axioms count
#print axioms served
#print axioms once
#print axioms hydrationBound
#print axioms distinctRanges
#print axioms contiguous
#print axioms reconnect
#print axioms visiblePages
end Wvn.Delivery
