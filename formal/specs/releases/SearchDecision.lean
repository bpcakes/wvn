import Regression
/- §§7.2 and 9.1. Arrays are in original Revision order, including
   the good baseline at index zero. Reject a malformed bracket. -/
namespace Wvn.SearchDecision
open PrefixSearch Regression

def observed (xs : List Bool) (i : Nat) := xs[i]?.getD false
def prefixBoundary (xs : List Bool) : Option Nat :=
  let n := xs.length - 1
  if 0 < n ∧ observed xs 0 = true ∧ observed xs n = false then
    some (search (observed xs) n 0 n)
  else none

theorem boundary (ok : prefixBoundary xs = some j) :
    j+1 < xs.length ∧ observed xs j = true ∧ observed xs (j+1) = false := by
  unfold prefixBoundary at ok
  dsimp only at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    have budget : xs.length-1-0 ≤ 2^(xs.length-1) := by
      simpa using (Nat.le_of_lt (Nat.lt_two_pow_self (n := xs.length-1)))
    obtain ⟨_,lt,pass,fail⟩ := adjacent _ _ _ _ h.1 h.2.1 h.2.2 budget
    exact ⟨by omega,pass,fail⟩
  · contradiction

def verdict (queued : Bool) (lo : Nat) (fresh actual : Outcome) (remaining : Nat) :=
  if queued then some (decideEviction lo fresh actual remaining) else none

theorem late : verdict false lo fresh actual n = none := rfl
theorem eviction (yes : verdict queued lo fresh actual n = some .evict) :
    queued = true ∧ (lo = 0 → fresh = .pass) ∧ actual = .signedFailure ∧ n = 0 := by
  cases queued with
  | false => contradiction
  | true => exact ⟨rfl,guarded (Option.some.inj yes)⟩

structure History where
  results : List (Option Bool)
  tips : List Nat
  maxBatch : Nat

def obs (h : History) (i : Nat) := h.results[i]?.join
def tip (h : History) (i : Nat) := h.tips[i]?.getD h.results.length
def batches (h : History) := h.tips.length-1

def valid (h : History) :=
  decide (0 < batches h ∧ tip h 0 = 0 ∧ tip h (batches h)+1 = h.results.length ∧
    obs h 0 = some true ∧ obs h (tip h (batches h)) = some false) &&
  (List.range (batches h)).all fun i =>
    decide (tip h i < tip h (i+1) ∧ tip h (i+1) - tip h i ≤ h.maxBatch)

theorem endpoints (ok : valid h = true) :
    Interval (obs h ∘ tip h) 0 (batches h) ∧
    (∀ i j, i < j → j ≤ batches h → tip h i < tip h j) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨size,start,_,pass,fail⟩,steps⟩ := ok
  refine ⟨⟨size,by simpa [Function.comp_def,start] using pass,fail⟩,?_⟩
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro less bound
    have next := (steps j bound).1
    by_cases same : i = j
    · exact same.symm ▸ next
    exact Nat.lt_trans (ih (by omega) (by omega)) next

def bracket (h : History) :=
  narrowBounds (obs h) (tip h) (batches h) h.results.length (batches h)

def regression (h : History) (enabled : Bool) : Option (ReleaseCheckRegressed × Option Nat) :=
  if valid h then
    let r := report (bracket h).1 (bracket h).2
    some (r,autoRevert enabled r)
  else none

theorem actual (ok : valid h = true) :
    Interval (obs h) (bracket h).1 (bracket h).2 :=
  originalInterval (endpoints ok).1 (endpoints ok).2 _ _

theorem onlyAdjacent (action : regression h enabled = some (r,some j)) :
    enabled = true ∧ 0 < j ∧ obs h (j-1) = some true ∧ obs h j = some false := by
  unfold regression at action
  split at action
  · rename_i ok
    exact actualBoundary (endpoints ok).1 (endpoints ok).2 (batches h) h.results.length
      (Prod.mk.inj (Option.some.inj action)).2
  · contradiction

theorem noAuto (ok : valid h = true) (gap : (bracket h).2 ≠ (bracket h).1 + 1) :
    regression h enabled = some (.ambiguousCulpritRange ((bracket h).1+1) (bracket h).2,none) := by
  obtain ⟨_,out,_⟩ := uncertainRange (actual ok) gap enabled
  simp only [regression,ok,if_true,out]
  rfl

#print axioms boundary
#print axioms late
#print axioms eviction
#print axioms endpoints
#print axioms actual
#print axioms onlyAdjacent
#print axioms noAuto

end Wvn.SearchDecision
