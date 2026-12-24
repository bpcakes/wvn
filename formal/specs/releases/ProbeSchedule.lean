import PolicyBisect
/- PS-MUT-REL-01. The first search operates on batch indices, the
   second on revision indices. A missing midpoint is an observation,
   never a bad endpoint. No monotonicity of the check is needed. -/
namespace Wvn.ProbeSchedule
open Regression SearchDecision

def queries (o : Observations) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, a, b =>
    if b ≤ a+1 then [] else
    let m := (a+b)/2
    m :: match o m with
        | none => []
        | some true => queries o k m b
        | some false => queries o k a m

theorem limits (o : Observations) (k a b : Nat) :
    (queries o k a b).length ≤ k ∧
    ∀ x ∈ queries o k a b, a < x ∧ x < b := by
  induction k generalizing a b with
  | zero => simp [queries]
  | succ k ih =>
    rw [queries]
    split
    · simp
    · rename_i h
      dsimp only
      split
      · simp; omega
      · obtain ⟨len,all⟩ := ih ((a+b)/2) b
        simp only [List.length_cons,List.mem_cons]
        exact ⟨by omega,fun x mem => by
          rcases mem with rfl|hit
          · omega
          · have := all x hit; omega⟩
      · obtain ⟨len,all⟩ := ih a ((a+b)/2)
        simp only [List.length_cons,List.mem_cons]
        exact ⟨by omega,fun x mem => by
          rcases mem with rfl|hit
          · omega
          · have := all x hit; omega⟩

theorem indeterminate (o : Observations) (fuel : Nat)
    (start : Interval o a b) (enough : b-a ≤ fuel)
    (gap : (scan o fuel a b).1+1 ≠ (scan o fuel a b).2) :
    ∃ x ∈ queries o fuel a b, o x = none := by
  induction fuel generalizing a b with
  | zero => have := start.ordered; omega
  | succ k ih =>
    have := start.ordered
    rw [scan] at gap
    rw [queries]
    split
    · rename_i stop
      rw [if_pos stop] at gap
      dsimp only at gap
      omega
    · rename_i wide
      rw [if_neg wide] at gap
      dsimp only at gap ⊢
      split
      · rename_i obsAt
        exact ⟨_,List.mem_cons_self,obsAt⟩
      · rename_i obsAt
        rw [obsAt] at gap
        obtain ⟨x,m,e⟩ := ih (a := (a+b)/2) (b := b) ⟨by omega,obsAt,start.bad⟩
          (by omega) gap
        exact ⟨x,List.mem_cons_of_mem _ m,e⟩
      · rename_i obsAt
        rw [obsAt] at gap
        obtain ⟨x,m,e⟩ := ih (a := a) (b := (a+b)/2) ⟨by omega,start.good,obsAt⟩
          (by omega) gap
        exact ⟨x,List.mem_cons_of_mem _ m,e⟩

def outer (h : History) := scan (obs h ∘ tip h) (batches h) 0 (batches h)

def plan (h : History) :=
  (queries (obs h ∘ tip h) (batches h) 0 (batches h)).map (tip h) ++
  (if (outer h).1+1 = (outer h).2 then
    queries (obs h) h.results.length (tip h (outer h).1) (tip h (outer h).2)
  else [])

theorem fits (h : History) (n : h.results.length ≤ 65536) (t : h.tips.length ≤ 65536) :
    (plan h).length < 2^32 := by
  have a := (limits (obs h ∘ tip h) (batches h) 0 (batches h)).1
  have b := (limits (obs h) h.results.length (tip h (outer h).1) (tip h (outer h).2)).1
  simp only [plan,List.length_append,List.length_map]
  unfold batches at a ⊢
  split
  · omega
  · rw [List.length_nil]; omega

theorem inside (ok : valid h = true) :
    (bracket h).1 < (bracket h).2 ∧ (bracket h).2 < h.results.length := by
  have hit := (actual ok).bad
  refine ⟨(actual ok).ordered,?_⟩
  apply Classical.byContradiction; intro go
  simp [obs,List.getElem?_eq_none (Nat.le_of_not_gt go)] at hit

theorem unknown (ok : valid h = true) (gap : (bracket h).1+1 ≠ (bracket h).2) :
    ∃ i ∈ plan h, obs h i = none := by
  obtain ⟨init,incr⟩ := endpoints ok
  have a : Interval (obs h ∘ tip h) (outer h).1 (outer h).2 :=
    (preserves init (batches h)).2.2
  have lim : (outer h).2 ≤ batches h := (preserves init (batches h)).2.1
  have b : Interval (obs h) (tip h (outer h).1) (tip h (outer h).2) :=
    ⟨incr _ _ a.ordered lim,a.good,a.bad⟩
  by_cases adj : (outer h).1+1 = (outer h).2
  · have size : tip h (outer h).2 < h.results.length := by
      have e := b.bad
      apply Classical.byContradiction; intro no
      simp [obs,List.getElem?_eq_none (Nat.le_of_not_gt no)] at e
    have eq := adj
    unfold outer at eq
    simp only [bracket,narrowBounds,eq,if_true] at gap
    obtain ⟨x,hit,none⟩ := indeterminate _ h.results.length b (by omega) gap
    rw [plan, if_pos adj]
    exact ⟨x, List.mem_append_right _ hit, none⟩
  · obtain ⟨x,hit,none⟩ := indeterminate _ (batches h) init (by omega) adj
    exact ⟨tip h x,List.mem_append_left _ (List.mem_map_of_mem hit),none⟩

#print axioms limits
#print axioms indeterminate
#print axioms fits
#print axioms inside
#print axioms unknown

end Wvn.ProbeSchedule
