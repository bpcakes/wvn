import RegressionWire
/- sharded WIRE-REL-02 and sharded MUT-REL-02. Reconstruct the two-phase midpoint
   schedule in original Revision indices. The tested positions distinguish
   unprobed nulls from actual Indeterminate results on a completed search. -/
namespace Wvn.ProbePath
open Regression SearchDecision

def probes (o : Observations) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,lo,hi =>
    if hi ≤ lo+1 then [] else
    let m := (lo+hi)/2
    m :: match o m with
         | none => []
         | some true => probes o n m hi
         | some false => probes o n lo m

theorem interior (hit : i ∈ probes o n lo hi) : lo < i ∧ i < hi := by
  induction n generalizing lo hi with
  | zero => simp [probes] at hit
  | succ n ih =>
    rw [probes] at hit
    split at hit
    · contradiction
    · simp only [List.mem_cons] at hit
      rcases hit with rfl | later
      · omega
      split at later
      · contradiction
      · have := ih later
        omega
      · have := ih later
        omega

theorem distinct : (probes o n lo hi).Nodup := by
  induction n generalizing lo hi with
  | zero => simp [probes]
  | succ n ih =>
    rw [probes]
    split
    · simp
    · dsimp only
      split
      · simp
      · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (interior h).1,ih⟩
      · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (interior h).2,ih⟩

theorem measured : (probes o n lo hi).length ≤ n := by
  induction n generalizing lo hi with
  | zero => simp [probes]
  | succ n ih =>
    rw [probes]
    split
    · simp
    · dsimp only
      split <;> simp [ih]

-- Enough fuel forces either an original adjacent pair or a real
-- Indeterminate observation at the midpoint where narrowing stopped.
theorem finishes (iv : Interval o lo hi) (fuel : hi-lo ≤ n+1) :
    let b := scan o n lo hi
    b.2 = b.1+1 ∨ ∃ i ∈ probes o n lo hi, b.1 < i ∧ i < b.2 ∧ o i = none := by
  have lt := iv.ordered
  induction n generalizing lo hi with
  | zero => exact .inl (show hi = lo+1 by omega)
  | succ n ih =>
    rw [scan,probes]
    split
    · exact .inl (show hi = lo+1 by omega)
    · dsimp only
      split
      · rename_i missing
        exact .inr ⟨_,.head _,by omega,by omega,missing⟩
      · rename_i yes
        rw [yes]
        rcases ih (lo := (lo+hi)/2) (hi := hi) ⟨by omega,yes,iv.bad⟩ (by omega) (by omega)
          with h | ⟨i,hit,rest⟩
        · exact .inl h
        · exact .inr ⟨i,.tail _ hit,rest⟩
      · rename_i no
        rw [no]
        rcases ih (lo := lo) (hi := (lo+hi)/2) ⟨by omega,iv.good,no⟩ (by omega) (by omega)
          with h | ⟨i,hit,rest⟩
        · exact .inl h
        · exact .inr ⟨i,.tail _ hit,rest⟩

-- A change at an unprobed position cannot change the path or the result.
theorem determined (same : ∀ i ∈ probes o n lo hi, o i = other i) :
    probes o n lo hi = probes other n lo hi ∧ scan o n lo hi = scan other n lo hi := by
  induction n generalizing lo hi with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [probes] at same
    rw [probes,probes,scan,scan]
    split
    · exact ⟨rfl,rfl⟩
    · rename_i wide
      simp only [if_neg wide] at same
      have eq := same _ (.head _)
      dsimp only
      rw [←eq]
      split
      · rename_i missing
        simp [missing]
      · rename_i yes
        rw [yes]
        simp only [yes,List.mem_cons] at same
        have h := ih (lo := (lo+hi)/2) (hi := hi) fun i hit => same i (.inr hit)
        exact ⟨congrArg (List.cons _) h.1,h.2⟩
      · rename_i no
        rw [no]
        simp only [no,List.mem_cons] at same
        have h := ih (lo := lo) (hi := (lo+hi)/2) fun i hit => same i (.inr hit)
        exact ⟨congrArg (List.cons _) h.1,h.2⟩

theorem logarithmic (bound : hi-lo ≤ 2^k) : (probes o n lo hi).length ≤ k := by
  induction n generalizing lo hi k with
  | zero => simp [probes]
  | succ n ih =>
    rw [probes]
    split
    · simp
    · cases k with
      | zero => simp at bound; omega
      | succ k =>
        rw [Nat.pow_succ] at bound
        dsimp only
        rw [List.length_cons]
        apply Nat.succ_le_succ
        split
        · exact Nat.zero_le _
        · exact ih (by omega)
        · exact ih (by omega)

def outer (h : History) := scan (obs h ∘ tip h) (batches h) 0 (batches h)
def first (h : History) :=
  (probes (obs h ∘ tip h) (batches h) 0 (batches h)).map (tip h)
def second (h : History) :=
  let (l,r) := outer h
  if l+1 = r then probes (obs h) h.results.length (tip h l) (tip h r) else []

def schedule (h : History) := first h ++ second h

theorem outerInfo (good : valid h = true) :
    (outer h).2 ≤ batches h ∧ Interval (obs h ∘ tip h) (outer h).1 (outer h).2 ∧
    Interval (obs h) (tip h (outer h).1) (tip h (outer h).2) := by
  obtain ⟨_,bound,iv⟩ := preserves (endpoints good).1 (batches h)
  exact ⟨bound,iv,⟨(endpoints good).2 _ _ iv.ordered bound,iv.good,iv.bad⟩⟩

theorem lastTip (good : valid h = true) :
    tip h (batches h) + 1 = h.results.length := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
  exact good.1.2.2.1

theorem coverage (good : valid h = true) :
    (bracket h).2 = (bracket h).1+1 ∨
    ∃ i ∈ schedule h, (bracket h).1 < i ∧ i < (bracket h).2 ∧ obs h i = none := by
  obtain ⟨bound,indices,iv⟩ := outerInfo good
  have cmp := (endpoints good).2
  have hi : tip h (outer h).2 < h.results.length := by
    have := lastTip good
    rcases Nat.eq_or_lt_of_le bound with eq|lt
    · rw [eq]; omega
    · have := cmp _ _ lt (Nat.le_refl _)
      omega
  by_cases pair : (outer h).1+1 = (outer h).2
  · have eq : bracket h =
        scan (obs h) h.results.length (tip h (outer h).1) (tip h (outer h).2) := by
      unfold outer at *
      simp [bracket,narrowBounds,pair]
    rw [eq]
    rcases finishes (n := h.results.length) iv (by omega) with done|⟨i,hit,rest⟩
    · exact .inl done
    · exact .inr ⟨i,List.mem_append_right _ (by simpa [second,pair] using hit),rest⟩
  · have eq : bracket h = (tip h (outer h).1,tip h (outer h).2) := by
      unfold outer at *
      simp [bracket,narrowBounds,pair]
    rw [eq]
    have stop := finishes (n := batches h) (endpoints good).1 (by omega)
    rcases stop with done|⟨i,hit,left,right,nil⟩
    · exact False.elim (pair done.symm)
    · exact .inr ⟨tip h i,List.mem_append_left _ (List.mem_map_of_mem hit),
        cmp _ _ left (Nat.le_trans (Nat.le_of_lt right) bound),cmp _ _ right bound,nil⟩

theorem limit (good : valid h = true) (ntips : h.tips.length ≤ 65536)
    (nrevs : h.results.length ≤ 65536) : (schedule h).length ≤ 32 := by
  have a : (first h).length ≤ 16 := by
    rw [first,List.length_map]
    apply logarithmic
    unfold batches; omega
  have b : (second h).length ≤ 16 := by
    unfold second
    dsimp only
    split
    · have last := lastTip good
      have bound := (outerInfo good).1
      have top : tip h (outer h).2 ≤ tip h (batches h) := by
        rcases Nat.eq_or_lt_of_le bound with eq|lt
        · exact Nat.le_of_eq (congrArg (tip h) eq)
        · exact Nat.le_of_lt ((endpoints good).2 _ _ lt (Nat.le_refl _))
      apply logarithmic
      omega
    · exact Nat.zero_le _
  rw [schedule,List.length_append]
  omega

#print axioms interior
#print axioms distinct
#print axioms measured
#print axioms finishes
#print axioms determined
#print axioms logarithmic
#print axioms outerInfo
#print axioms lastTip
#print axioms coverage
#print axioms limit
end Wvn.ProbePath
