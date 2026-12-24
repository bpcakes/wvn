import QueuePeriod
/- PS-MUT-QUE-01. Progress after the last period change. An arbitrary
   number of sibling and duplicate observations may occur between useful
   steps. Fair dispatch means a persistently failing job eventually
   supplies a fresh, complete report, and fair append means that a
   continuously enabled eviction eventually wins its ordinal. -/
namespace Wvn.QueueProgress
open QueuePeriod

abbrev Live := Option Period

def refresh (s : Period) (u : Target) (passed : Bool) : Period :=
  if !passed && associated u s.queue then {s with queue := u} else ⟨u,[]⟩

theorem newPeriod : (refresh s u true).failures = [] := by simp [refresh]

theorem samePeriod (same : associated u s.queue = true) :
    (refresh s u false).failures = s.failures := by simp [refresh,same]

theorem transitive (left : associated u s = true) (right : associated s t = true) :
    associated u t = true := by
  rw [associated,decide_eq_true_eq] at *
  exact ⟨left.1.trans right.1,left.2.1.trans right.2.1,left.2.2.1.trans right.2.2.1,
    left.2.2.2.1.trans right.2.2.2.1,left.2.2.2.2.trans right.2.2.2.2⟩

theorem healthy (ok : Healthy s) : Healthy (refresh s u passed) := by
  unfold refresh
  split
  · rename_i h
    refine ⟨ok.1,ok.2.1,?_⟩
    intro x m
    obtain ⟨link,rest⟩ := ok.2.2 x m
    exact ⟨transitive (Bool.and_eq_true_iff.mp h).2 link,rest⟩
  · simp [Healthy,identifiers,attempts]

inductive Work (k : Nat) : Live → Live → Prop where
  | fail (lt : s.failures.length ≤ k) (fresh : admissible s report false = true) :
      Work k (some s) (some (record s report false))
  | evict (enough : ready s k false = true) : Work k (some s) none

inductive Step (k : Nat) : Live → Live → Prop where
  | work (hit : Work k s t) : Step k s t
  | sibling (matchKey : associated u s.queue = true) : Step k (some s) (some (refresh s u false))
  | wait : Step k s s

def remaining (k : Nat) : Live → Nat
  | none => 0
  | some s => (k+1-s.failures.length)+1

theorem decreases (hit : Work k s t) : remaining k t < remaining k s := by
  cases hit with
  | fail lt fresh => rw [remaining,remaining,advances fresh]; omega
  | evict _ => simp [remaining]

theorem monotone (h : Step k s t) : remaining k t ≤ remaining k s := by
  cases h with
  | wait => exact Nat.le_refl _
  | sibling eq => simp [remaining,samePeriod eq]
  | work hit => exact Nat.le_of_lt (decreases hit)

def safe : Live → Prop
  | none => True
  | some s => Healthy s

theorem preserves (h : Step k s t) (ok : safe s) : safe t := by
  cases h with
  | wait => exact ok
  | sibling _ => exact healthy ok
  | work hit =>
    cases hit with
    | fail _ _ => exact QueuePeriod.preserves ok
    | evict _ => trivial

theorem wireSize (ok : safe (some s)) (done : Step k (some s) none) :
    let ids := (identifiers s.failures).take (k+1)
    ids.length = k+1 ∧ ids.length ≤ 9 ∧ ids.Nodup := by
  cases done with
  | work hit =>
    cases hit with
    | evict pass =>
      have bound := enough pass ok
      simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at pass
      exact ⟨by simp [identifiers,Nat.min_eq_left pass.2.2],bound.2.2⟩

def Stable (k : Nat) (run : Nat → Live) (start : Nat) :=
  ∀ i ≥ start, Step k (run i) (run (i+1))

def Fair (k : Nat) (run : Nat → Live) (start : Nat) :=
  ∀ i ≥ start, run i ≠ none → ∃ j ≥ i, Work k (run j) (run (j+1))

theorem suffix (h : Stable k run start) (a : start ≤ i) (b : i ≤ j) :
    remaining k (run j) ≤ remaining k (run i) := by
  induction b with
  | refl => exact Nat.le_refl _
  | step hle ih => exact Nat.le_trans (monotone (h _ (Nat.le_trans a hle))) ih

theorem eventually (h : Stable k run start) (fair : Fair k run start) :
    ∃ i ≥ start, ∀ j ≥ i, run j = none := by
  suffices ∀ fuel i, start ≤ i → remaining k (run i) ≤ fuel →
      ∃ stop ≥ i, ∀ j ≥ stop, run j = none from this _ start (Nat.le_refl _) (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro i atStart bound
    refine ⟨i,Nat.le_refl _,?_⟩
    intro j later
    have le := Nat.le_trans (suffix h atStart later) bound
    cases state : run j <;> simp [state,remaining] at le ⊢
  | succ n ih =>
    intro i atStart bound
    by_cases stopped : run i = none
    · refine ⟨i,Nat.le_refl _,?_⟩
      intro j later
      have le := suffix h atStart later
      cases state : run j <;> simp [state,stopped,remaining] at le ⊢
    obtain ⟨j,later,work⟩ := fair i atStart stopped
    have lt := decreases work
    have le := suffix h atStart later
    obtain ⟨t,dist,last⟩ := ih (j+1) (by omega) (by omega)
    exact ⟨t,by omega,last⟩

theorem starvation (s : Period) : Stable k (fun _ => some s) i ∧
    ¬ ∃ n ≥ i, ∀ j ≥ n, (fun _ : Nat => some s) j = none := by
  exact ⟨fun _ _ => .wait,fun ⟨n,_,halt⟩ => Option.noConfusion (halt n (Nat.le_refl _))⟩

#print axioms newPeriod
#print axioms samePeriod
#print axioms transitive
#print axioms healthy
#print axioms decreases
#print axioms monotone
#print axioms preserves
#print axioms wireSize
#print axioms suffix
#print axioms eventually
#print axioms starvation

end Wvn.QueueProgress
