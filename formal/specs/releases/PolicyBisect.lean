import SearchDecision
/- PS-MUT-REL-01. Policy equality is required throughout the original
   interval, even if an intermediate change was undone. An indeterminate
   probe never becomes a Boolean failure. -/
namespace Wvn.PolicyBisect
open SearchDecision Regression

structure Session where
  history : History
  policies : List Nat

def samePolicy (s : Session) :=
  decide (s.policies.length = s.history.results.length) &&
    s.policies.all (fun d => decide (some d = s.policies.head?))

def run (s : Session) := regression s.history (samePolicy s)

theorem action (hit : run s = some (answer,some j)) :
    samePolicy s = true ∧ 0 < j ∧ obs s.history (j-1) = some true ∧
    obs s.history j = some false := onlyAdjacent hit

theorem noPolicyGap (hit : run s = some (answer,some j)) (a : x ∈ s.policies)
    (b : y ∈ s.policies) : x = y := by
  have stable := (Bool.and_eq_true_iff.mp (action hit).1).2
  simp only [List.all_eq_true,decide_eq_true_eq] at stable
  exact Option.some.inj ((stable x a).trans (stable y b).symm)

theorem decision (ok : valid s.history = true) :
    (∃ result, run s = some (result,some j)) ↔
      (bracket s.history).2 = (bracket s.history).1+1 ∧ samePolicy s = true ∧
      j = (bracket s.history).2 := by
  have interval := actual ok
  simp only [run, regression,ok,if_true,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,automatic⟩
    obtain ⟨policy,index,adj,_⟩ := adjacentOnly interval automatic
    exact ⟨adj,policy,index⟩
  · rintro ⟨adj,enabled,rfl⟩
    exact ⟨_,rfl,by rw [report,if_pos adj.symm,autoRevert,if_pos enabled]⟩

theorem unknown (ok : valid s.history = true)
    (wide : (bracket s.history).2 ≠ (bracket s.history).1+1) :
    run s = some (.ambiguousCulpritRange ((bracket s.history).1+1) (bracket s.history).2,none) :=
  noAuto ok wide

def sample (middle : Option Bool) (policies : List Nat) : Session :=
  ⟨⟨[some true,middle,some false],[0,2],2⟩,policies⟩

theorem examples :
    run (sample none [1,1,1]) = some (.ambiguousCulpritRange 1 2,none) ∧
    run (sample (some true) [1,1,1]) = some (.exactRevision 2,some 2) ∧
    run (sample (some false) [1,2,1]) = some (.exactRevision 1,none) ∧
    run (sample (some true) [1]) = some (.exactRevision 2,none) := by decide

#print axioms action
#print axioms noPolicyGap
#print axioms decision
#print axioms unknown
#print axioms examples

end Wvn.PolicyBisect
