import PolicyVotes
import IndexedCheck

/- PS-MUT-LAND-01. The resolver supplies the two complete lists of duties
   for the same candidate from the base and candidate policies. This module
   makes waiver handling explicit and checks each receipt at the same time. -/
namespace Wvn.WindowChecks

structure Duty where
  policy : CheckDecision.Policy
  snapshot : CheckDecision.Snapshot
  scopeGen : Nat

def id (d : Duty) := d.policy.key.checkId

structure Window where
  repo : Nat
  now : Nat
  tree : Nat
  repoGen : Nat
  catalog : RedactionClosure.Catalog
  erased : RedactionClosure.Tombstones
  receipts : List IndexedCheck.Evidence
  base : List Duty
  candidate : List Duty

def passes (w : Window) (d : Duty) : Bool :=
  decide (w.repo = d.policy.key.repo ∧ w.now = d.snapshot.now ∧ w.tree = d.snapshot.candidate) &&
  IndexedCheck.decideRows d.policy d.snapshot w.catalog w.erased w.repoGen d.scopeGen w.receipts

def admitted (w : Window) (authority : PolicyVotes.Context) (cut : PolicyVotes.Cut)
    (votes : List PolicyVotes.Vote) : Bool :=
  decide (w.repo = cut.repo ∧ authority.now = w.now ∧ authority.required = w.base.map id) &&
  (if cut.waived.isEmpty then votes.isEmpty else PolicyVotes.override authority cut votes) &&
  w.base.all (fun d => decide (id d ∈ cut.waived) || passes w d) &&
  w.candidate.all (passes w)

theorem both (ok : admitted w auth cut votes = true) :
    (∀ d ∈ w.base, id d ∈ cut.waived ∨ passes w d = true) ∧
    (∀ d ∈ w.candidate, passes w d = true) := by
  simp only [admitted,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.2,ok.2⟩

theorem onTip (ok : passes w d = true) :
    w.repo = d.policy.key.repo ∧ w.now = d.snapshot.now ∧ w.tree = d.snapshot.candidate ∧
    ∃ r ∈ w.receipts, IndexedCheck.authenticated w.catalog [] w.erased r = true ∧
      CheckDecision.Eligible d.policy d.snapshot r.row := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,IndexedCheck.sameRow] at ok
  obtain ⟨⟨repo,now,tree⟩,r,m,_,index,same⟩ := ok
  exact ⟨repo,now,tree,r,m,index,same⟩

theorem waived (ok : admitted w authority cut vs = true) (m : d ∈ w.base)
    (failure : passes w d = false) :
    id d ∈ cut.waived ∧ PolicyVotes.override authority cut vs = true := by
  have membership := ((both ok).1 d m).resolve_right (by simp [failure])
  have ne := List.ne_nil_of_mem membership
  have test := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
  exact ⟨membership,by simpa [List.isEmpty_iff,ne] using test⟩

theorem noBypass (m : d ∈ w.candidate) (failure : passes w d = false) :
    admitted w auth cut vs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.false_ne_true (failure.symm.trans ((both ok).2 d m))

#print axioms both
#print axioms onTip
#print axioms waived
#print axioms noBypass

end Wvn.WindowChecks
