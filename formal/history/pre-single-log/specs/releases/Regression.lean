import PrefixSearch
import QualifiedLanding
/- §9.1. The first search is over batch-tip indices. The second is over
   Revision indices inside that particular batch. These theorems identify
   an adjacent observation boundary, not a unique causal explanation. -/
namespace Wvn.Regression
open PrefixSearch

def batch (pass : Nat → Bool) (tip : Nat → Nat) (budget count : Nat) :=
  search (pass ∘ tip) budget 0 count

def locate (pass : Nat → Bool) (tip : Nat → Nat) (outer inner count : Nat) :=
  let i := batch pass tip outer count
  search pass inner (tip i) (tip (i+1))

theorem twoLevels (pass : Nat → Bool) (tip : Nat → Nat) (outer inner count maxBatch : Nat)
    (nonempty : 0 < count) (outerBudget : count ≤ 2^outer)
    (innerBudget : maxBatch ≤ 2^inner)
    (sizes : ∀ i, i < count → tip i < tip (i+1) ∧ tip (i+1) - tip i ≤ maxBatch)
    (good : pass (tip 0) = true) (bad : pass (tip count) = false) :
    let i := batch pass tip outer count
    let j := locate pass tip outer inner count
    i < count ∧ tip i ≤ j ∧ j < tip (i+1) ∧ pass j = true ∧ pass (j+1) = false := by
  obtain ⟨_,lt,lo,hi⟩ := adjacent (pass ∘ tip) outer 0 count nonempty good bad outerBudget
  have limits := sizes _ lt
  exact ⟨lt,adjacent pass inner _ _ limits.1 lo hi (Nat.le_trans limits.2 innerBudget)⟩

abbrev Observations := Nat → Option Bool
def Compatible (observations : Observations) (run : Nat → Bool) :=
  ∀ i result, observations i = some result → run i = result

def SafeBoundary (o : Observations) (i : Nat) :=
  o i = some true ∧ o (i+1) = some false

theorem determinate (ok : SafeBoundary o i) (actual : Compatible o run) :
    run i = true ∧ run (i+1) = false :=
  ⟨actual _ _ ok.1,actual _ _ ok.2⟩

theorem skip (unknown : o (i+1) = none) : ¬ SafeBoundary o i := by
  intro known
  have no := known.2
  rw [unknown] at no
  contradiction

def skipped : Observations := fun i =>
  if i = 0 then some true else if i = 1 then none else some false

theorem ambiguous :
    let early := fun i : Nat => decide (i = 0)
    let late := fun i : Nat => decide (i ≤ 1)
    Compatible skipped early ∧ Compatible skipped late ∧
      early 0 = true ∧ early 1 = false ∧ late 1 = true ∧ late 2 = false := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩ <;> intro i result seen <;>
    unfold skipped at seen <;> split at seen <;> simp_all <;> omega

theorem noAutomaticBoundary :
    skipped 0 = some true ∧ skipped 2 = some false ∧
    ¬ SafeBoundary skipped 0 ∧ ¬ SafeBoundary skipped 1 := by
  simp [SafeBoundary,skipped]

-- A retained block must preserve actual observations, not just digest
-- identity. An adjacent compressed pair alone need not be adjacent in the DAG.
theorem expandBlock (run : Nat → Bool) (i j : Nat) (before : i < j)
    (all : ∀ x, i ≤ x → x < j → run x = run i)
    (good : run i = true) (bad : run j = false) :
    run (j-1) = true ∧ run j = false :=
  ⟨(all (j-1) (by omega) (by omega)).trans good,bad⟩

-- The reported interval is in original Revision order, after expanding
-- any elided hops. Only an observed adjacent boundary enables auto_revert.
inductive ReleaseCheckRegressed where
  | exactRevision (index : Nat)
  | ambiguousCulpritRange (first last : Nat)
  deriving DecidableEq

def report (good bad : Nat) : ReleaseCheckRegressed :=
  if good+1 = bad then .exactRevision bad else .ambiguousCulpritRange (good+1) bad

def autoRevert (enabled : Bool) : ReleaseCheckRegressed → Option Nat
  | .exactRevision j => if enabled then some j else none
  | .ambiguousCulpritRange .. => none

structure Interval (o : Observations) (lo hi : Nat) : Prop where
  ordered : lo < hi
  good : o lo = some true
  bad : o hi = some false

theorem uncertainRange (interval : Interval o lo hi) (several : hi ≠ lo+1) (enabled : Bool) :
    lo+1 < hi ∧ report lo hi = .ambiguousCulpritRange (lo+1) hi ∧
    autoRevert enabled (report lo hi) = none := by
  have := interval.ordered
  exact ⟨by omega,by simp [report,Ne.symm several],by simp [report,Ne.symm several,autoRevert]⟩

theorem adjacentOnly (interval : Interval o lo hi)
    (chosen : autoRevert enabled (report lo hi) = some j) :
    enabled = true ∧ j = hi ∧ hi = lo+1 ∧ SafeBoundary o lo := by
  by_cases h : hi = lo+1
  · subst hi
    simp [report,autoRevert] at chosen
    exact ⟨chosen.1,chosen.2.symm,rfl,interval.good,interval.bad⟩
  · rw [(uncertainRange interval h enabled).2.2] at chosen
    contradiction

theorem indeterminateReport :
    Interval skipped 0 2 ∧ report 0 2 = .ambiguousCulpritRange 1 2 ∧
    autoRevert true (report 0 2) = none :=
  ⟨⟨by decide,rfl,rfl⟩,rfl,rfl⟩

-- Bounded observations in the presence of Indeterminate. A missing
-- midpoint never becomes an endpoint. Stop and report the surviving
-- interval if we cannot establish a smaller bracket at this level.
def scan (o : Observations) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, hi => (lo,hi)
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then (lo,hi) else
    let mid := (lo+hi)/2
    match o mid with
    | none => (lo,hi)
    | some true => scan o fuel mid hi
    | some false => scan o fuel lo mid

theorem preserves (orig : Interval o lo hi) (fuel : Nat) :
    let pair := scan o fuel lo hi
    lo ≤ pair.1 ∧ pair.2 ≤ hi ∧ Interval o pair.1 pair.2 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,orig⟩
  | succ fuel ih =>
    rw [scan]
    split
    · exact ⟨Nat.le_refl _,Nat.le_refl _,orig⟩
    · rename_i gap
      dsimp only
      split
      · exact ⟨Nat.le_refl _,Nat.le_refl _,orig⟩
      · rename_i pass
        obtain ⟨left,right,interval⟩ := ih ⟨by omega,pass,orig.bad⟩
        exact ⟨by omega,right,interval⟩
      · rename_i fail
        obtain ⟨left,right,interval⟩ := ih ⟨by omega,orig.good,fail⟩
        exact ⟨left,by omega,interval⟩

-- Batch indices and original Revision indices are distinct. Expand the
-- first pair to real indices before applying the automatic-action rule.
def narrowBounds (o : Observations) (tip : Nat → Nat) (outer inner count : Nat) :=
  let pair := scan (o ∘ tip) outer 0 count
  if pair.1+1 = pair.2 then scan o inner (tip pair.1) (tip pair.2)
  else (tip pair.1,tip pair.2)

theorem originalInterval (start : Interval (o ∘ tip) 0 count)
    (increasing : ∀ i j, i < j → j ≤ count → tip i < tip j) (outer inner : Nat) :
    let pair := narrowBounds o tip outer inner count
    Interval o pair.1 pair.2 := by
  let indices := scan (o ∘ tip) outer 0 count
  obtain ⟨_,bound,obs⟩ := preserves start outer
  have expanded : Interval o (tip indices.1) (tip indices.2) :=
    ⟨increasing _ _ obs.ordered bound,obs.good,obs.bad⟩
  unfold narrowBounds
  dsimp only
  split
  · exact (preserves expanded inner).2.2
  · exact expanded

theorem actualBoundary (start : Interval (o ∘ tip) 0 count)
    (increasing : ∀ i j, i < j → j ≤ count → tip i < tip j) (outer inner : Nat)
    (chosen : let pair := narrowBounds o tip outer inner count
              autoRevert enabled (report pair.1 pair.2) = some j) :
    enabled = true ∧ 0 < j ∧ o (j-1) = some true ∧ o j = some false := by
  obtain ⟨policy,index,adjacent,good,bad⟩ :=
    adjacentOnly (originalInterval start increasing outer inner) chosen
  rw [index,adjacent]
  exact ⟨policy,by omega,by simpa using good,bad⟩

theorem skippedInterior :
    let tip := fun i : Nat => i * 2
    let pair := narrowBounds skipped tip 1 1 1
    SafeBoundary (skipped ∘ tip) 0 ∧ pair = (0,2) ∧
    report pair.1 pair.2 = .ambiguousCulpritRange 1 2 ∧
    autoRevert true (report pair.1 pair.2) = none :=
  ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩

theorem exactInterior :
    let o : Observations := fun i => some (decide (i < 2))
    let pair := narrowBounds o (fun i => 2*i) 2 2 2
    pair = (1,2) ∧ autoRevert true (report pair.1 pair.2) = some 2 ∧
    autoRevert false (report pair.1 pair.2) = none :=
  ⟨rfl,rfl,rfl⟩

open Evidence QualifiedLanding

-- A sufficient criterion for eliding a passing hop. Both selections use
-- one configuration and one Receipt. The external narrow-scope classifier
-- distinguishes a proper subset of the Tree from a strict whole-Tree run.
structure Elide (reg : Registry) (policy : Nat) (narrow : Check → Prop)
    (c : Check) (r : Receipt) (a b : Context) : Prop where
  strict : c.strict = true
  restricted : narrow c
  live : ∃ p, Passed reg (reg.configuration policy c) p
  earlier : selected reg policy a c r
  later : selected reg policy b c r

theorem compressionKey (e : Elide reg policy narrow c r a b) :
    c.strict = true ∧ narrow c ∧ (∃ p, Passed reg (reg.configuration policy c) p) ∧
    a.repo = b.repo ∧ a.digest a.candidate c.scope = b.digest b.candidate c.scope ∧
    (c.diffRelative = true → a.digest a.base c.scope = b.digest b.base c.scope) ∧
    a.taintGen a.repo (a.digest a.candidate c.scope) =
      b.taintGen b.repo (b.digest b.candidate c.scope) := by
  obtain ⟨x,first⟩ := evidence e.earlier
  obtain ⟨y,last⟩ := evidence e.later
  obtain rfl := Option.some.inj (first.bound.1.symm.trans last.bound.1)
  refine ⟨e.strict,e.restricted,e.live,first.bound.2.1.symm.trans last.bound.2.1,
    first.scope.symm.trans last.scope,?_,?_⟩
  · intro diff
    have := first.base.symm.trans last.base
    simpa [diff] using this
  · rw [← first.scope,← last.scope]
    exact first.bound.2.2.2.2.symm.trans last.bound.2.2.2.2

-- Passing observations from the selected Receipt can fill only the
-- validated part of a gap. Apply the adjacency rule in the original order.
theorem expandedBoundary {ctx : Nat → Context} {run : Nat → Bool}
    (pass : ∀ i, selected reg policy (ctx i) c r → run i = true)
    (all : ∀ k, lo ≤ k → k < hi → Elide reg policy narrow c r (ctx lo) (ctx k))
    (before : lo < hi) (bad : run hi = false) : run (hi-1) = true ∧ run hi = false :=
  ⟨pass _ (all _ (by omega) (by omega)).later,bad⟩

#print axioms twoLevels
#print axioms determinate
#print axioms skip
#print axioms ambiguous
#print axioms noAutomaticBoundary
#print axioms expandBlock
#print axioms uncertainRange
#print axioms adjacentOnly
#print axioms indeterminateReport
#print axioms preserves
#print axioms originalInterval
#print axioms actualBoundary
#print axioms skippedInterior
#print axioms exactInterior
#print axioms compressionKey
#print axioms expandedBoundary
end Wvn.Regression
