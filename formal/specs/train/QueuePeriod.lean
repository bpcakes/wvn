import IndexedCheck
import AttemptChain
/- PS-WIRE-CHK-03 and PS-MUT-QUE-01. The 11 signed coordinates remain
   available even when matching only the five period coordinates. Paths
   and qualification must be checked before supplying a merged target. -/
namespace Wvn.QueuePeriod
open IndexedCheck

structure Target where
  repo : Nat
  branch : Nat
  change : Nat
  admission : Nat
  revision : Nat
  candidate : Nat
  checkId : Nat
  spec : Nat
  scope : Nat
  baseScope : Option Nat
  attempt : Nat
  deriving DecidableEq

def key (t : Target) := (t.admission,t.checkId,t.spec,t.scope,t.baseScope)

def associated (live report : Target) :=
  decide (live.repo = report.repo ∧ live.branch = report.branch ∧
    live.change = report.change ∧ live.revision = report.revision ∧ key live = key report)

theorem exact : associated a b = true ↔
    a.repo = b.repo ∧ a.branch = b.branch ∧ a.change = b.change ∧
    a.revision = b.revision ∧ a.admission = b.admission ∧ a.checkId = b.checkId ∧
    a.spec = b.spec ∧ a.scope = b.scope ∧ a.baseScope = b.baseScope := by
  simp [associated,key]

theorem stable : associated a {a with candidate := c, attempt := n} = true := by
  simp [associated,key]

theorem readmitted (h : a.admission ≠ b.admission) : associated a b = false := by
  simp [associated,key,h]

def veto (t : Target) (p : CheckDecision.Policy) (s : CheckDecision.Snapshot)
    (catalog erased a b rows) :=
  decide (t.repo = p.key.repo ∧ t.checkId = p.key.checkId ∧ t.spec = p.key.spec ∧
    t.candidate = s.candidate ∧ t.scope = s.scope ∧
    t.baseScope = CheckDecision.expected p s) && decideRows p s catalog erased a b rows

theorem live (ok : veto t p s c e a b xs = true) :
    t.candidate = s.candidate ∧ t.scope = s.scope ∧ t.baseScope = CheckDecision.expected p s ∧
    ∃ x ∈ xs, authenticated c [] e x = true ∧ CheckDecision.Eligible p s x.row := by
  simp only [veto,Bool.and_eq_true,decide_eq_true_eq,sameRow] at ok
  obtain ⟨⟨_,_,_,cand,scope,base⟩,x,m,_,index,matchRow⟩ := ok
  exact ⟨cand,scope,base,x,m,index,matchRow⟩

structure Failure where
  target : Target
  settlement : Nat
  deterministic : Bool
  verified : Bool
  complete : Bool

structure Period where
  queue : Target
  failures : List Failure

def identifiers (xs : List Failure) := xs.map Failure.settlement
def attempts (xs : List Failure) := xs.map (fun x => x.target.attempt)

def admissible (s : Period) (r : Failure) (satisfied : Bool) :=
  !satisfied && associated s.queue r.target && r.deterministic && r.verified && r.complete &&
  decide (r.settlement ∉ identifiers s.failures ∧ r.target.attempt ∉ attempts s.failures)

def record (s : Period) (r : Failure) (satisfied : Bool) : Period :=
  if admissible s r satisfied then {s with failures := r::s.failures} else s

theorem livePass : record s r true = s := by simp [record,admissible]

theorem noInflation : record (record s r sat) r sat = record s r sat := by
  by_cases ok : admissible s r sat = true
  · have no : admissible {s with failures := r::s.failures} r sat = false := by
      simp [admissible,identifiers]
    simp [record,ok,no]
  · simp [record,ok]

def ready (s : Period) (retries : Nat) (satisfied : Bool) :=
  !satisfied && decide (retries ≤ 8 ∧ retries+1 ≤ s.failures.length)

def Healthy (s : Period) :=
  (identifiers s.failures).Nodup ∧ (attempts s.failures).Nodup ∧
  ∀ r ∈ s.failures, associated s.queue r.target = true ∧ r.deterministic = true ∧
    r.verified = true ∧ r.complete = true

theorem preserves (h : Healthy s) : Healthy (record s r sat) := by
  unfold record
  split
  · rename_i ok
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨_,same⟩,det⟩,v⟩,done⟩,fresh,attempt⟩ := ok
    refine ⟨List.nodup_cons.mpr ⟨fresh,h.1⟩,List.nodup_cons.mpr ⟨attempt,h.2.1⟩,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨same,det,v,done⟩
    · exact h.2.2 x m
  · exact h

theorem advances (ok : admissible s r false = true) :
    (record s r false).failures.length = s.failures.length + 1 := by simp [record,ok]

theorem enough (ok : ready s retries sat = true) (h : Healthy s) :
    let submitted := (identifiers s.failures).take (retries+1)
    sat = false ∧ 1 ≤ submitted.length ∧ submitted.length ≤ 9 ∧ submitted.Nodup := by
  simp only [ready,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1,?_,?_,h.1.take⟩ <;> simp only [List.length_take,identifiers,List.length_map] <;> omega

inductive Runs : Period → Nat → Period → Prop where
  | start : Runs s 0 s
  | sibling : Runs s n t → associated u t.queue = true →
      Runs s n {t with queue := u}
  | failed : Runs s n t → admissible t r false = true → Runs s (n+1) (record t r false)

theorem progress (run : Runs s n t) : t.failures.length = s.failures.length + n := by
  induction run with
  | start => rfl
  | sibling _ _ ih => exact ih
  | failed _ ok ih => rw [advances ok,ih,Nat.add_assoc]

theorem eventuallyEnabled (run : Runs s n t) (limit : retries ≤ 8) (many : retries < n) :
    ready t retries false = true := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,progress run]
  exact ⟨rfl,limit,by omega⟩

#print axioms exact
#print axioms stable
#print axioms readmitted
#print axioms live
#print axioms livePass
#print axioms noInflation
#print axioms preserves
#print axioms advances
#print axioms enough
#print axioms progress
#print axioms eventuallyEnabled

end Wvn.QueuePeriod
