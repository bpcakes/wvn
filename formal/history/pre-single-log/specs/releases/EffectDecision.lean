import TargetRecovery
/- §9.4. Project only exact, authenticated evidence for the same
   operation. JobRecovery and authority checks are linked separately.
   No local terminal variant is target evidence. -/
namespace Wvn.EffectDecision
open Recovery TargetRecovery

abbrev Decision := EffectRecord.Decision
abbrev Phase := EffectRecord.Phase
abbrev Resolution := EffectRecord.Resolution

structure Evidence where
  stopped : Local
  signedNever : Bool
  receipt : Option Nat
  observation : Option Observation
  native : Bool
  operator : Option Resolution
  allowed : List Nat
  revoked : List Nat

def permitted (e : Evidence) (r : Resolution) : Bool :=
  r.hasReason && decide (r.approvers ≠ [] ∧
    ∀ a ∈ r.approvers, a ∈ e.allowed ∧ a ∉ e.revoked)

def review (p : Phase) (e : Evidence) :=
  match e.operator with
  | none => decide (p ≠ .halted)
  | some r => permitted e r

def stopped (s : Local) := decide (s = .clean ∨ s = .never ∨ s = .stopped)

theorem confirmed (valid : SafeRetry history q state signed)
    (required : JobBinding.duplicateAllowed q = false) : stopped state = true := by
  rcases valid with yes | h | h | h
  · rw [required] at yes
    contradiction
  all_goals simp [stopped,h.1]

def support (e : Evidence) : Decision → Bool
  | .applied obs =>
    decide (e.receipt = some obs) ||
    e.observation.any (fun o => decide (reconcile o = .applied obs))
  | .notApplied absent excludes =>
    absent && excludes && ((decide (e.stopped = .never) && e.signedNever) ||
      e.observation.any (fun o => decide (reconcile o = .notApplied)))
  | .targetIdempotent => e.native
  | .unknown => e.observation.any (fun o => decide (reconcile o = .unknown))

abbrev mayFollow := EffectRecord.mayFollow
abbrev outcome := EffectRecord.outcome

def decideEffect (p : Phase) (e : Evidence) (d : Decision) : Option Phase :=
  if stopped e.stopped && mayFollow p d && review p e && support e d
  then some (outcome d) else none

theorem exact : decideEffect p e d = some q ↔
    stopped e.stopped = true ∧ mayFollow p d = true ∧ review p e = true ∧
    support e d = true ∧ q = outcome d := by
  simp [decideEffect,and_assoc,show outcome d = q ↔ q = outcome d from eq_comm]

theorem afterUnknown (yes : decideEffect .halted e d = some p) :
    ∃ r, e.operator = some r ∧ r.hasReason = true ∧ r.approvers ≠ [] ∧
      ∀ a ∈ r.approvers, a ∈ e.allowed ∧ a ∉ e.revoked := by
  have required := (exact.mp yes).2.2.1
  cases h : e.operator <;> simp [review,h,permitted] at required ⊢
  exact required

theorem superseded (yes : decideEffect .authorized e .unknown = some p) : p = .halted :=
  (exact.mp yes).2.2.2.2

theorem final (obs : Nat) : decideEffect (.applied obs) e d = none := by
  simp [decideEffect,mayFollow,EffectRecord.mayFollow]

theorem authoritative (ok : support e (.notApplied absent excludes) = true) :
    absent = true ∧ excludes = true ∧
    ((e.stopped = .never ∧ e.signedNever = true) ∨
     ∃ o, e.observation = some o ∧ o.applied = none ∧ o.excludesLate = true) := by
  simp [support,Option.any_eq_true,definitive,and_assoc] at ok
  exact ok

theorem allowedRetry (yes : decideEffect p e d = some .authorized) :
    (d = .targetIdempotent ∧ e.native = true) ∨
    (d = .notApplied true true ∧ ((e.stopped = .never ∧ e.signedNever = true) ∨
      ∃ o, e.observation = some o ∧ o.applied = none ∧ o.excludesLate = true)) := by
  obtain ⟨_,_,_,good,next⟩ := exact.mp yes
  cases d with
  | applied | unknown => contradiction
  | notApplied a b =>
    obtain ⟨rfl,rfl,proof⟩ := authoritative good
    exact .inr ⟨rfl,proof⟩
  | targetIdempotent => exact .inl ⟨rfl,good⟩

theorem blocked (unknown : decideEffect p e .unknown = some next) :
    next ≠ .authorized ∧ next ≠ .applied obs := by
  rw [(exact.mp unknown).2.2.2.2]
  simp [outcome,EffectRecord.outcome]

theorem absence {state : Remote} (yes : decideEffect p e d = some .authorized)
    (offline : e.native = false)
    (never : e.stopped = .never → e.signedNever = true → state = .absent)
    (driver : ∀ o, e.observation = some o → Honest o state) : state = .absent := by
  rcases allowedRetry yes with native | ⟨_,proof | ⟨o,seen,empty,late⟩⟩
  · simp [offline] at native
  · exact never proof.1 proof.2
  · exact (driver o seen).2 empty late

#print axioms confirmed
#print axioms exact
#print axioms afterUnknown
#print axioms superseded
#print axioms final
#print axioms authoritative
#print axioms allowedRetry
#print axioms blocked
#print axioms absence
end Wvn.EffectDecision
