import Evidence
import Approval
/- §§1, 7. A decision is read in the serialized operation at the current
   Branch tip. Scheduling, speculation and invalidation are free to choose
   requests. The trace below records only successful advancements. -/
namespace Wvn.Land
open Wvn.Evidence Wvn.Approval

structure Decision where
  facts : Facts
  expected : Nat
  final : Nat
  ctx : Context
  conflicts : Nat → Prop
  policy : Nat → List Check
  needsOwner : Nat → Nat → Prop
  ownerSignoff : Nat → Nat → Nat → Prop
  receipts : List Receipt

def Current (d : Decision) (tip : Nat) :=
  tip = d.expected ∧ d.facts.base d.final = tip ∧
  (∀ h, d.facts.log.head h ↔ h = d.final) ∧ ¬ d.conflicts d.final ∧
  d.ctx.repo = d.facts.repo ∧ d.ctx.candidate = d.facts.tree d.final ∧
  d.ctx.base = d.facts.tree tip ∧
  (d.needsOwner tip d.final → d.ownerSignoff tip d.facts.change d.final)

def Allows (d : Decision) (tip : Nat) :=
  Current d tip ∧ Authorized d.facts d.final ∧
  evaluate d.ctx (d.policy tip) (d.policy d.final) d.receipts = true

structure Justified (d : Decision) (tip : Nat) : Prop where
  current : Current d tip
  review : ∃ start, Audit d.facts start d.final
  baseChecks : Required d.ctx (d.policy tip) d.receipts
  candidateChecks : Required d.ctx (d.policy d.final) d.receipts

theorem exact (d : Decision) (tip : Nat) : Allows d tip ↔ Justified d tip := by
  constructor
  · rintro ⟨current,auth,checked⟩
    obtain ⟨a,b⟩ := (exactDecision _ _ _ _).mp checked
    exact ⟨current, lineage auth, a, b⟩
  · intro j
    obtain ⟨a,audit⟩ := j.review
    obtain ⟨ok,path⟩ := auditSound audit
    exact ⟨j.current, ⟨a,ok,path⟩,
      (exactDecision _ _ _ _).mpr ⟨j.baseChecks, j.candidateChecks⟩⟩

open Classical in
noncomputable def advance (tip : Nat) : List Decision → Option Nat
  | [] => some tip
  | d :: ds => if Allows d tip then advance d.final ds else none

inductive Sequential : Nat → List Decision → Nat → Prop where
  | refl (tip) : Sequential tip [] tip
  | cons {old d ds last} (proof : Justified d old) (rest : Sequential d.final ds last) :
      Sequential old (d :: ds) last

theorem prefixSafety (tip : Nat) (ds : List Decision) (last : Nat) :
    advance tip ds = some last ↔ Sequential tip ds last := by
  induction ds generalizing tip with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .refl _
    · intro h
      cases h
      rfl
  | cons d ds ih =>
    constructor
    · intro h
      rw [advance] at h
      split at h
      next ok => exact .cons ((exact d tip).mp ok) ((ih d.final).mp h)
      next => contradiction
    · intro h
      cases h with
      | cons j rest => exact (if_pos ((exact d tip).mpr j)).trans ((ih d.final).mpr rest)

theorem split (tip : Nat) (first more : List Decision) :
    advance tip (first ++ more) = (advance tip first).bind (fun t => advance t more) := by
  induction first generalizing tip with
  | nil => rfl
  | cons d ds ih =>
    by_cases ok : Allows d tip
    · simp [advance, ok, ih]
    · simp [advance, ok]

-- Two different Queue entries cannot both use a stale pre-advance base.
theorem competing {d e : Decision} {tip : Nat} (first : Allows d tip)
    (changed : d.final ≠ tip) (same : e.expected = d.expected) :
    ¬ Allows e d.final :=
  fun stale => changed (stale.1.1.trans (same.trans first.1.1.symm))

theorem rejectsUnapprovedWeakening {d : Decision} {tip : Nat}
    (weaker : d.needsOwner tip d.final)
    (no : ¬d.ownerSignoff tip d.facts.change d.final) : ¬ Allows d tip := by
  rintro ⟨⟨_,_,_,_,_,_,_,owner⟩,_,_⟩
  exact no (owner weaker)

#print axioms exact
#print axioms prefixSafety
#print axioms split
#print axioms competing
#print axioms rejectsUnapprovedWeakening
end Wvn.Land
