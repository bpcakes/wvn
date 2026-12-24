import Evidence
import JournalFrame
/- §§1, 3.3, 6.3. Generations are part of the signed WvnBinding.
   Rollback repair below is conditional on a complete independent ledger.
   Natural numbers model checked increments, with the BoundedSqlInt guard. -/
namespace Wvn.Taint
open Evidence

abbrev Generation := Nat → Nat → Nat

open Classical in
noncomputable def revert (g : Generation) (repo : Nat) (affected : Nat → Prop) : Generation :=
  fun a d => if a = repo ∧ affected d then g a d + 1 else g a d

variable {ctx next : Context} {c : Check} {r : Receipt} {w : Binding}
variable {g : Generation} {repo : Nat} {affected : Nat → Prop}

theorem monotone (g : Generation) (repo : Nat) (affected : Nat → Prop) (a d : Nat) :
    g a d ≤ revert g repo affected a d := by
  unfold revert
  split <;> omega

theorem bounded (fits : ∀ a d, g a d < JournalFrame.maxSQL)
    (room : ∀ d, affected d → g repo d < JournalFrame.maxSQL - 1) (a d : Nat) :
    revert g repo affected a d < JournalFrame.maxSQL := by
  unfold JournalFrame.maxSQL at *
  unfold revert
  split
  next h =>
    obtain ⟨eq,hit⟩ := h
    subst a
    have := room d hit
    omega
  next => exact fits _ _

-- No equality on the two root Trees, signers or arrival times is needed.
theorem blocksOld (bound : r.binding = some w) (hit : affected w.scope)
    (issued : w.taintGen ≤ g w.repo w.scope)
    (preserved : ∀ a d, revert g w.repo affected a d ≤ next.taintGen a d) :
    ¬ Accepts next c r := by
  intro allowed
  obtain ⟨same,_,current⟩ := generation allowed bound
  have increase := preserved w.repo w.scope
  simp [revert,hit] at increase
  rw [← same] at current
  omega

theorem separate (h : Accepts ctx c r) (bound : r.binding = some w)
    (other : w.repo ≠ repo ∨ ¬ affected w.scope) :
    Accepts {ctx with taintGen := revert ctx.taintGen repo affected} c r := by
  obtain ⟨b,m⟩ := h
  have same := Option.some.inj (bound.symm.trans m.bound.1)
  subst b
  obtain ⟨found,owner,strict,spec,gen⟩ := m.bound
  have miss : ¬ (ctx.repo = repo ∧ affected w.scope) :=
    fun both => other.elim (fun h => h (owner.trans both.1)) (fun h => h both.2)
  exact ⟨w,⟨m.signed,m.signer,m.execution,m.platform,m.recipe,
    ⟨found,owner,strict,spec,by simp [revert,miss,gen]⟩,
    m.scope,m.full,m.base,m.source,m.env,m.timely,m.native⟩⟩

-- A proposed recovery rule retains all revocations, including a signer
-- revocation with no change in a scope's generation.
def reconcile (db external : Context) : Context :=
  {db with taintGen := fun a d => max (db.taintGen a d) (external.taintGen a d)
           taintedSigner := fun a k => db.taintedSigner a k ∨ external.taintedSigner a k}

theorem olderCannotRevive (bound : r.binding = some w)
    (denied : w.taintGen < next.taintGen ctx.repo w.scope ∨ next.taintedSigner ctx.repo r.signer) :
    ¬ Accepts (reconcile ctx next) c r := by
  rcases denied with stale | revoked
  · intro accepted
    have current := (generation accepted bound).2.2
    simp only [reconcile] at current
    omega
  · exact taintBlocks (.inr revoked)

-- One narrow Check and two Trees with the same scope projection.
-- The old and rerun Receipts are both verified and otherwise eligible.
def bind (n : Nat) : Binding := ⟨7,true,5,11,101,none,n⟩
def result (n settled : Nat) : Receipt :=
  ⟨3,4,true,5,6,some 7,8,some (bind n),9,some 10,settled,1,1⟩
def rule : Check := ⟨1,4,5,(· = 6),7,8,true,5,false,12,(· = 10),none,true,none⟩
def exampleCtx (root generation : Nat) : Context where
  repo := 7
  candidate := root
  base := 99
  now := 50
  verified evidence := ∃ n, evidence = result n 40
  enrolled repo platform _ signer := repo = 7 ∧ platform = 5 ∧ signer = 3
  successful evidence := ∃ n, evidence = result n 40
  digest _ _ := 11
  staging _ _ _ := 9
  taintGen a d := if a = 7 ∧ d = 11 then generation else 0
  taintedSigner _ _ := False

theorem fresh (root n : Nat) : Accepts (exampleCtx root n) rule (result n 40) := by
  refine ⟨bind n,⟨n,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl⟩,⟨n,rfl⟩,⟨rfl,rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,⟨10,rfl,rfl⟩,⟨?_,?_⟩,⟨rfl,by simp [rule]⟩⟩
  · simp [rule]
  · exact ⟨by change 40 ≤ 50; decide,by simp [rule]⟩
  · exact id

theorem crossTree :
    Accepts (exampleCtx 101 0) rule (result 0 40) ∧
    Accepts (exampleCtx 202 0) rule (result 0 40) ∧
    ¬ Accepts (exampleCtx 202 1) rule (result 0 40) ∧
    Accepts (exampleCtx 202 1) rule (result 1 40) := by
  refine ⟨fresh _ _,fresh _ _,?_,fresh _ _⟩
  exact fun h => (by decide : (0:Nat) ≠ 1)
    (generation h (w := bind 0) rfl).2.2

-- Restore A after a revert captured in generation 1. Omitting the journal suffix
-- would leave the old checker's inputs unchanged.
theorem rollbackReopens :
    (¬ Accepts (exampleCtx 202 1) rule (result 0 40)) ∧
    Accepts (exampleCtx 202 0) rule (result 0 40) ∧
    ¬ Accepts (reconcile (exampleCtx 202 0) (exampleCtx 202 1)) rule (result 0 40) :=
  ⟨crossTree.2.2.1,crossTree.2.1,olderCannotRevive (w := bind 0) rfl (.inl (by decide))⟩

theorem revokedExample :
    let prior := exampleCtx 202 0
    let now := {prior with taintedSigner := fun a k => a = 7 ∧ k = 3}
    Accepts prior rule (result 0 40) ∧ ¬ Accepts now rule (result 0 40) ∧
    ¬ Accepts (reconcile prior now) rule (result 0 40) := by
  exact ⟨fresh _ _,taintBlocks ⟨rfl,rfl⟩,taintBlocks (.inr ⟨rfl,rfl⟩)⟩

#print axioms monotone
#print axioms bounded
#print axioms blocksOld
#print axioms separate
#print axioms olderCannotRevive
#print axioms fresh
#print axioms crossTree
#print axioms rollbackReopens
#print axioms revokedExample
end Wvn.Taint
