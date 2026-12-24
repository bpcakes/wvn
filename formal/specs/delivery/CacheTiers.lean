/- §8. The local tier has no route into a Protected Runner. A seed
   is eligible only with evidence of a trusted build on clean main. -/
namespace Wvn.CacheTiers

inductive Tier where | trusted | localOnly
  deriving DecidableEq

structure Entry where
  repo : Nat
  key : Nat
  tier : Tier
  protectedBuild : Bool
  cleanMain : Bool

def readable (r k : Nat) (protectedRun : Bool) (e : Entry) :=
  decide (e.repo = r ∧ e.key = k) &&
    match e.tier with
    | .trusted => e.protectedBuild
    | .localOnly => !protectedRun

def seed (r k : Nat) (e : Entry) := readable r k true e && e.cleanMain

theorem isolated (ok : readable r k true e = true) :
    e.repo = r ∧ e.key = k ∧ e.tier = .trusted ∧ e.protectedBuild = true := by
  cases h : e.tier <;> simp [readable,h,and_assoc] at ok ⊢
  exact ok

theorem protectedSeed (ok : seed r k e = true) :
    e.cleanMain = true ∧ e.tier = .trusted ∧ e.protectedBuild = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨b,(isolated a).2.2⟩

#print axioms isolated
#print axioms protectedSeed

end Wvn.CacheTiers
