import FirstLanding

/- PS-MUT-LAND-01. The minimum imposed by a branch applies in
   addition to the assurance of the specific Check. -/
namespace Wvn.BranchEvidence
open EvidenceClosure (Reader opened)
open SequenceWire (Digest)
open PolicyConfiguration (Config)
open WireCbor (Data)

def floor (cfg : Config) (branch : String) : Option Nat := do
  let .array [_,_,_,_,.nat n,_,_,_,_,_,_] ← FirstLanding.resolved cfg branch | none
  return n

def allows (cfg : Config) (branch : String) (assurance : Nat) :=
  (floor cfg branch).any fun n => decide (n ≤ assurance ∧ assurance ≤ 1)

def accepts (r : Reader) (d : Digest) (branch : String) (assurance : Nat) :=
  ((opened r d 13).bind PolicyConfiguration.read).any fun cfg => allows cfg branch assurance

theorem protectedAt (ok : allows cfg branch a = true) (p : floor cfg branch = some 1) :
    a = 1 := by
  simp [allows,p] at ok
  omega

theorem credential (ok : accepts r d branch a = true) :
    ∃ raw cfg n, opened r d 13 = some raw ∧ PolicyConfiguration.read raw = some cfg ∧
      floor cfg branch = some n ∧ n ≤ a ∧ a ≤ 1 := by
  simp only [accepts,allows,Option.any_eq_true,Option.bind_eq_some_iff,decide_eq_true_eq] at ok
  obtain ⟨cfg,⟨raw,b,c⟩,n,f,l,u⟩ := ok
  exact ⟨raw,cfg,n,b,c,f,l,u⟩

#print axioms protectedAt
#print axioms credential

end Wvn.BranchEvidence
