import Closure
namespace Wvn.DerivedData
open Graph

def MergeBase (parent : Nat → Nat → Prop) (a b k : Nat) :=
  Reach parent a k ∧ Reach parent b k ∧
  ∀ closer, Reach parent a closer → Reach parent b closer → Reach parent closer k →
    Reach parent k closer

theorem sameRelation (eq : f = g) : MergeBase f a b k ↔ MergeBase g a b k := by rw [eq]

#print axioms sameRelation

end Wvn.DerivedData
