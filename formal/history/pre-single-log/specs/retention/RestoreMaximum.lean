import ClockCeiling
import RecoveryBudget
/- §3.1 item 6. Projection from authenticated frames up to the exact
   current cut. A barrier payload can exceed its enclosing header. -/
namespace Wvn.RestoreMaximum
open JournalFrame RecoveryBudget

structure Header where
  generation : Nat
  barrierGeneration : Option Nat

def generations (fs : List Header) :=
  fs.flatMap fun f => f.generation :: f.barrierGeneration.toList

def peak (base : Nat) (xs : List Nat) := xs.foldl max base

theorem upper : peak base xs ≤ bound ↔ base ≤ bound ∧ ∀ x ∈ xs, x ≤ bound := by
  induction xs generalizing base with
  | nil => simp [peak]
  | cons x xs ih =>
    change peak (max base x) xs ≤ bound ↔ _
    rw [ih]
    simp
    grind

theorem contains : x ∈ generations fs ↔
    ∃ f ∈ fs, x = f.generation ∨ f.barrierGeneration = some x := by
  simp [generations,List.mem_flatMap]

def next (base : Nat) (fs : List Header) : Option Nat :=
  let v := peak base (generations fs)
  if fits v 1 0 then some (v+1) else none

theorem nextExact : next base fs = some g ↔
    g = peak base (generations fs) + 1 ∧ g < maxSQL := by
  simp only [next,fitsExact,Nat.add_zero]
  split <;> simp only [Option.some.injEq,reduceCtorEq,false_iff] <;> omega

theorem greater (ok : next base fs = some g) :
    base < g ∧ ∀ f ∈ fs, f.generation < g ∧ ∀ v, f.barrierGeneration = some v → v < g := by
  have bound := upper.mp (Nat.le_refl (peak base (generations fs)))
  rw [(nextExact.mp ok).1]
  refine ⟨by omega,fun f hit => ⟨?_,fun v payload => ?_⟩⟩
  · exact Nat.lt_succ_of_le (bound.2 _ (contains.mpr ⟨f,hit,.inl rfl⟩))
  · exact Nat.lt_succ_of_le (bound.2 _ (contains.mpr ⟨f,hit,.inr payload⟩))

theorem retry (ok : next base fs = some g)
    (fresh : next base (fs ++ [⟨header,some g⟩] ++ more) = some g') :
    base < g ∧ g < g' :=
  ⟨(greater ok).1, ((greater fresh).2 ⟨header,some g⟩ (by simp)).2 g rfl⟩

def floor (utc backup : Nat) (clocks ceilings : List Nat) :=
  ClockCeiling.restore utc backup (peak 0 clocks) (peak 0 ceilings)

def clock (utc backup : Nat) (clocks ceilings : List Nat) : Option (Nat × Nat) :=
  let v := floor utc backup clocks ceilings
  if fits v 60000 0 then some (v,v+60000) else none

theorem floorBound : floor utc backup clocks ceilings ≤ bound ↔
    utc ≤ bound ∧ backup ≤ bound ∧ (∀ t ∈ clocks, t ≤ bound) ∧ (∀ t ∈ ceilings, t ≤ bound) := by
  simp [floor,ClockCeiling.restore,Nat.max_le,upper]

theorem clockExact : clock utc backup clocks ceilings = some (v,high) ↔
    v = floor utc backup clocks ceilings ∧ high = v+60000 ∧ high < maxSQL := by
  simp only [clock,fitsExact,Nat.add_zero]
  split <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq,false_iff] <;> omega

theorem examples :
    next 7 [⟨8,some 10⟩,⟨9,none⟩] = some 11 ∧
    next 7 [⟨8,some (maxSQL-1)⟩] = none ∧
    clock 5 7 [10,8] [12,9] = some (12,60012) ∧
    clock 5 7 [] [maxSQL-60000] = none := by decide

#print axioms upper
#print axioms contains
#print axioms nextExact
#print axioms greater
#print axioms retry
#print axioms floorBound
#print axioms clockExact
#print axioms examples
end Wvn.RestoreMaximum
