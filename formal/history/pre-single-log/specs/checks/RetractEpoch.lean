import Taint
import Footprints
/- sharded CORE-03, sharded WIRE-REP-03 and §6.3 condition 8. Checked definition
   CurrentTaintGen = repo_taint_epoch + scope_taint_generations[d].
   The signed tape contains just one integer. Use the same expression at
   dispatch, qualification, replay and acceptance. A scope-only lookup
   or max(epoch,scope) can leave a pre-revert value valid. -/
namespace Wvn.RetractEpoch
open JournalFrame

-- Projection of a complete Repository frame onto one digest. Many
-- unrelated CommitLanding entries can share a frame.
inductive Action where
  | none | localHit | wide
  deriving DecidableEq

structure Cut where
  cursor : Nat
  epoch : Nat
  scope : Nat
  deriving DecidableEq

def current (s : Cut) := s.epoch + s.scope
def safe (s : Cut) := current s ≤ s.cursor ∧ s.cursor < maxSQL
instance (s : Cut) : Decidable (safe s) := by unfold safe; infer_instance

def step (s : Cut) (a : Action) : Cut :=
  ⟨s.cursor+1,s.epoch + (if a = .wide then 1 else 0),
    s.scope + (if a = .localHit then 1 else 0)⟩

theorem increment (s : Cut) (a : Action) :
    current (step s a) = current s + (if a = .none then 0 else 1) := by
  cases a <;> simp [current,step] <;> omega

theorem bounded (ok : safe s) (room : s.cursor < maxSQL - 1) (a : Action) :
    safe (step s a) := by
  unfold safe at *
  rw [increment]
  have next : (step s a).cursor = s.cursor + 1 := rfl
  rw [next]
  split <;> omega

theorem limits (ok : safe s) :
    s.epoch < maxSQL ∧ s.scope < maxSQL ∧ s.epoch < maxSQL - s.scope := by
  unfold safe current at ok
  omega

def replay (s : Cut) : List Action → Cut := fun xs => xs.foldl step s

theorem splitCut (x y : List Action) (s : Cut) :
    replay (replay s x) y = replay s (x ++ y) := by simp [replay]

variable {xs : List Action}

theorem always (ok : safe s) (space : s.cursor + xs.length < maxSQL) :
    safe (replay s xs) ∧ (replay s xs).cursor = s.cursor + xs.length ∧
    current s ≤ current (replay s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl,Nat.le_refl _⟩
  | cons a xs ih =>
    simp only [List.length_cons] at space
    have next : (step s a).cursor = s.cursor + 1 := rfl
    obtain ⟨good,cursor,mono⟩ := ih (bounded ok (by omega) a) (by omega)
    change safe (replay (step s a) xs) ∧ _ = _ ∧ current s ≤ current (replay (step s a) xs)
    rw [increment] at mono
    refine ⟨good,?_,by omega⟩
    change (replay (step s a) xs).cursor = s.cursor + (xs.length+1)
    omega

theorem invalidates (ok : safe s) (space : s.cursor + (a::xs).length < maxSQL)
    (affected : a ≠ Action.none) (old : issued ≤ current s) :
    issued ≠ current (replay s (a::xs)) := by
  simp only [List.length_cons] at space
  have next : (step s a).cursor = s.cursor + 1 := rfl
  have mono := (always (bounded ok (by omega) a) (xs := xs) (by omega)).2.2
  rw [increment,if_neg affected] at mono
  change issued ≠ current (replay (step s a) xs)
  omega

variable {r : Evidence.Receipt} {w : Evidence.Binding} {ctx : Evidence.Context}

theorem oldReceipt (ok : safe s) (space : s.cursor + (Action.wide::xs).length < maxSQL)
    (bound : r.binding = some w) (issued : w.taintGen ≤ current s)
    (lookup : ctx.taintGen ctx.repo w.scope = current (replay s (.wide::xs))) :
    ¬ Evidence.Accepts ctx c r := by
  intro allowed
  exact invalidates ok space (by decide) issued
    ((Evidence.generation allowed bound).2.2.trans lookup)

open Footprints

variable {left right : SetPair}

theorem noDouble (epoch : Key.repo .taintAll ∈ left.writes)
    (localHit : Key.repo (.taint d) ∈ right.writes) : ¬Independent left right := by
  intro ok
  have clear := ok.1 _ epoch _ (List.mem_append.mpr (.inr localHit))
  rw [taintEpoch.1] at clear
  contradiction

def initial : Cut := ⟨1,0,1⟩

theorem unchangedMax :
    let later := step initial .wide
    safe initial ∧ safe later ∧ initial.scope = later.scope ∧
    max initial.epoch initial.scope = max later.epoch later.scope ∧
    current initial ≠ current later ∧
    Evidence.Accepts (Taint.exampleCtx 202 (max later.epoch later.scope))
      Taint.rule (Taint.result (current initial) 40) := by
  exact ⟨by decide,by decide,rfl,rfl,by decide,Taint.fresh 202 1⟩

def which (n : Nat) (hit : Bool) : Option Action :=
  if n = 0 then none
  else if n > 65_536 then some .wide
  else if hit then some .localHit else some .none

theorem threshold (n : Nat) (hit : Bool) :
    which n hit = some .wide ↔ 65_536 < n := by
  unfold which
  by_cases zero : n = 0
  · simp [zero]
  · by_cases big : 65536 < n
    · simp [zero,big]
    · cases hit <;> simp [zero,big]

#print axioms increment
#print axioms bounded
#print axioms limits
#print axioms splitCut
#print axioms always
#print axioms invalidates
#print axioms oldReceipt
#print axioms noDouble
#print axioms unchangedMax
#print axioms threshold
end Wvn.RetractEpoch
