import FiniteGraph
/- sharded MUT-GC-02. OfflineWindow, assuming retirement checks on
   the newly allocated epoch. Built bits are active, cut and held.
   Physical bits are old, seed and replacement. -/
namespace Wvn.OfflineGraph
open FiniteGraph

structure State where
  phase : Nat
  blocker : Nat
  built : Nat
  active : Nat
  epoch : Nat
  won : Nat
  old : Nat
  physical : Nat
  outcome : Nat

def encode (s : State) : Row :=
  [s.phase,s.blocker,s.built,s.active,s.epoch,s.won,s.old,s.physical,s.outcome]

def decode : Row → Option State
  | [phase,blocker,built,active,epoch,won,old,physical,outcome] =>
    some ⟨phase,blocker,built,active,epoch,won,old,physical,outcome⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 8).flatMap fun b =>
  [7,6,5,3].map fun keys => encode ⟨0,b,keys,1,0,0,1,1,0⟩

def install (s : State) (phase : Nat) :=
  {s with phase, active := 4, epoch := 1}

def recover (s : State) :=
  if s.won == 1 then install s 7 else {s with phase := 7}

def advance (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 {s with phase := 1, active := s.active ||| 2, physical := s.physical ||| 2}]
  | 1 => [edge 1 {s with phase := if s.blocker == 0 then 2 else 10}]
  | 2 => [edge 2 {s with phase := 3, physical := s.physical ||| 4}]
  | 3 => [edge 3 (if s.built == 7 then {s with phase := 4, won := 1}
                  else {s with phase := 9, won := 0})]
  | 4 => [edge 4 (install s 5)]
  | 6 => [edge 6 (recover s)]
  | 5 | 7 => [edge 7 {s with
      phase := 8, old := 1, outcome := if s.phase == 5 then 1 else if s.won == 1 then 2 else 3}]
  | _ => []

def crash (s : State) := {s with phase := 6, active := 3, epoch := 0}

def moves (s : State) : Rows :=
  if 3 ≤ s.phase ∧ s.phase ≤ 5 then edge 5 (crash s) :: advance s else advance s

theorem recoverPhysical (s : State) :
    (recover (crash s)).physical = s.physical ∧
    (recover (crash s)).active = (if s.won == 1 then 4 else 3) := by
  simp [recover, crash, install]
  split <;> simp_all

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms recoverPhysical
#print axioms onState
end Wvn.OfflineGraph
