import FiniteGraph
import LeaseDrain
/- sharded PROJ-06. The two owners have fence numbers 1 and 2. -/
namespace Wvn.DrainGraph
open FiniteGraph

structure State where
  phase : Nat
  gen : Nat
  now : Nat
  granted : Nat
  epoch : Nat
  owner : Nat
  start : Nat
  stop : Nat
  denied : Nat
  deadline : Nat

def encode (s : State) : Row :=
  [s.phase,s.gen,s.now,s.granted,s.epoch,s.owner,s.start,
    s.stop,s.denied,s.deadline]

def decode : Row → Option State
  | [phase,gen,now,granted,epoch,owner,start,stop,denied,
    deadline] =>
    some ⟨phase,gen,now,granted,epoch,owner,start,stop,
    denied,deadline⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,1,1,1,1,1,1,2,0,0⟩]

def view (s : State) : LeaseDrain.View := ⟨s.gen,s.now,s.granted == 1,s.phase != 0⟩
def lease (s : State) : LeaseDrain.Row :=
  ⟨⟨s.epoch,s.owner,s.owner⟩,s.start,s.stop⟩

def beat (s : State) : Rows :=
  if s.owner = 1 ∧ s.stop = 2 then
    match LeaseDrain.renew (view s) (lease s) ⟨1,1,1⟩ 3 with
    | none => []
    | some row => [edge 3 {s with stop := row.stop}]
  else []

def obtainLease (s : State) : Rows :=
  if s.owner = 1 then
    match LeaseDrain.acquire (view s) (some (lease s)) s.owner 2 4 with
    | none => []
    | some row =>
      [edge 4 {s with epoch := row.key.generation, owner := row.key.owner, start := row.start, stop := row.stop}]
  else []

def stage (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 5 {s with phase := 1, deadline := s.stop}]
  | 1 => if LeaseDrain.current (view s) (lease s) then [] else [edge 6 {s with phase := 2}]
  | 2 => [edge 7 {s with phase := 3}]
  | _ => []

def moves (s : State) : Rows :=
  if s.phase ≥ 3 then [] else
  (if s.now < 4 then [edge 0 {s with now := s.now+1}] else []) ++
  (if s.granted = 1 then [edge 1 {s with granted := 0}] else []) ++
  (if s.gen = 1 then [edge 2 {s with gen := 2}] else []) ++
  beat s ++ obtainLease s ++ stage s

theorem locked (h : s.phase ≠ 0) : beat s = [] ∧ obtainLease s = [] := by
  simp [beat,obtainLease,view,LeaseDrain.renew,LeaseDrain.acquire,LeaseDrain.gate,h]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms locked
#print axioms onState
end Wvn.DrainGraph
