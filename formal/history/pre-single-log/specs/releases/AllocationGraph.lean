import FiniteGraph
import ReleaseAllocation
/- sharded MUT-REL-01. Use two sequence numbers in generations 1 and 2. A late prior-generation PUT can still win on its own Repository. -/
namespace Wvn.AllocationGraph
open FiniteGraph

structure State where
  generation : Nat
  high : Nat
  a : Nat
  b : Nat
  putA : Nat
  putB : Nat
  reboot : Nat
  lateA : Nat
  lateB : Nat

def encode (s : State) : Row :=
  [s.generation,s.high,s.a,s.b,s.putA,s.putB,s.reboot,
    s.lateA,s.lateB]

def decode : Row → Option State
  | [generation,high,a,b,putA,putB,reboot,lateA,lateB] =>
    some ⟨generation,high,a,b,putA,putB,reboot,lateA,
    lateB⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def start : State := ⟨1,0,0,0,0,0,0,0,0⟩
def initial : Rows := [encode start]
def done (s : State) := s.putA == 1 && s.putB == 1
def separate (s : State) := s.a == 0 || s.b == 0 || s.a != s.b

def give (s : State) : Rows :=
  match Incarnation.reserve ⟨s.generation,s.high⟩ with
  | none => []
  | some (t,_) =>
    let id := 4*t.gen+t.high
    (if s.a == 0 then [edge 0 {s with a := id, high := t.high}] else []) ++
    (if s.b == 0 then [edge 1 {s with b := id, high := t.high}] else [])

theorem fresh {s : State} (ok : Incarnation.reserve ⟨s.generation,s.high⟩ = some (t,k)) :
    Incarnation.decode k = (s.generation,s.high+1) := by
  obtain ⟨g,n,_,id⟩ := Incarnation.issued ok
  rw [id,g,n]

def moves (s : State) : Rows :=
  give s ++
  (if s.a != 0 && s.putA == 0 then
    [edge 2 {s with putA := 1, lateA := (s.generation == 2 && s.a < 8).toNat}] else []) ++
  (if s.b != 0 && s.putB == 0 then
    [edge 3 {s with putB := 1, lateB := (s.generation == 2 && s.b < 8).toNat}] else []) ++
  (if !done s && s.reboot == 0 then [edge 4 {s with reboot := 1}] else []) ++
  (if !done s && s.generation == 1 then [edge 5 {s with generation := 2, high := 0}] else [])

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms fresh
#print axioms onState
end Wvn.AllocationGraph
