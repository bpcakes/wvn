import FiniteGraph
import KernelTraceWire
/- sharded PROJ-00. Each fresh outbox contains only its generation as a payload label. The actual database may also contain older rows. -/
namespace Wvn.LineageGraph
open FiniteGraph

structure State where
  phase : Nat
  old : Nat
  size : Nat
  restored : Nat
  fresh : Nat
  generation : Nat
  outbox : Nat
  mark : Nat
  delta : Nat
  delivered : Nat

def encode (s : State) : Row :=
  [s.phase,s.old,s.size,s.restored,s.fresh,s.generation,s.outbox,
    s.mark,s.delta,s.delivered]

def decode : Row → Option State
  | [phase,old,size,restored,fresh,generation,outbox,mark,delta,
    delivered] =>
    some ⟨phase,old,size,restored,fresh,generation,outbox,mark,
    delta,delivered⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 112).map fun i =>
  encode ⟨0,i%4,i/4%2+1,i/8%7,i/56+2,1,i%4,i%4,0,0⟩

def cut (g count : Nat) : KernelTraceWire.Cut := ⟨g,List.replicate count g⟩

def step (s : State) (tag gen n : Nat) : Rows :=
  let a := cut s.generation s.mark
  let b := cut gen n
  match KernelTraceWire.batch a b (tag == 2) with
  | none => []
  | some events => [edge tag {s with phase := s.phase+1, generation := gen, outbox := n, mark := n, delta := events.length, delivered := s.delivered+events.length}]

def moves (s : State) : Rows :=
  match s.phase with
  | 0 | 3 => step s 0 s.generation (s.outbox+s.size)
  | 1 | 4 => step s 1 s.generation s.outbox
  | 2 => step s 2 s.fresh s.restored
  | _ => []

theorem reset (s : State) (later : s.generation < s.fresh) :
    step s 2 s.fresh s.restored = [edge 2 {s with phase := s.phase+1, generation := s.fresh, outbox := s.restored, mark := s.restored, delta := 0}] := by
  simp [step,KernelTraceWire.batch,cut,later]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms reset
#print axioms onState
end Wvn.LineageGraph
