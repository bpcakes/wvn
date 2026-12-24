import FiniteGraph
import RegressionHistory
/- sharded MUT-REL-02. Two batches of two. Each report also checks the typed wire history. -/
namespace Wvn.BisectGraph
open FiniteGraph

structure State where
  a : Nat
  b : Nat
  c : Nat
  phase : Nat
  lo : Nat
  hi : Nat
  automatic : Nat
  emit : Nat
  selected : Nat
  batch : Nat
  candidates : Nat
  drift : Nat
  probes : Nat

def encode (s : State) : Row :=
  [s.a,s.b,s.c,s.phase,s.lo,s.hi,s.automatic,
    s.emit,s.selected,s.batch,s.candidates,s.drift,s.probes]

def decode : Row → Option State
  | [a,b,c,phase,lo,hi,automatic,emit,selected,
    batch,candidates,drift,probes] =>
    some ⟨a,b,c,phase,lo,hi,automatic,emit,
    selected,batch,candidates,drift,probes⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 108).map fun i =>
  encode ⟨i%3,i/3%3,i/9%3,0,0,4,i/27%2,0,0,0,0,i/54,0⟩

def observe (s : State) (i : Nat) : Nat :=
  if i = 1 then s.a else if i = 2 then s.b else s.c

def split (s : State) : State :=
  let mid := (s.lo+s.hi)/2
  let next := {s with probes := s.probes+1}
  match observe s mid with
  | 0 => {next with lo := mid, phase := s.phase+1, batch := if s.phase = 0 then s.hi else s.batch}
  | 1 => {next with hi := mid, phase := s.phase+1, batch := if s.phase = 0 then mid else s.batch}
  | _ => {next with phase := 3}

def finish (s : State) : State :=
  {s with phase := 4, emit := 1, candidates := 2^s.hi - 2^s.lo, selected := if s.automatic = 1 ∧ s.drift = 0 ∧ s.phase = 2 then s.hi else 0}

theorem changedBlocks (s : State) (h : s.drift = 1) : (finish s).selected = 0 := by
  simp [finish,h]

def moves (s : State) : Rows :=
  if s.phase < 2 then [edge 0 (split s)]
  else if s.phase < 4 then [edge 1 (finish s)] else []

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms changedBlocks
#print axioms onState
end Wvn.BisectGraph
