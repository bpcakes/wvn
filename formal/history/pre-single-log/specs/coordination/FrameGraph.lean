import FiniteGraph
/- sharded MUT-COORD-01. Coframe over two submissions. Kinds are
   enroll, issue and claim. The first three bits are equality of scope,
   key and actor. The ledger, output and crash flag are observable. -/
namespace Wvn.FrameGraph
open FiniteGraph

structure State where
  kind : Nat
  scope : Nat
  key : Nat
  actor : Nat
  phase : Nat
  count : Nat
  owners : Nat
  ledger : Nat
  received : Nat
  replayed : Nat

def encode (s : State) : Row :=
  [s.kind,s.scope,s.key,s.actor,s.phase,s.count,s.owners,s.ledger,s.received,
        s.replayed]

def decode : Row → Option State
  | [kind,scope,key,actor,phase,count,owners,ledger,received,replayed] =>
    some ⟨kind,scope,key,actor,phase,count,owners,ledger,received,replayed⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 3).flatMap fun k =>
  [0,1].flatMap fun sc => [0,1].flatMap fun key => [0,1].map fun actor =>
    encode ⟨k,sc,key,actor,0,0,0,0,0,0⟩

def paired (s : State) : Bool :=
  if s.kind == 0 then s.key == 0 && s.actor == 0
  else s.scope == 0 && (s.key == 0 || s.actor == 0)

def applyBoth (s : State) :=
  {s with phase := 3, owners := s.count, ledger := s.count, replayed := (s.phase == 2).toNat}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 {s with phase := 1, count := if paired s then 2 else 1}]
  | 1 => [edge 1 {s with phase := 2},edge 2 (applyBoth s)]
  | 2 => [edge 2 (applyBoth s)]
  | 3 => [edge 3 {s with phase := 4, received :=
          if s.kind == 0 then 0 else if s.owners == s.count then 1 else 2}]
  | _ => []

theorem projectAfterCrash (s : State) :
    let a := applyBoth {s with phase := 1}
    let b := applyBoth {s with phase := 2}
    (a.owners,a.ledger) = (b.owners,b.ledger) ∧ a.replayed = 0 ∧ b.replayed = 1 :=
  ⟨rfl,rfl,rfl⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms projectAfterCrash
#print axioms onState
end Wvn.FrameGraph
