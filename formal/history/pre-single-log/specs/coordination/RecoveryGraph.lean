import FiniteGraph
/- sharded MUT-RST-02. InheritedReplay. The two open operations
   are a bit set. Eight possible older denials precede creation.
   Test every admissible local credit, interruption and nonempty batch. -/
namespace Wvn.RecoveryGraph
open FiniteGraph

structure State where
  phase : Nat
  older : Nat
  pending : Nat
  head : Nat
  start : Nat
  opens : Nat
  prior : Nat
  paid : Nat
  frames : Nat
  lost : Nat
  restarted : Nat

def encode (s : State) : Row :=
  [s.phase,s.older,s.pending,s.head,s.start,s.opens,s.prior,s.paid,s.frames,
        s.lost,s.restarted]

def decode : Row → Option State
  | [phase,older,pending,head,start,opens,prior,paid,frames,lost,restarted] =>
    some ⟨phase,older,pending,head,start,opens,prior,paid,frames,lost,restarted⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,0,0,0,0,0,0,0,0,0,0⟩]

def subset (a b : Nat) := (a &&& b) == a
def width (a : Nat) := ((a &&& 1) != 0).toNat + ((a &&& 2) != 0).toNat

def beginCut (s : State) : Rows :=
  (List.range 4).flatMap fun masks =>
    ((List.range 4).filter fun seen => subset seen masks && width seen ≤ s.head).map fun seen =>
      edge 4 {s with phase := 2,start := s.head,opens := masks,prior := seen}

def unpaid (s : State) := s.opens - (s.opens &&& (s.prior ||| s.paid))

def scan (s : State) : Rows :=
  let left := unpaid s
  if s.head + width left + 1 ≥ 10 then [edge 8 {s with phase := 4}] else
  let interrupted := if s.restarted == 1 then [] else
    (if left == 0 then [0,1] else [0]).map fun n =>
      edge 5 {s with head := s.head+n,lost := n,restarted := 1}
  if left == 0 then edge 7 {s with phase := 3,head := s.head+1} :: interrupted
  else interrupted ++ ([1,2,3].filter fun batch => subset batch left).map fun batch =>
    edge 6 {s with head := s.head+1, frames := s.frames+1, paid := s.paid ||| batch}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 =>
    if s.pending == 1 then [edge 1 {s with pending := 0,older := s.older+1}]
    else
      let create := [edge 2 {s with phase := 1}]
      if s.older < 8 then edge 0 {s with pending := 1} :: create else create
  | 1 => if s.head+5 < 10 then edge 3 {s with head := s.head+1} :: beginCut s else beginCut s
  | 2 => scan s
  | _ => []

theorem noInheritedCharge (s : State) (n : Nat) : unpaid {s with older := n} = unpaid s := rfl
theorem noRestartCharge (s : State) :
    unpaid {s with head := s.head+1,lost := 1,restarted := 1} = unpaid s := rfl

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms noInheritedCharge
#print axioms noRestartCharge
#print axioms onState
end Wvn.RecoveryGraph
