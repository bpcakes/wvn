import FiniteGraph
import PrefixProjection
/- sharded PROJ-05. PrefixBisect with three arbitrary cached internal
   values, four actual outcomes, three fresh outcomes, and zero or one
   further attempt. The split uses the same probe as PrefixProjection. -/
namespace Wvn.PrefixGraph
open FiniteGraph

structure State where
  p : Nat
  q : Nat
  r : Nat
  lo : Nat
  hi : Nat
  phase : Nat
  actual : Nat
  fresh : Nat
  budget : Nat
  outcome : Nat
  child : Nat
  grand : Nat
  probes : Nat
  retried : Nat
  landed : Nat

def encode (s : State) : Row :=
  [s.p,s.q,s.r,s.lo,s.hi,s.phase,s.actual,s.fresh,s.budget,s.outcome,s.child,
        s.grand,s.probes,s.retried,s.landed]

def decode : Row → Option State
  | [p,q,r,lo,hi,phase,actual,fresh,budget,outcome,child,grand,probes,retried,
        landed] =>
    some ⟨p,q,r,lo,hi,phase,actual,fresh,budget,outcome,child,grand,probes,retried,
        landed⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [0,1].flatMap fun p => [0,1].flatMap fun q =>
  [0,1].flatMap fun r => (List.range 4).flatMap fun result =>
    [0,1,3].flatMap fun fresh => [0,1].map fun n =>
      encode ⟨p,q,r,0,4,0,result,fresh,n,0,0,0,0,0,0⟩

def pass (s : State) : Nat → Bool
  | 0 => true
  | 1 => s.p == 1
  | 2 => s.q == 1
  | 3 => s.r == 1
  | _ => false

def position (s : State) : PrefixProjection.Position := ⟨s.lo,s.hi,s.probes⟩

def splitAt (s : State) :=
  let p := PrefixProjection.probe (pass s) (position s)
  {s with lo := p.lo, hi := p.hi, probes := p.probes}

theorem projected (s : State) (gap : s.lo+1 < s.hi) :
    TraceSpec.allowed (PrefixProjection.machine (pass s) 4)
      (position s) (.action ()) (position (splitAt s)) :=
  (PrefixProjection.exact _ _).mpr ⟨gap,rfl⟩

def zero (s : State) :=
  if s.lo == 0 && s.fresh != 0 then
    {s with phase := 3, outcome := if s.fresh == 1 then 1 else 2}
  else {s with phase := 1}

def observe (s : State) :=
  let retry := s.actual == 1 && s.budget != 0
  let next := {s with phase := if retry then 2 else 3}
  if s.landed == 1 then {next with outcome := 3}
  else if retry then {next with outcome := 0}
  else if s.actual == 1 then {next with outcome := 4, child := 1, grand := 1}
  else {next with outcome := if s.actual == 0 then 5 else 2}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => if s.lo+1 < s.hi then [edge 0 (splitAt s)]
         else if s.lo+1 == s.hi then [edge 1 (zero s)] else []
  | 1 => let work := [edge 3 (observe s)]
         if s.actual == 1 && s.budget == 0 && s.landed == 0 then
           edge 2 {s with landed := 1} :: work
         else work
  | 2 => [0,1,3].map fun a => edge 4 {s with phase := 1,actual := a,budget := 0,retried := 1}
  | _ => []

theorem noSpill (s : State) (gone : s.landed = 1) :
    (observe s).child = s.child ∧ (observe s).grand = s.grand ∧ (observe s).outcome = 3 := by
  simp [observe,gone]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms projected
#print axioms noSpill
#print axioms onState
end Wvn.PrefixGraph
