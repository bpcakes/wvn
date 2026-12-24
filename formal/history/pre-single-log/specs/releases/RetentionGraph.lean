import FiniteGraph
import AsyncDispatch
/- sharded WIRE-CHK-04 and sharded MUT-REL-01. Exact AsyncRetention successor rows. -/
namespace Wvn.RetentionGraph
open FiniteGraph

structure State where
  phase : Nat
  amended : Nat
  pureJob : Nat
  required : Nat
  same : Nat
  later : Nat
  closed : Nat
  current : Nat
  dispatched : Nat
  retained : Nat
  verified : Nat
  replayed : Nat

def encode (s : State) : Row :=
  [s.phase,s.amended,s.pureJob,s.required,s.same,s.later,s.closed,
    s.current,s.dispatched,s.retained,s.verified,s.replayed]

def decode : Row → Option State
  | [phase,amended,pureJob,required,same,later,closed,current,dispatched,
    retained,verified,replayed] =>
    some ⟨phase,amended,pureJob,required,same,later,closed,current,
    dispatched,retained,verified,replayed⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 128).map fun n =>
  encode ⟨0,n%2,n/2%2,n/4%2,n/8%2,n/16%2,n/32%2,n/64,0,0,0,0⟩

def policy (s : State) : AsyncDispatch.Rule :=
  if s.amended = 1 then .retainFirst else .published

def dispatch (s : State) := !(AsyncDispatch.skip (policy s) (s.required == 1) (s.pureJob == 1))

def persist (s : State) :=
  s.dispatched == 1 && s.same == 1 && s.later == 1 && s.closed == 1

def promote (s : State) := s.required == 1 &&
  AsyncDispatch.promote [0] (fun _ => s.retained == 1) (fun _ => s.current == 1)

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 {s with phase := 1, dispatched := (dispatch s).toNat}]
  | 1 => [edge 1 {s with phase := 2, retained := (persist s).toNat}]
  | 2 => [edge 2 {s with phase := 3, verified := (promote s).toNat}]
  | 3 => [edge 3 {s with phase := 4, replayed := (s.verified == 1 && s.retained == 1).toNat}]
  | _ => []

theorem amendedRetains (s : State) (a : s.amended = 1) (r : s.required = 1) :
    dispatch s = true := by
  simp [dispatch,policy,a,r,AsyncDispatch.skip]

theorem specified (s : State) (a : s.amended = 0) (p : s.pureJob = 1) :
    dispatch s = false := by
  simp [dispatch,policy,a,p,AsyncDispatch.skip]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms amendedRetains
#print axioms specified
#print axioms onState
end Wvn.RetentionGraph
