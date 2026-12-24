import FiniteGraph
import PromotionFootprint
/- sharded MUT-REL-01. PromotionOrder uses real typed selector comparison. -/
namespace Wvn.PromotionGraph
open FiniteGraph

structure State where
  phase : Nat
  peer : Nat
  amended : Nat
  reverse : Nat
  together : Nat
  current : Nat
  promoted : Nat
  reconstructed : Nat

def encode (s : State) : Row :=
  [s.phase,s.peer,s.amended,s.reverse,s.together,s.current,s.promoted,
    s.reconstructed]

def decode : Row → Option State
  | [phase,peer,amended,reverse,together,current,promoted,reconstructed] =>
    some ⟨phase,peer,amended,reverse,together,current,promoted,reconstructed⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

open Footprints PromotionFootprint

def initial : Rows := (List.range 36).map fun i =>
  encode ⟨0,i/4,i/2%2,i%2,0,1,0,0⟩

def writer (x : Footprints.Key) : SetPair := ⟨[],[x]⟩
def other : Nat → SetPair
  | 0 => sync (.signer 1)
  | 1 => sync (.signer 2)
  | 2 => writer (.repo (.taint 1))
  | 3 => writer (.repo .taintAll)
  | 4 => writer (.repo (.scopeQual 1 1 1 1))
  | 5 => writer (.repo (.track 1))
  | 6 => writer (.repo (.release 1))
  | 7 => writer (.repo (.job 0 1 1))
  | _ => sync (.signer 3)

def extended := extend (declared 2 2 2) 1 1 ⟨[1,2],[1,2],[(1,1,1,1)],[(0,1,1)]⟩
def admits (peer : Nat) (amended : Bool) :=
  unrelated (other peer) (if amended then extended else declared 2 2 2)

def prior (together reverse : Bool) := together &&
  if reverse then (settle (revoke PromotionFootprint.initial)).verified
  else (revoke (settle PromotionFootprint.initial)).verified

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 {s with phase := 1, together := (admits s.peer (s.amended == 1)).toNat}]
  | 1 =>
    let current := !(s.together == 1 && s.peer == 0)
    let hit := if s.peer = 0 then prior (s.together == 1) (s.reverse == 1) else s.together == 1
    [edge 1 {s with phase := 2, current := current.toNat, promoted := hit.toNat}]
  | 2 => [edge 2 {s with phase := 3, reconstructed := s.promoted}]
  | _ => []

theorem orders : prior true true = false ∧ prior true false = true :=
  ⟨dependsOnFirst.2.2.2,dependsOnFirst.2.2.1⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms orders
#print axioms onState
end Wvn.PromotionGraph
