import FiniteGraph
import LiveAttempt
/- sharded MUT-QUE-03. A real Passed attempt and its only Receipt.
   Aging, a signer retraction and an epoch change all pass through
   the same Check decision used by L1. -/
namespace Wvn.ExpiryGraph
open FiniteGraph

structure State where
  phase : Nat
  cause : Nat
  recorded : Nat
  live : Nat
  failures : Nat
  landed : Nat
  evicted : Nat
  recovered : Nat

def encode (s : State) : Row :=
  [s.phase,s.cause,s.recorded,s.live,s.failures,s.landed,s.evicted,s.recovered]

def decode : Row → Option State
  | [phase,cause,recorded,live,failures,landed,evicted,recovered] =>
    some ⟨phase,cause,recorded,live,failures,landed,evicted,recovered⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

open AttemptProof PassLifetime

def initial : Rows := (List.range 4).map fun cause => encode ⟨0,cause,0,0,0,0,0,0⟩

def snapshot (cause : Nat) :=
  match cause with
  | 1 => staleNow
  | 2 => {context with tainted := [8]}
  | 3 => {context with generation := 2}
  | _ => context

def usable (cause : Nat) := CheckDecision.satisfied policy (snapshot cause) [receipt]

def ledger (s : State) : AttemptLedger.Ledger :=
  (if s.failures == 0 then [] else [prior 2]) ++ (if s.recorded == 1 then [passed] else [])

def fail (s : State) :=
  let xs := ledger s
  let i := if s.phase == 2 then 2 else 3
  let d := LiveAttempt.route current target 80 true policy (snapshot s.cause) [receipt] xs (.report (prior i))
  {s with
    phase := if s.phase == 2 then 3 else 4
    failures := LiveAttempt.failures target d.1
    evicted := (decide (d.2 = Decision.evicted)).toNat}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 {s with phase := 1,recorded := 1,live := (usable 0).toNat}]
  | 1 => [edge 1 {s with phase := 2,live := (usable s.cause).toNat}]
  | 2 =>
    if s.live == 1 then [edge 3 {s with phase := 5,landed := 1}]
    else if s.recovered == 1 then [edge 4 (fail s)]
    else [edge 2 {s with recovered := 1,failures := 0},edge 4 (fail s)]
  | 3 => if s.live == 0 then [edge 4 (fail s)] else []
  | _ => []

theorem freshPeriod :
    let s : State := ⟨2,1,1,0,0,0,0,0⟩
    (fail s).evicted = 0 ∧ (fail s).failures = 1 ∧
    (fail (fail s)).evicted = 1 ∧ (fail (fail s)).failures = 2 := by decide

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms freshPeriod
#print axioms onState
end Wvn.ExpiryGraph
