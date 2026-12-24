import FiniteGraph
import LiveAttempt
/- sharded MUT-QUE-03. AttemptRace with seven messages. Convert the
   unordered set to distinct authenticated attempt bindings and apply
   LiveAttempt.update. In this race a Pass stays eligible. PassExpiry
   covers later changes to its eligibility. -/
namespace Wvn.AttemptGraph
open FiniteGraph

structure State where
  inbox : Nat
  ledger : Nat
  reusable : Nat
  evicted : Nat
  emitted : Nat
  repeated : Nat
  stale : Nat
  afterPass : Nat
  afterReuse : Nat

def encode (s : State) : Row :=
  [s.inbox,s.ledger,s.reusable,s.evicted,s.emitted,s.repeated,s.stale,
        s.afterPass,s.afterReuse]

def decode : Row → Option State
  | [inbox,ledger,reusable,evicted,emitted,repeated,stale,afterPass,afterReuse] =>
    some ⟨inbox,ledger,reusable,evicted,emitted,repeated,stale,afterPass,afterReuse⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

open AttemptProof AttemptLedger

def initial : Rows := [encode ⟨127,0,0,0,0,0,0,0,0⟩]

def bit (i : Nat) := 2 ^ (i-1)
def has (mask i : Nat) := (mask &&& bit i) != 0

def binding (i : Nat) : Record :=
  let r := prior i
  if i == 5 then {r with fields := {r.fields with baseRev := 79}}
  else if i == 6 then {r with fields := {r.fields with
    entry := {r.fields.entry with admission := 6}}}
  else {r with passed := i == 3}

def receive (s : State) (msg : Nat) :=
  let rest := s.inbox - bit msg
  if msg == 7 then {s with inbox := rest, reusable := 1} else
  let i := if msg == 4 then 1 else msg
  let xs := ([1,2,3].filter (has s.ledger)).map binding
  let active := if s.evicted == 0 then current else none
  let livePass := s.reusable == 1 || has s.ledger 3
  let (next,fire) := LiveAttempt.update active target 80 true livePass xs (binding i)
  let changed := next != xs
  {s with
    inbox := rest
    ledger := if changed then s.ledger ||| bit i else s.ledger
    evicted := if fire then 1 else s.evicted
    emitted := s.emitted + if fire then 3 else 0
    repeated := if changed && has s.ledger i then 1 else s.repeated
    stale := if changed && i > 4 then 1 else s.stale
    afterPass := if changed && pass target xs then 1 else s.afterPass
    afterReuse := if changed && i != 3 && s.reusable == 1 then 1 else s.afterReuse}

def moves (s : State) : Rows :=
  ((List.range 7).filter fun n => has s.inbox (n+1)).map fun n =>
    edge n (receive s (n+1))

theorem receiptOnly (s : State) :
    (receive s 7).ledger = s.ledger ∧ (receive s 7).emitted = s.emitted ∧
    (receive s 7).reusable = 1 := ⟨rfl,rfl,rfl⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms receiptOnly
#print axioms onState
end Wvn.AttemptGraph
