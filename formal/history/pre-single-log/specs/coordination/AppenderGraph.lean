import FiniteGraph
import ShardAppender
/- sharded PROJ-01. Two Repository offers and one independent control
   offer. States end with the actual ordered list of durable winners.
   Status tags are waiting, busy, late, won, collision. -/
namespace Wvn.AppenderGraph
open FiniteGraph

structure State where
  a : Nat
  b : Nat
  c : Nat
  aa : Nat
  bb : Nat
  pa : Nat
  pb : Nat
  wal : Nat
  stale : Nat
  log : Row

def encode (s : State) : Row :=
  [s.a,s.b,s.c,s.aa,s.bb,s.pa,s.pb,s.wal,s.stale] ++ s.log

def decode : Row → Option State
  | a::b::c::aa::bb::pa::pb::wal::stale::log =>
    some ⟨a,b,c,aa,bb,pa,pb,wal,stale,log⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,0,0,0,0,0,0,0,0,[]⟩]

def put (s : State) (first : Bool) :=
  let checked := if first then s.aa else s.bb
  let win := ShardAppender.won checked s.log.length
  let result := if win then 3 else 4
  let log := if win then s.log ++ [if first then 1 else 2] else s.log
  if first then {s with log,a := result} else {s with log,b := result}

def moves (s : State) : Rows :=
  let can := fun other => ShardAppender.free (other == 1) s.wal s.log.length
  let prev := s.log.getLast?.getD 0
  [if s.a == 0 && can s.b then some (edge 0 {s with a := 1,aa := s.wal,pa := prev}) else none,
   if s.b == 0 && can s.a then some (edge 1 {s with b := 1,bb := s.wal,pb := prev}) else none,
   if s.c == 0 then some (edge 2 {s with c := 1}) else none,
   if s.a == 1 && s.b == 0 && s.c != 1 then some (edge 3 {s with a := 2}) else none,
   if s.a == 1 || s.a == 2 then some (edge 4 (put s true)) else none,
   if s.b == 1 then some (edge 5 (put s false)) else none,
   if s.c == 1 then some (edge 6 {s with c := 3}) else none,
   if s.wal < s.log.length then some (edge 7 {s with wal := s.wal+1}) else none].filterMap id

theorem lateCollision (s : State) (taken : s.aa < s.log.length) :
    (put s true).log = s.log ∧ (put s true).a = 4 := by
  simp [put,ShardAppender.won,Nat.ne_of_lt taken]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms lateCollision
#print axioms onState
end Wvn.AppenderGraph
