import FiniteGraph
/- sharded MUT-QUE-01. QueueRestore. Include the two-branch live key,
   the durable shard, and the separately projected sequence of replies.
   The final sequence is length-delimited by the end of the row. -/
namespace Wvn.QueueGraph
open FiniteGraph

structure State where
  phase : Nat
  high : Nat
  branch : Nat
  admission : Nat
  cut : Nat
  requests : Nat
  retired : Nat
  fired : Nat
  shard : Row
  assigned : Row

def encode (s : State) : Row :=
  [s.phase,s.high,s.branch,s.admission,s.cut,s.requests,s.retired,s.fired,s.shard.length] ++
    (s.shard ++ s.assigned)

def decode : Row → Option State
  | phase::high::branch::admission::cut::requests::retired::fired::n::vals =>
    some ⟨phase,high,branch,admission,cut,requests,retired,fired,vals.take n,vals.drop n⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := by
  simp [decode,encode]

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,1,1,1,0,0,0,0,[1],[1]⟩]

def restore (s : State) (n : Nat) := {s with
  phase := 3,cut := n,retired := s.shard.length,high := n
  branch := 0,admission := 0,assigned := s.shard.take n}

def moves (s : State) : Rows :=
  let cuts := (List.range (s.high+1)).map fun n => edge 2 (restore s n)
  match s.phase with
  | 0 => edge 0 {s with phase := 1,shard := s.shard ++ [2]} :: cuts
  | 1 => edge 1 {s with phase := 2,high := 2,assigned := s.shard,branch := 2,admission := 2} :: cuts
  | 2 => cuts
  | 3 =>
    if s.high < s.shard.length then [edge 3 {s with
      high := s.high+1,assigned := s.assigned ++ [s.shard[s.high]?.getD 0]}]
    else if s.high == s.shard.length then [edge 4 {s with phase := 4}] else []
  | 4 => [edge 5 {s with phase := 5,requests := s.assigned.head?.getD 0}]
  | 5 => [1,2].map fun branch =>
    let n := s.high+1
    edge 6 {s with
      phase := 6,high := n,branch,admission := n
      shard := s.shard ++ [n],assigned := s.assigned ++ [n]}
  | 6 => [edge 7 {s with phase := 7,fired := (s.branch == 1 && s.admission == 1).toNat}]
  | 7 =>
    let high := if s.high < 3 then s.high+1 else s.high
    let shard := if high == s.high then s.shard else s.shard ++ [high]
    [edge 8 {s with phase := 8,high,shard,assigned := shard}]
  | _ => []

theorem cutsClear (s : State) (n : Nat) :
    (restore s n).branch = 0 ∧ (restore s n).admission = 0 ∧
    (restore s n).shard = s.shard := ⟨rfl,rfl,rfl⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := by
  simp [model,roundtrip]

#print axioms roundtrip
#print axioms cutsClear
#print axioms onState
end Wvn.QueueGraph
