import FiniteGraph
import SlotHandoff
/- sharded MUT-SLOT-01. Enumerate watcher, path, operation and stat
   classes. Compute all four effects through the Slot predicate. -/
namespace Wvn.WatchGraph
open FiniteGraph

structure State where
  op : Nat
  hint : Nat
  change : Nat
  path : Nat
  scanned : Nat
  hashed : Nat
  kept : Nat
  logged : Nat
  done : Nat

def encode (s : State) : Row :=
  [s.op,s.hint,s.change,s.path,s.scanned,s.hashed,s.kept,s.logged,s.done]

def decode : Row → Option State
  | [op,hint,change,path,scanned,hashed,kept,logged,done] =>
    some ⟨op,hint,change,path,scanned,hashed,kept,logged,done⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 5).flatMap fun op =>
  (List.range 4).flatMap fun hint => (List.range 5).flatMap fun change =>
    (List.range 4).map fun path => encode ⟨op,hint,change,path,0,0,0,0,0⟩

def seen (s : State) : Watch.Seen :=
  let now : Watch.Stat :=
    ⟨1,2,3,4,(s.change == 1).toNat,(s.change == 2).toNat,1+(s.change == 3).toNat⟩
  let cache := {now with size := 4 + (s.change == 0).toNat}
  ⟨⟨1,2,1⟩,⟨1,if s.hint == 3 then 1 else 2,1⟩,cache,now,1,s.hint == 2,s.hint == 0,0,1⟩

def moves (s : State) : Rows :=
  if s.done != 0 then [] else
    let op := ( [Watch.Op.read,.checkpoint,.submit,.ephemeral,.reset][s.op]?).getD .read
    match SlotHandoff.visit op (seen s) (s.path != 1) (s.path != 3) (s.path == 2) with
    | [scan,keep,hash,record] => [edge 0 {s with
        scanned := scan.toNat, kept := keep.toNat, hashed := hash.toNat
        logged := record.toNat, done := 1}]
    | _ => []

theorem oneVisit (s : State) (done : s.done = 1) : moves s = [] := by
  simp [moves,done]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms oneVisit
#print axioms onState
end Wvn.WatchGraph
