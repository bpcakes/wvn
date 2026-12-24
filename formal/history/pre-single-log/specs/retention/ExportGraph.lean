import FiniteGraph
/- sharded MUT-S07-01. ExportRecovery. The final private interval has
   its own permission check. A file then requires a flush and a second
   renewal. A rename can roll back until both parents are durable. -/
namespace Wvn.ExportGraph
open FiniteGraph

structure State where
  kind : Nat
  phase : Nat
  auth : Nat
  live : Nat
  cancel : Nat
  temp : Nat
  exposed : Nat
  certified : Nat
  complete : Nat
  result : Nat
  removed : Nat
  stopped : Nat
  crashed : Nat
  sealed : Nat
  parent : Nat
  flushed : Nat
  ack : Nat

def encode (s : State) : Row :=
  [s.kind,s.phase,s.auth,s.live,s.cancel,s.temp,s.exposed,s.certified,s.complete,
        s.result,s.removed,s.stopped,s.crashed,s.sealed,s.parent,s.flushed,s.ack]

def decode : Row → Option State
  | [kind,phase,auth,live,cancel,temp,exposed,certified,complete,result,removed,
        stopped,crashed,sealed,parent,flushed,ack] =>
    some ⟨kind,phase,auth,live,cancel,temp,exposed,certified,complete,result,removed,
        stopped,crashed,sealed,parent,flushed,ack⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [0,1].map fun k =>
  encode ⟨k,0,1,1,0,(k == 0).toNat,0,0,0,0,0,0,0,0,0,0,0⟩

def good (s : State) := s.auth == 1 && s.live == 1 && s.cancel == 0

def environment (s : State) : Rows :=
  (if s.cancel == 0 then [edge 0 {s with cancel := 1}] else []) ++
  (if s.auth == 1 then [edge 1 {s with auth := 0}] else []) ++
  (if s.live == 1 then [edge 2 {s with live := 0}] else [])

def stop (s : State) : Rows :=
  let t := {s with live := 0, stopped := 1}
  if s.kind == 0 then [edge 12 {t with phase := 8, result := 0}]
  else [1,2].map fun result => edge 12 {t with phase := 11, result}

def privateMove (s : State) : Rows :=
  if !good s then [] else
    match s.phase with
    | 0 => [edge 3 {s with phase := 1, exposed := 0}]
    | 1 => [edge 4 {s with phase := 2, certified := 1}]
    | 2 => if s.kind == 0 then [edge 5 {s with phase := 3, flushed := 1}]
           else [edge 8 {s with
             phase := 10, live := 0, exposed := 1, temp := 0, complete := 0, stopped := 0}]
    | 3 => if s.kind == 0 then [edge 6 {s with phase := 4}] else []
    | 4 => [edge 7 {s with phase := 5, sealed := 1}]
    | 5 => if s.kind == 0 then [edge 8 {s with
             phase := 6, exposed := 1, temp := 0, complete := 1, stopped := 0}] else []
    | _ => []

def crash (s : State) : Rows :=
  let t := {s with phase := 8, live := 0, crashed := 1}
  if s.crashed != 0 || s.phase > 8 then []
  else if s.phase == 6 && s.parent < 2 then [edge 14 t,edge 14 {t with temp := 1, complete := 0}]
  else [edge 14 t]

def service (s : State) : Rows :=
  match s.phase with
  | 6 =>
    if s.parent < 2 then
      [edge 9 {s with parent := s.parent+1},edge 13 {s with phase := 12, live := 0}]
    else if s.parent == 2 then [edge 10 {s with phase := 7, live := 0, ack := 1}]
    else []
  | 7 => [edge 11 {s with phase := 10}]
  | 8 =>
    let ok := edge 15 {s with phase := 9, temp := 0, removed := 0}
    if s.temp == 1 then [ok,edge 15 {s with phase := 12, removed := 0}] else [ok]
  | 9 => [edge 16 {s with phase := 13},edge 16 {s with phase := 12, parent := 3}]
  | _ => []

def moves (s : State) : Rows :=
  crash s ++ (if s.phase < 6 then environment s ++ stop s ++ privateMove s else service s)

theorem noMore (s : State) (bad : good s = false) : privateMove s = [] := by
  simp [privateMove,bad]

theorem pastFlush (s : State) (published : s.phase = 6) (both : 2 ≤ s.parent)
    (fresh : s.crashed = 0) :
    crash s = [edge 14 {s with phase := 8,live := 0,crashed := 1}] := by
  simp [crash,published,fresh,Nat.not_lt.mpr both]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms noMore
#print axioms pastFlush
#print axioms onState
end Wvn.ExportGraph
