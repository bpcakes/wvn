import FiniteGraph
import SlotAudit
/- sharded PROJ-10. One Slot through a possible second startup and re-audit. -/
namespace Wvn.SlotGraph
open FiniteGraph

structure State where
  phase : Nat
  per : Nat
  restricted : Nat
  stopped : Nat
  spare : Nat
  blocker : Nat
  uid : Nat
  retired : Nat
  fence : Nat
  hints : Nat
  again : Nat
  issued : Nat

def encode (s : State) : Row :=
  [s.phase,s.per,s.restricted,s.stopped,s.spare,s.blocker,s.uid,
    s.retired,s.fence,s.hints,s.again,s.issued]

def decode : Row → Option State
  | [phase,per,restricted,stopped,spare,blocker,uid,retired,fence,
    hints,again,issued] =>
    some ⟨phase,per,restricted,stopped,spare,blocker,uid,retired,
    fence,hints,again,issued⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 160).map fun i =>
  encode ⟨0,i%2,i/2%2,i/4%2,i/8%4+1,i/32,1,0,1,1,0,0⟩

def slot (s : State) : SlotAudit.State :=
  ⟨s.per == 1,s.uid,1,if s.retired = 1 then [1,2] else [2],s.fence == 1,s.hints == 1⟩

def facts (s : State) : SlotAudit.Reset :=
  ⟨s.restricted == 1,s.blocker != 1,s.blocker != 2,s.blocker != 3,s.blocker != 4⟩

def update (s : State) (phase : Nat) (r : SlotAudit.State) : State :=
  {s with phase, uid := r.uid, retired := (r.spent.contains 1).toNat, fence := r.fenced.toNat, hints := r.hints.toNat}

def prepare (s : State) : State :=
  let v := slot s
  if v.fenced then update s 3 v
  else match SlotAudit.retire v s.spare [3] true true with
  | none => update s 4 v
  | some t => update s 3 t

def grant (s : State) : State :=
  match SlotAudit.handoff (slot s) (facts s) 2 with
  | none => {s with phase := 4}
  | some u => {(update s 4 u) with issued := 1}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => [edge 0 (update s 1 (SlotAudit.reboot (slot s)))]
  | 1 => [edge 1 (update s 2 (SlotAudit.confirmed (slot s) (s.stopped == 1 || s.uid == 4)))]
  | 2 => [edge 2 (prepare s)]
  | 3 => (if s.again = 0 then [edge 3 {s with phase := 0, again := 1}] else []) ++ [edge 4 (grant s)]
  | _ => []

theorem interruption (s : State) :
    (update s 1 (SlotAudit.reboot (slot s))).fence = 0 ∧
    (update s 1 (SlotAudit.reboot (slot s))).hints = 0 := ⟨rfl,rfl⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms interruption
#print axioms onState
end Wvn.SlotGraph
