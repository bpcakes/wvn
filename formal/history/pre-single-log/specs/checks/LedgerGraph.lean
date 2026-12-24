import FiniteGraph
import RecoverWire
/- sharded MUT-CHK-03. RunnerLedger is the projection onto one local key. -/
namespace Wvn.LedgerGraph
open FiniteGraph

structure State where
  state : Nat
  pending : Nat
  launched : Nat
  crashed : Nat
  signedNever : Nat
  finished : Nat
  leaseSeen : Nat
  replaced : Nat

def encode (s : State) : Row :=
  [s.state,s.pending,s.launched,s.crashed,s.signedNever,s.finished,s.leaseSeen,
    s.replaced]

def decode : Row → Option State
  | [state,pending,launched,crashed,signedNever,finished,leaseSeen,replaced] =>
    some ⟨state,pending,launched,crashed,signedNever,finished,leaseSeen,replaced⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,0,0,0,0,0,0,0⟩]

def job : WireSettlement.Origin :=
  ⟨"ds",0,"ci:test",4,"worker",⟨(List.replicate 32 1).toArray⟩,⟨(List.replicate 32 2).toArray⟩,1⟩

def row : Nat → Option RecoverWire.State
  | 0 => none
  | 1 => some .running
  | 2 => some .never
  | _ => some (.settled 1 1 true)

def signal : Nat → RecoverWire.Event
  | 0 => .launch job
  | 1 => .query job
  | 2 => .finish job 1 1 true
  | _ => .reboot

def project : Option RecoverWire.State → Nat
  | none => 0
  | some .running => 1
  | some .never => 2
  | some (.settled _ _ _) => 3

def localStep (n e : Nat) :=
  project (RecoverWire.step (fun _ => row n) (signal e) (RecoverWire.key job))

theorem locked (event : Nat) : localStep 2 event = 2 := by
  have h := RecoverWire.remains (s:=fun _ => row 2) (i:=RecoverWire.key job)
    (st:=.never) rfl (by simp [RecoverWire.finalState]) (signal event)
  simp [localStep,h,project]

def moves (s : State) : Rows :=
  let query := if s.state = 0 ∧ s.pending = 0 then [edge 0 {s with pending := 1}] else []
  let commit := if s.pending = 1 ∧ s.state = 0 then
    [edge 1 {s with pending := 0,state := localStep s.state 1}] else []
  let reply := if s.state = 2 ∧ s.signedNever = 0 then [edge 2 {s with signedNever := 1}] else []
  let offer := if s.leaseSeen = 0 then
    [edge 3 {s with leaseSeen := 1,launched := (s.state == 0).toNat,state := localStep s.state 0,pending := 0}] else []
  let done := if s.state = 1 then [edge 4 {s with state := localStep s.state 2,finished := 1}] else []
  let crash := if s.crashed = 0 then
    [edge 5 {s with state := localStep s.state 3,crashed := 1,pending := 0}] else []
  let replace := if s.replaced = 0 ∧ (s.signedNever = 1 ∨ s.finished = 1) then
    [edge 6 {s with replaced := 1}] else []
  query ++ commit ++ reply ++ offer ++ done ++ crash ++ replace

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms locked
#print axioms onState
end Wvn.LedgerGraph
