import FiniteGraph
import LogReplay

/- PS-PROJ-02. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.FailoverCheckpointGraph
open FiniteGraph

structure State where
  len : Nat
  cp : Nat
  cursor : Nat
  view : Nat
  started : Nat
  crashed : Nat
  serving : Nat
  scanned : Nat

def encode (s : State) : Row :=
  [s.len, s.cp, s.cursor, s.view, s.started, s.crashed, s.serving, s.scanned]

def decode : Row → Option State
  | [len, cp, cursor, view, started, crashed, serving, scanned] => some ⟨len, cp, cursor, view, started, crashed, serving, scanned⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (cp : Nat) : State := ⟨2,cp,0,0,0,0,0,0⟩
def initial : Rows := (List.range 4).map (fun c => encode (start c))

def add (v x : Nat) : Option Nat := some (v*10+x)

theorem certified : LogReplay.Valid add 0 [1,2,3] ⟨2,12,true⟩ :=
  ⟨rfl,by decide,rfl⟩

theorem suffix : LogReplay.restore add ⟨2,12,true⟩ [1,2,3] =
    LogReplay.replay add 0 [1,2,3] := LogReplay.checkpoint certified

def boot (s : State) : State :=
  let certified := s.cp == 3
  {s with started := 1, scanned := if certified then 2 else 0, cursor := if certified then 2 else 0, view := if certified then 12 else 0}

def project (s : State) (tag digit : Nat) : Row :=
  let takeover := tag == 5
  edge tag {s with
    cursor := s.cursor+1
    view := (add s.view digit).getD 0
    len := s.len + takeover.toNat
    serving := takeover.toNat
    scanned := s.scanned + takeover.toNat}

def moves (s : State) : Rows :=
  if s.serving == 1 then [] else
  (if s.started == 1 then
    (if s.cursor == s.len then [project s 5 9] else
      if s.scanned == s.len then [project s 1 (s.cursor+1)] else []) ++
    (if s.crashed == 0 then
      [edge 4 {s with cursor := 0, view := 0, scanned := 0, started := 0, crashed := 1}] else [])
  else [edge 0 (boot s)]) ++
  (if s.len == 2 then [edge 2 {s with len := 3}] else []) ++
  (if s.cp > 0 then [edge 3 {s with cp := 0}] else []) ++
  (if s.started == 1 && s.scanned < s.len then [edge 6 {s with scanned := s.scanned+1}] else [])

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms certified
#print axioms suffix
#print axioms onState

end Wvn.FailoverCheckpointGraph
