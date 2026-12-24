import FiniteGraph
import RedactionClosure
import PackLifecycle

/- PS-PROJ-04. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.PackRedactionGraph
open FiniteGraph

structure State where
  phase : Nat
  correct : Nat
  pinned : Nat
  target : Nat
  deleting : Nat
  absent : Nat
  finished : Nat
  cache : Nat
  checkpoint : Nat
  crashed : Nat
  ack : Nat
  offer : Nat
  pendingPut : Nat
  late : Nat
  tip : Nat

def encode (s : State) : Row :=
  [s.phase, s.correct, s.pinned, s.target, s.deleting, s.absent, s.finished, s.cache, s.checkpoint, s.crashed, s.ack, s.offer, s.pendingPut, s.late, s.tip]

def decode : Row → Option State
  | [phase, correct, pinned, target, deleting, absent, finished, cache, checkpoint, crashed, ack, offer, pendingPut, late, tip] => some ⟨phase, correct, pinned, target, deleting, absent, finished, cache, checkpoint, crashed, ack, offer, pendingPut, late, tip⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (valid : Nat) : State := ⟨0,valid,1,0,0,0,0,1,1,0,0,0,0,0,0⟩
def initial : Rows := [encode (start 0), encode (start 1)]

def survives (s : State) :=
  let alias := if s.correct == 1 then 3 else 4
  RedactionClosure.covered [⟨1,⟨5,alias⟩,[]⟩] [4] 2 ⟨5,3⟩

def ready (s : State) :=
  s.finished == 1 && (s.target == 0 || (s.cache == 0 && s.checkpoint == 0))

def moves (s : State) : Rows :=
  let erase := s.target == 1
  let retire := erase || s.phase == 5
  let drained := PackLifecycle.drained 1 (if s.pinned == 1 then some 0 else none)
  if s.ack == 1 then [] else
  (match s.phase with
    | 0 => [edge 0 {s with phase := 1}]
    | 1 => [edge 1 {s with phase := 2, offer := 0, pendingPut := 1}]
    | 2 => [edge 2 {s with phase := 4}] ++
      (if s.offer == 1 && survives s then [edge 4 {s with phase := 3, target := 1, offer := 0}] else [])
    | 4 => [edge 3 {s with phase := 5}]
    | _ => []) ++
  (if s.pinned == 1 then [edge 5 {s with pinned := 0}] else []) ++
  (if retire && (erase || s.tip == 1) && (!erase || drained) && s.deleting == 0 && s.offer == 0 && s.pendingPut == 0 then
    [edge 6 {s with deleting := 1}] else []) ++
  (if s.deleting == 1 && s.absent == 0 then [edge 7 {s with absent := 1}] else []) ++
  (if s.absent == 1 && s.finished == 0 then [edge 8 {s with finished := 1}] else []) ++
  (if erase && s.cache == 1 then [edge 9 {s with cache := 0}] else []) ++
  (if erase && s.checkpoint == 1 then [edge 10 {s with checkpoint := 0}] else []) ++
  (if retire && s.crashed == 0 then [edge 11 {s with crashed := 1, tip := s.tip * s.deleting}] else []) ++
  (if ready s then [edge 12 {s with ack := 1}] else []) ++
  (if s.pendingPut == 1 then [edge 13 {s with pendingPut := 0, absent := 0, offer := if s.phase == 2 then s.correct else 0}] else []) ++
  (if s.offer == 1 && (s.phase == 4 || s.phase == 5) then
    [edge 14 {s with offer := 0}] ++
    (if s.deleting == 0 then
      [edge 15 {s with offer := 0, target := 1, phase := 3, late := 1}] else [])
    else []) ++
  (if (s.phase == 4 || s.phase == 5) && s.tip == 0 && s.deleting == 0 then
    [edge 16 {s with tip := 1}] else [])

theorem sameDigest : survives (start 1) = true ∧ survives (start 0) = false := by decide

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms sameDigest
#print axioms onState

end Wvn.PackRedactionGraph
