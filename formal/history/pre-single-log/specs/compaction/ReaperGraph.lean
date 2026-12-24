import FiniteGraph
import ProjectionLimits
import DeleteSafety
/- sharded PROJ-08. Two provider attempts. Bit 0 and bit 1 denote transmissions 1 and 2. A delivered provider request and receipt of its confirmation are distinct steps. -/
namespace Wvn.ReaperGraph
open FiniteGraph

structure State where
  phase : Nat
  due : Nat
  intent : Nat
  issued : Nat
  applied : Nat
  definitive : Nat
  lost : Nat
  copy : Nat
  present : Nat

def encode (s : State) : Row :=
  [s.phase,s.due,s.intent,s.issued,s.applied,s.definitive,s.lost,
    s.copy,s.present]

def decode : Row → Option State
  | [phase,due,intent,issued,applied,definitive,lost,copy,present] =>
    some ⟨phase,due,intent,issued,applied,definitive,lost,copy,
    present⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def start : State := ⟨0,0,0,0,0,0,0,0,0⟩
def initial := [encode start]
def has (mask i : Nat) := (mask &&& i) != 0

def attempt (s : State) (i : Nat) : Rows :=
  let up := s.phase == 0
  [if up && !has (s.due ||| s.issued) i then some (edge 0 {s with due := s.due+i}) else none,
   if up && has s.due i && !has s.intent i then some (edge 1 {s with intent := s.intent+i}) else none,
   if up && has s.due i && !has s.issued i && has s.intent i then
     some (edge 2 {s with issued := s.issued+i}) else none,
   if has s.issued i && !has s.applied i then some (edge 3 {s with applied := s.applied+i}) else none,
   if up && has s.applied i && !has (s.definitive ||| s.lost) i then
     some (edge 4 {s with definitive := s.definitive+i, due := s.due-i}) else none,
   if up && has s.issued i && !has (s.lost ||| s.definitive) i then
     some (edge 5 {s with lost := s.lost+i}) else none].filterMap id

def unresolved (s : State) := s.intent &&& (3 - s.definitive)

def moves (s : State) : Rows :=
  attempt s 1 ++ attempt s 2 ++
  match s.phase with
  | 0 => [edge 6 {s with phase := 1, due := 0}]
  | 1 => [edge 7 {s with phase := 2, due := unresolved s}]
  | 2 => if s.copy == 0 then [edge 8 {s with copy := 1, present := 1}] else []
  | _ => []

def late (s : State) := s.issued &&& (3 - s.applied)
def covered (s : State) (mask : Nat) := (late s &&& mask) == late s
def view (s : State) : Row :=
  [s.phase,(s.due != 0).toNat,(unresolved s != 0).toNat,s.copy,s.present]

-- Even the separate durable intents and confirmations cannot reconstruct
-- the provider's in-flight set. Expose that set only as a proof observer.
def durable (s : State) := (view s, s.due, s.intent, s.definitive)
def logged := { start with due := 1 }
def mirrored := { logged with intent := 1 }
def sent := { mirrored with issued := 1 }

theorem reachablePair :
    edge 0 logged ∈ moves start ∧ edge 1 mirrored ∈ moves logged ∧
    edge 2 sent ∈ moves mirrored ∧ durable mirrored = durable sent ∧
    edge 3 {sent with applied := 1} ∈ moves sent ∧
    edge 3 {mirrored with applied := 1} ∉ moves mirrored := by decide

theorem observer :
    ¬∃ f : _ → Nat, ∀ s, f (durable s) = late s :=
  ProjectionLimits.determined (x := mirrored) (y := sent) rfl (by decide)

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms reachablePair
#print axioms observer
#print axioms onState
end Wvn.ReaperGraph
