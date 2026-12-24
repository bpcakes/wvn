import FiniteGraph
/- sharded MUT-QUE-03. QueueReplay with two descendants. A row ends
   with the flattened (admission, head) pairs of the signed attempts.
   All states retain the high-water mark and both child admissions. -/
namespace Wvn.DeliveryGraph
open FiniteGraph

structure State where
  phase : Nat
  admission : Nat
  head : Nat
  high : Nat
  child : Nat
  grandchild : Nat
  forwarded : Nat
  status : Nat
  events : Nat
  stack : Nat
  again : Nat
  left : Nat
  reports : Row

def encode (s : State) : Row :=
  [s.phase,s.admission,s.head,s.high,s.child,s.grandchild,s.forwarded,s.status,
        s.events,s.stack,s.again,s.left] ++ s.reports

def decode : Row → Option State
  | phase::admission::head::high::child::grandchild::forwarded::status::events::stack::
      again::left::reports =>
    some ⟨phase,admission,head,high,child,grandchild,forwarded,status,events,stack,again,
      left,reports⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := [encode ⟨0,1,3,3,2,3,1,0,0,0,0,0,[1,3]⟩]

def entered (s : State) (head : Nat) := {s with
  phase := 2, admission := s.high+1, head, high := s.high+3, child := s.high+2
  grandchild := s.high+3, status := 0, stack := 0, again := 1}

def reply (s : State) : Rows :=
  let now := [s.admission,s.head]
  let old := [1,3]
  let stale := [s.admission,3]
  [1,s.admission].flatMap fun fwd =>
    [old++old,old++now,now++now,now,stale++stale].map fun rows =>
      edge 2 {s with phase := 3, forwarded := fwd, reports := rows}

def applyReport (s : State) :=
  if s.status == 0 && s.forwarded == s.admission &&
      s.reports == [s.admission,s.head,s.admission,s.head] then
    {s with phase := 4, events := 3, status := 3, stack := 1}
  else {s with phase := 4, events := 0}

def moves (s : State) : Rows :=
  match s.phase with
  | 0 => edge 0 {s with phase := 1, status := 1, left := 1} ::
         edge 0 {s with phase := 1, status := 2, stack := 1, left := 1} :: reply s
  | 1 => if s.status == 2 then [edge 1 (entered s 3),edge 1 (entered s 4)] ++ reply s
         else reply s
  | 2 => reply s
  | 3 => [edge 3 (applyReport s)]
  | 4 => [edge 4 {s with phase := 5}]
  | _ => []

theorem staleAdmission (s : State) (old : s.forwarded ≠ s.admission) :
    applyReport s = {s with phase := 4, events := 0} := by
  simp [applyReport,old]

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms staleAdmission
#print axioms onState
end Wvn.DeliveryGraph
