import FiniteGraph
import LogBounds

/- PS-PROJ-07. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.ReleaseBisectGraph
open FiniteGraph

structure State where
  high : Nat
  issued : Nat
  status : Nat
  promotion : Nat
  effect : Nat
  ever : Nat
  lo : Nat
  hi : Nat
  stage : Nat
  policy : Nat
  restart : Nat
  passIds : Nat
  failIds : Nat

def encode (s : State) : Row :=
  [s.high, s.issued, s.status, s.promotion, s.effect, s.ever, s.lo, s.hi, s.stage, s.policy, s.restart, s.passIds, s.failIds]

def decode : Row → Option State
  | [high, issued, status, promotion, effect, ever, lo, hi, stage, policy, restart, passIds, failIds] => some ⟨high, issued, status, promotion, effect, ever, lo, hi, stage, policy, restart, passIds, failIds⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (policy : Nat) : State := ⟨0,0,0,0,0,0,0,4,0,policy,0,0,0⟩
def initial : Rows := [encode (start 0), encode (start 1)]

def decisions (s : State) : Rows :=
  let mid := (s.lo+s.hi)/2
  if s.stage < 2 then
    [edge 5 {s with lo := mid, stage := s.stage+1},
     edge 6 {s with hi := mid, stage := s.stage+1},
     edge 7 {s with stage := 3}]
  else if s.stage < 4 then
    let revert := s.hi == s.lo+1 && s.policy == 0
    [edge 8 {s with stage := if revert then 4 else 5}]
  else []

def moves (s : State) : Rows :=
  let done := s.issued == 2 && (s.effect == 1 || s.stage >= 4)
  (if s.issued < 2 then
    (LogBounds.increment s.high).toList.map fun n =>
      edge 0 {s with issued := s.issued+1, high := n}
  else []) ++
  (match s.status with
    | 0 => if s.high > 0 then [edge 1 {s with status := 1}] else []
    | 1 => (if s.passIds == 1 then [edge 2 {s with promotion := 2, status := 2}]
            else [edge 10 {s with passIds := 1}]) ++
           (if s.failIds == 1 then [edge 3 {s with promotion := 3, status := 3}]
            else [edge 11 {s with failIds := 1}])
    | 2 => if s.effect == 0 then [edge 4 {s with effect := 1, ever := 1}] else []
    | _ => decisions s) ++
  (if !done && s.restart == 0 then [edge 9 {s with restart := 1}] else [])

theorem unknown (pending : s.stage = 3) (wide : s.lo+1 < s.hi) :
    decisions s = [edge 8 {s with stage := 5}] := by
  have ne : s.hi ≠ s.lo+1 := Nat.ne_of_gt wide
  simp [decisions, pending, ne]

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms unknown
#print axioms onState

end Wvn.ReleaseBisectGraph
