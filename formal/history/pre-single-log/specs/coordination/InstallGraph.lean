import FiniteGraph
/- sharded MUT-RST-02. RetryInstall with a smaller bound of 16, two
   revocations and two possible crashes. One clock unit is 60,000 ms.
   Stages are scan, sync, settle, sealed, ready and blocked. -/
namespace Wvn.InstallGraph
open FiniteGraph

structure State where
  stage : Nat
  control : Nat
  repo : Nat
  pending : Nat
  missing : Nat
  paid : Nat
  starts : Nat
  barriers : Nat
  finishes : Nat
  original : Nat
  generation : Nat
  peak : Nat
  ceiling : Nat
  failed : Nat

def encode (s : State) : Row :=
  [s.stage,s.control,s.repo,s.pending,s.missing,s.paid,s.starts,s.barriers,
        s.finishes,s.original,s.generation,s.peak,s.ceiling,s.failed]

def decode : Row → Option State
  | [stage,control,repo,pending,missing,paid,starts,barriers,finishes,original,
        generation,peak,ceiling,failed] =>
    some ⟨stage,control,repo,pending,missing,paid,starts,barriers,finishes,original,
        generation,peak,ceiling,failed⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 3).flatMap fun n =>
  [3,14,15].flatMap fun peak => [12,14,15].map fun clock =>
    encode ⟨0,7,10,2,n,0,0,0,0,n,1,peak,clock,0⟩

def crash (s : State) := {s with stage := 0, failed := s.failed+1}

def advance (s : State) : Rows :=
  match s.stage with
  | 0 =>
    if s.peak + 1 ≥ 16 then [edge 1 {s with stage := 5}]
    else if s.control + 2 + s.pending < 16 ∧ s.repo + 1 + s.missing < 16 then
      [edge 0 {s with
        stage := 1, control := s.control+1, starts := s.starts+1,
        generation := s.peak+1, peak := s.peak+1}]
    else []
  | 1 =>
    if s.missing > 0 then
      [edge 2 {s with repo := s.repo+1, paid := s.paid+1, missing := s.missing-1}]
    else [edge 3 {s with stage := 2, repo := s.repo+1, barriers := s.barriers+1}]
  | 2 =>
    if s.pending > 0 then
      [edge 4 {s with pending := s.pending-1, control := s.control+1}]
    else if s.ceiling + 1 ≥ 16 then [edge 6 {s with stage := 5}]
    else [edge 5 {s with
      stage := 3, ceiling := s.ceiling+1, control := s.control+1,
      finishes := s.finishes+1}]
  | 3 => [edge 8 {s with stage := 4}]
  | _ => []

def moves (s : State) : Rows :=
  if 0 < s.stage ∧ s.stage ≤ 3 ∧ s.failed < 2 then edge 7 (crash s) :: advance s
  else advance s

theorem credit (s : State) :
    (crash s).missing = s.missing ∧ (crash s).paid = s.paid ∧
    (crash s).peak = s.peak ∧ (crash s).repo = s.repo := ⟨rfl,rfl,rfl,rfl⟩

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms credit
#print axioms onState
end Wvn.InstallGraph
