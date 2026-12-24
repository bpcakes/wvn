import FiniteGraph
import StopEvidence
/- The guarded §6.4 interpretation of sharded MUT-CHK-02..03. No terminal report can imply cleanup from its outcome code alone. -/
namespace Wvn.CleanupGraph
open FiniteGraph

structure State where
  phase : Nat
  reported : Nat
  same : Nat
  proof : Nat
  fences : Nat
  deploy : Nat
  effect : Nat
  fresh : Nat
  recorded : Nat
  available : Nat
  retry : Nat

def encode (s : State) : Row :=
  [s.phase,s.reported,s.same,s.proof,s.fences,s.deploy,s.effect,
    s.fresh,s.recorded,s.available,s.retry]

def decode : Row → Option State
  | [phase,reported,same,proof,fences,deploy,effect,fresh,recorded,
    available,retry] =>
    some ⟨phase,reported,same,proof,fences,deploy,effect,fresh,
    recorded,available,retry⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

def edge (n : Nat) (s : State) : Row := n :: encode s

def initial : Rows := (List.range 768).map fun i =>
  encode ⟨0,i%3,i/3%2,i/6%2,i/12%8,i/96%2,i/192%2,i/384%2,0,0,0⟩

def stopped (kind : Nat) (proved : Bool) : Bool :=
  let localState := match kind with
  | 0 => RecoverWire.State.settled 1 1 proved
  | 1 => .settled 2 0 proved
  | _ => if proved then .never else .running
  StopEvidence.evidence localState

theorem verified : stopped kind evidence = evidence := by
  unfold stopped
  split <;> cases evidence <;> rfl

def certified (kind : Nat) (same proof : Bool) (fences : Nat) :=
  same && (stopped kind proof || fences == 7)

def allow (available deploy effect fresh : Bool) :=
  available && fresh && (!deploy || effect)

theorem exclusion {same : Bool} : allow (certified kind same checked mask) deploy effect fresh = true ↔
    same = true ∧ (checked = true ∨ mask = 7) ∧ fresh = true ∧ (deploy = false ∨ effect = true) := by
  simp [allow,certified,verified,and_assoc]

def outputs (n kind : Nat) (same proof : Bool) (fence : Nat) (deploy effect fresh : Bool) :=
  let yes := certified kind same proof fence
  [decide (1 ≤ n) && yes,decide (2 ≤ n) && yes,decide (3 ≤ n) && allow yes deploy effect fresh]

def moves (s : State) : Rows :=
  match s.phase with
  | 0 =>
    let yes := certified s.reported (s.same == 1) (s.proof == 1) s.fences
    [edge 0 {s with phase := 1, recorded := yes.toNat}]
  | 1 => [edge 1 {s with phase := 2, available := s.recorded}]
  | 2 =>
    let retry := allow (s.available == 1) (s.deploy == 1) (s.effect == 1) (s.fresh == 1)
    [edge 2 {s with phase := 3, retry := retry.toNat}]
  | _ => []

def model : Model := ⟨initial,fun raw => (decode raw).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms verified
#print axioms exclusion
#print axioms onState
end Wvn.CleanupGraph
