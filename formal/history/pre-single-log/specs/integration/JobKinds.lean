import JobRecords
import WireCbor
/- §6.4. The discriminants are specified independently of unit
   payload encoding and field names. Decode by record family. -/
namespace Wvn.JobKinds
open JobRecords

inductive RecoveryTag where
  | running | neverStarted | settled

def terminal : TerminalKind → Nat
  | .passed => 0
  | .failed => 1
  | .cancelled => 2

def terminalAt : Nat → Option TerminalKind
  | 0 => some .passed
  | 1 => some .failed
  | 2 => some .cancelled
  | _ => none

def recovery : RecoveryTag → Nat
  | .running => 0
  | .neverStarted => 1
  | .settled => 2

def recoveryAt : Nat → Option RecoveryTag
  | 0 => some .running
  | 1 => some .neverStarted
  | 2 => some .settled
  | _ => none

theorem terminalExact (v : TerminalKind) : terminalAt (terminal v) = some v := by
  cases v <;> rfl

theorem recoveryExact (v : RecoveryTag) : recoveryAt (recovery v) = some v := by
  cases v <;> rfl

theorem unknown (high : 2 < n) :
    terminalAt n = none ∧ recoveryAt n = none := by
  unfold terminalAt recoveryAt
  split <;> first | omega | exact ⟨rfl,rfl⟩

theorem terminalSum (v : TerminalKind) (p : WireCbor.Data) :
    WireCbor.variant (terminal v) p = some (.array [.nat (terminal v),p]) := by
  cases v <;> rfl

theorem recoverySum (v : RecoveryTag) (p : WireCbor.Data) :
    WireCbor.variant (recovery v) p = some (.array [.nat (recovery v),p]) := by
  cases v <;> rfl

#print axioms terminalExact
#print axioms recoveryExact
#print axioms unknown
#print axioms terminalSum
#print axioms recoverySum
end Wvn.JobKinds
