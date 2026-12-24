import ContentOracle
import MixedOracle
import LookupOracle
import EvidenceOracle
import DelegationOracle
import DerivedOracle
import ReceiptOracle
import QueueOracle
import BoundaryOracle
import RefinementOracle
import TrainOracle
import DecisionOracle
import LogOracle
import LogAppenderGraph
import FailoverCheckpointGraph
import IdentityTokenGraph
import PackRedactionGraph
import CheckSettlementGraph
import ParallelMergeTrainGraph
import ReleaseBisectGraph
import BundleVerifyGraph
import OracleArgs
/- Canonical, length-framed CBOR differential driver. See runner/ORACLE.md.
   No Repository, network access or side effects outside stdin and stdout. -/
namespace Wvn.Oracle
open OracleCbor OracleArgs

-- Keep the published selectors for the eight PS-PROJ-01..08 models.
def graph : Nat → Option FiniteGraph.Model
  | 23 => some LogAppenderGraph.model
  | 24 => some FailoverCheckpointGraph.model
  | 25 => some IdentityTokenGraph.model
  | 26 => some PackRedactionGraph.model
  | 27 => some CheckSettlementGraph.model
  | 28 => some ParallelMergeTrainGraph.model
  | 29 => some ReleaseBisectGraph.model
  | 30 => some BundleVerifyGraph.model
  | _ => none

def edgeDecision : Nat → List Value → Option Value
  | 131,[.nat n,src,.nat tag,dst] => do
    return .flag (← FiniteGraph.step (← graph n) (← numbers src) tag (← numbers dst))
  | 132,[.nat n,src,.flag idle,edges] => do
    return .flag (← FiniteGraph.compareAt (← graph n) (← numbers src) idle (← vector numbers edges))
  | 133,[.nat n,seeds] => do
    return .flag (FiniteGraph.same (← graph n).starts (← vector numbers seeds))
  | _,_ => none

-- Keep pattern compilation local to each operation range.
def evaluate (op : Nat) (args : List Value) : Option Value :=
  if op < 203 then edgeDecision op args
  else if op < 216 then LogOracle.compute op args
  else if op < 220 then DecisionOracle.compute op args
  else if op < 227 then TrainOracle.compute op args
  else if op < 234 then ContentOracle.compute op args
  else if op < 235 then MixedOracle.compute op args
  else if op < 237 then LookupOracle.compute op args
  else if op < 239 then EvidenceOracle.compute op args
  else if op < 240 then DelegationOracle.compute op args
  else if op < 242 then DerivedOracle.compute op args
  else if op < 243 then ReceiptOracle.compute op args
  else if op < 244 then QueueOracle.compute op args
  else if op < 252 then BoundaryOracle.compute op args
  else RefinementOracle.compute op args

def request : Value → Option Value
  | .array (.nat 1 :: .nat op :: args) => evaluate op args
  | _ => none

def response (raw : ByteArray) : Value :=
  match decode raw with
  | none => .array [.nat 1,.nat 1]
  | some value =>
    match request value with
    | none => .array [.nat 1,.nat 2]
    | some result => .array [.nat 1,.nat 0,result]

theorem transport (ok : response raw = .array [.nat 1,.nat 0,answer]) :
    ∃ op args, encode (.array (.nat 1 :: .nat op :: args)) = some raw ∧
      evaluate op args = some answer := by
  unfold response at ok
  split at ok
  · simp at ok
  · rename_i value parsed
    split at ok
    · simp at ok
    · rename_i output typed
      have eq : output = answer := by injection ok with h; simp at h; exact h
      subst output
      unfold request at typed
      split at typed
      · exact ⟨_,_,(canonical parsed).2.1,typed⟩
      · contradiction

theorem badBytes (bad : decode raw = none) :
    response raw = .array [.nat 1,.nat 1] := by simp [response,bad]

theorem badSchema (parsed : decode raw = some x) (bad : request x = none) :
    response raw = .array [.nat 1,.nat 2] := by simp [response,parsed,bad]

-- Read exactly one bounded frame even when the pipe supplies short
-- fragments. A truncated frame loses synchronization and stops the stream.
def readN (input : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  while data.size < n do
    let part ← input.read (n-data.size).toUSize
    if part.size = 0 then break
    data := data ++ part
  return data

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let length ← readN input 4
    if length.size = 0 then break
    unless length.size = 4 do throw (IO.userError "Incomplete oracle frame header")
    let n := unsigned length
    if n > maxFrame then throw (IO.userError "Oversized oracle frame")
    let raw ← readN input n
    unless raw.size = n do throw (IO.userError "Incomplete oracle frame")
    let some reply := encode (response raw) | throw (IO.userError "Unencodable oracle response")
    output.write (bigEndian 4 reply.size ++ reply)
    output.flush

#print axioms transport
#print axioms badBytes
#print axioms badSchema

end Wvn.Oracle
