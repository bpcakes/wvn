import LogSchemas
import SequenceOrder
import ReadLease
import RepositoryAccess
import CoreReader
import CoreManifest
import ErasureReplay
import DeleteAuthority
import BundleCompleteness
import BundleStream
import OracleArgs
/- Executable Ring 0 wire, replay and arithmetic decisions.
   See runner/ORACLE.md. Primitive operations are explicit observations. -/
namespace Wvn.LogOracle
open OracleArgs OracleCbor
open SignedRecords hiding bytes

def optionNat : Option Nat → Value
  | none => .null
  | some n => .nat n

def flagResult (x : Bool) : Option Value := some (.flag x)

def test : Nat → Option Test
  | 0 => some (JournalCbor.defaults 32)
  | 1 => some RecordCbor.digest
  | 2 => some RecordCbor.verifyingKey
  | 3 => some RecordCbor.signature
  | 4 => some claims
  | 5 => some token
  | 6 => some approval
  | 7 => some signedApproval
  | 8 => some receipt
  | 9 => some signedReceipt
  | 10 => some settlement
  | 11 => some signedSettlement
  | 12 => some target
  | 13 => some intent
  | 14 => some spec
  | 15 => some environment
  | 16 => some recovery
  | 17 => some signedRecovery
  | 18 => some LogSchemas.header
  | 19 => some LogSchemas.lifecycle
  | 20 => some packMeta
  | 21 => some LogSchemas.queueOp
  | 22 => some caller
  | 23 => some prose
  | 24 => some leaseInputs
  | _ => none

def legs (xs : List Value) : Option (List (List SequenceWire.Event)) :=
  xs.mapM fun v => do
    let .array rows := v | none
    rows.mapM fun r => do SequenceWire.read (← bytes r)

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 203,[.nat tag,.bytes raw] => do
    let accept ← test tag
    return .flag ((RecordCbor.decode raw).any accept)
  | 204,[.bytes raw] =>
    some (optionNat ((RecordCbor.decode raw).bind LogSchemas.inspect))
  | 205,[.bytes raw] =>
    some (((LogSchemas.tags raw).map (fun xs => Value.array (xs.map .nat))).getD .null)
  | 206,[.array [.nat len,.nat epoch,.nat clock,previous],.array [.nat ordinal,prior,.nat ep,
      .nat now,tags,claim,.bytes id]] => do
    let s : LogOrder.Cursor := ⟨len,epoch,clock,(← optional bytes previous).map ByteArray.toList⟩
    let h : LogOrder.Header := ⟨ordinal,(← optional bytes prior).map ByteArray.toList,ep,now,
      ← numbers tags,← optional nat claim,id.toList⟩
    return .flag (LogOrder.check s h)
  | 207,[.nat stamp,.nat cursor,.nat epoch,.flag halted,.nat now,.nat floor,.nat tip,.nat active] =>
    let s : ReadLease.Local := ⟨stamp,cursor,epoch,halted⟩
    some (.array [.flag (ReadLease.eligible s now floor),.flag (ReadLease.current s now floor tip active)])
  | 208,[.nat x,.nat y,.nat e,.nat stamp,.nat ep,.nat now] =>
    some (.array [optionNat (LogBounds.counterSum x y),optionNat (LogBounds.increment x),
      .flag (LogBounds.clockOK now),.flag (LogBounds.claimOK e stamp ep now)])
  | 209,[.bytes repo,.bytes name,.array frames] => do
    let k := (← WireCbor.utf8 repo,← WireCbor.utf8 name)
    let some projected := legs frames | return .null
    let some view := SequenceOrder.history SequenceFold.empty projected | return .null
    return .array [.nat (view.seq k),.nat view.effects.length,
       .array ((projected.flatten.filterMap (SequenceOrder.pick k)).map .nat)]
  | 210,[raw,expected,observed] => do
    let bytes ← octets raw
    let observed ← octets observed
    let some (f,entries) := CoreReader.inspect (fun _ => observed) (← octets expected) bytes | return .null
    let info := entries.map fun e => Value.array [.nat e.row.offset,.nat e.row.compressed,
        .nat e.row.plain,.nat e.row.kind]
    return .array [.nat f.category,.nat f.alg,.nat f.count,.nat f.offset,.nat f.index,.array info]
  | 211,[.nat category,.nat alg,.nat kind,.nat plain,.bytes input] => do
    guard (1 ≤ alg ∧ alg ≤ 3)
    let f : CorePack.Footer := ⟨category,alg,1,input.size,0,[]⟩
    let r : CorePack.Row := ⟨0,input.size,plain,kind⟩
    let some parsed := CoreEnvelope.parse f r input.toList | return .null
    return .array [.nat parsed.flags,.nat ((parsed.dictionary.getD []).length),.nat parsed.data.length]
  | 212,[.bytes table,.nat n,.nat fp,.bytes bs] => do
    if table.size != 2048 || n ≥ ChunkWire.maximum || (n == 0 && fp != 0) then return .null
    let s := CoreCuts.scan (FastCDC.table table) ⟨n,fp.toUInt64,[]⟩ bs.toList
    return .array [.nat s.count,.nat s.fp.toNat,.array (s.emitted.reverse.map .nat),
      .array ((FastCDC.completeCuts s).map .nat)]
  | 213,[.bytes manifest] => flagResult (CoreManifest.parse manifest).isSome
  | 214,[.nat born,.nat expires,.nat created,.nat now,.nat landings,.nat amount] =>
    some (.array [.flag (PackLifecycle.live born expires now),.flag (PackLifecycle.old created now),
      .flag (PackLifecycle.seed landings amount)])
  | 215,[.bytes key,.bytes sig] => do
    let some x := RecordCbor.decode key | return .flag false
    let some y := RecordCbor.decode sig | return .flag false
    return .flag (RecordCbor.bindsFamily x y)
  | _,_ => none

theorem typed (ok : test n = some t) (read : RecordCbor.decode raw = some x) :
    compute 203 [.nat n,.bytes raw] = some (.flag (t x)) := by
  simp [compute,ok,read]

theorem entry (read : RecordCbor.decode raw = some x) :
    compute 204 [.bytes raw] = some (optionNat (LogSchemas.inspect x)) := by
  simp [compute,read]

theorem invalid (bad : RecordCbor.decode raw = none) :
    compute 204 [.bytes raw] = some .null := by simp [compute,bad,optionNat]

theorem profile (parsed : CoreManifest.parse raw = some m) :
    compute 213 [.bytes raw] = some (.flag true) := by simp [compute,parsed,flagResult]

#print axioms typed
#print axioms entry
#print axioms invalid
#print axioms profile

end Wvn.LogOracle
