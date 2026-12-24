import RegressionWire
import RpcWire
import RecoverWire
import OracleArgs
/- sharded WIRE-CHK-01..04, sharded WIRE-POL-01..02 and sharded WIRE-REL-01..02. Digital signatures are explicit
   external results. Structural, semantic and temporal tests stay distinct. -/
namespace Wvn.DeliveryArgs
open OracleCbor WireCbor

def validator : Nat → Option (Data → Bool)
  | 0 => some CheckWire.manifest
  | 1 => some CheckWire.spec
  | 2 => some CheckWire.environment
  | 3 => some ReceiptWire.artifact
  | 4 => some (fun x => (PolicyWire.entry x).isSome)
  | 5 => some PolicyWire.approval
  | 6 => some PolicyWire.graph
  | 7 => some PolicyWire.stateKey
  | 8 => some OperatorWire.waiver
  | 9 => some JobEntryWire.bundle
  | 10 => some RpcWire.lease
  | 11 => some (WireFields.opt RpcWire.bundle)
  | 12 => some RpcWire.heartbeat
  | 13 => some RpcWire.continueLease
  | 14 => some RpcWire.recover
  | 15 => some RpcWire.settled
  | 16 => some RpcWire.submit
  | 17 => some RpcWire.submitted
  | 18 => some RpcWire.reservation
  | 19 => some RpcWire.install
  | 20 => some RpcWire.allocation
  | 21 => some RpcWire.reply
  | _ => none

def check (tag : Nat) (raw : ByteArray) : Option Bool := do
  let f ← validator tag
  return (ProtocolCbor.read raw).any f

theorem recognized (ok : check tag raw = some true) :
    ∃ f x, validator tag = some f ∧ ProtocolCbor.Canonical raw x ∧ f x = true := by
  simp [check,Option.bind_eq_some_iff] at ok
  obtain ⟨f,rule,valid⟩ := ok
  cases h : ProtocolCbor.read raw with
  | none => simp [h] at valid
  | some d => exact ⟨f,d,rule,ProtocolCbor.exact.mp h,by simpa [h] using valid⟩

def policy (raw : ByteArray) : Value :=
  match (ProtocolCbor.read raw).map PolicyWire.config with
  | some .complete => .bytes (preimage .policy raw)
  | some .unassigned => .flag false
  | _ => .null

def origin (raw : ByteArray) : Option WireSettlement.Origin :=
  (ProtocolCbor.read raw).bind WireSettlement.origin

def verify (outside inside : Bool) : WireSettlement.Verify := fun _ msg _ =>
  if msg.extract 0 15 = preimage .receipt ByteArray.empty then inside else outside

def settle (raw : ByteArray) (outside inside : Bool) : Value :=
  match ReceiptWire.settle (verify outside inside) raw with
  | some (o,a) => .array [.nat o.attempt,.nat a.kind]
  | none => .null

def recover (raw expected : ByteArray) (verified : Bool) : Value :=
  let read := (origin expected).bind fun o => RecoverWire.read (fun _ _ _ => verified) o raw
  match read with
  | none => .null
  | some state =>
    let tag := match state with
      | .running => 0
      | .never => 1
      | .settled .. => 2
    .array [.nat tag,.flag (RecoverWire.stopped state)]

def command (raw root : ByteArray) (g now : Nat) (direct : Bool)
    (hash frame : ByteArray) : Value :=
  let op := OperatorWire.authenticate (fun _ _ _ => direct)
    (fun s => if s.toUTF8 = root then some (ByteArray.mk (Array.replicate 32 0)) else none) g now raw
  match op with
  | none => .null
  | some (c,msg) =>
    .array [.bytes msg,((OperatorWire.matched c hash frame).map Value.flag).getD .null]

def report (limit : Nat) (raw : ByteArray) (enabled : Bool) (owner : ByteArray) : Value :=
  match (ProtocolCbor.read raw).bind (RegressionWire.parse limit) with
  | none => .null
  | some s =>
    let e := RegressionWire.event (fun _ => WireCbor.utf8 owner) s enabled
    .array [.nat s.phase, ((e.bind (encodeAt 16)).map Value.bytes).getD .null]

def completion (job value : ByteArray) (before after : Nat) :=
  (origin job).any fun o =>
    (ProtocolCbor.read value).any (JobEntryWire.closes o before after)

theorem later (ok : completion job raw before after = true) : before < after := by
  cases h : origin job with
  | none => simp [completion,h] at ok
  | some o =>
    cases doc : ProtocolCbor.read raw with
    | none => simp [completion,doc] at ok
    | some row =>
      simp [completion,h,doc] at ok
      fun_cases JobEntryWire.closes o before after row
      · exact (JobEntryWire.exactOrigin ok).1
      · simp_all [JobEntryWire.closes]

#print axioms recognized
#print axioms later
end Wvn.DeliveryArgs
