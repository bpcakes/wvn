import BonsaiTree
import DerivedWire
import ProjectionWire
import ReadWire
import OracleArgs
/- sharded WIRE-PACK-03 through sharded WIRE-DER-01. Unassigned tags
   return null. All defined records check canonical CBOR before use. -/
namespace Wvn.ProjectionArgs
open OracleCbor OracleArgs

def read (check : WireCbor.Data → Bool) (raw : ByteArray) :=
  (ProtocolCbor.read raw).any check

def record (n : Nat) (raw : ByteArray) : Value :=
  match n with
  | 0 => .flag (ChunkWire.parse raw).isSome
  | 1 => .flag (read (TreeWire.valid true) raw)
  | 2 => .flag (read (TreeWire.valid false) raw)
  | 3 => .flag (read TreeWire.term raw)
  | 4 => .flag (read RevisionWire.change raw)
  | 5 => .flag (read RevisionWire.edits raw)
  | 6 => .flag (read RevisionWire.header raw)
  | 7 => .flag (read RevisionWire.provenance raw)
  | 8 => .flag (ReadWire.body raw).isSome
  | 9 => .flag (read ProjectionWire.skeleton raw)
  | 10 => .flag (read ProjectionWire.singleValueControl raw)
  | n+11 => match DerivedWire.payload n with
    | none => .null
    | some f => .flag (read f raw)

theorem canonical (ok : read f raw = true) :
    ∃ x, ProtocolCbor.Canonical raw x ∧ f x = true := by
  unfold read at ok
  cases h : ProtocolCbor.read raw with
  | none => simp [h] at ok
  | some x => exact ⟨x,ProtocolCbor.exact.mp h,by simpa [h] using ok⟩

theorem unspecified (raw : ByteArray) : record 16 raw = .null ∧ record 17 raw = .null :=
  ⟨rfl,rfl⟩

def useAt : Value → Option ReadWire.Use
  | .array [.bytes token,.nat expires,.bytes repo,.bytes root,.bytes path,.bytes b,.nat now,
            .flag pub,.flag readable,hit] => do
    let found ← match hit with
      | .bytes id => some (some id)
      | .null => some none
      | _ => none
    guard (WireFields.bounded now = true)
    return ⟨token,expires,← WireCbor.utf8 repo,root,← WireCbor.utf8 path,b,now,pub,readable,found⟩
  | _ => none

def redeem (token ticket : ByteArray) (useValue : Value)
    (tokenOK ticketOK active liveIssuer knownActor : Bool) (kind : Nat) : Option Value := do
  let u ← useAt useValue
  guard (kind ≤ 2)
  let s : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => knownActor,fun _ => liveIssuer,fun _ => active⟩
  let verify : TokenWire.Verify := fun _ msg _ =>
    match TokenWire.decodeToken token,ReadWire.signed ticket with
    | some (_,payload,_),some (_,body,_) =>
      (tokenOK && decide (msg = WireCbor.preimage .capability payload)) ||
      (ticketOK && decide (msg = WireCbor.preimage .blobTicket body))
    | _,_ => false
  return .flag (ReadWire.redeem verify s u token ticket)

def pathAt (x : Value) : Option BonsaiWire.Path := do
  RepoPath.normalized (← bytes x)

def publication (before delta : ByteArray)
    (read write ancestors : Value) (resolved supply sources : List Value)
    (allowModules : Bool) (hashes : Value) : Option Value := do
  let reads ← vector pathAt read
  let writes ← vector pathAt write
  let old ← vector bytes ancestors
  let rows ← resolved.mapM fun pair => do
    let .array [.bytes id,path] := pair | none
    return (id,← pathAt path)
  let fresh ← supply.mapM fun row => do
    let .array [.bytes id,.flag sameRepo,.flag data,.flag pending,.flag verified] := row | none
    return (id,sameRepo && data && pending && verified)
  let seen ← sources.mapM fun row => do
    let .array [.bytes id,.flag sameRepo,.flag published,path] := row | none
    return (id,sameRepo && published && reads.contains (← pathAt path))
  let s : BonsaiWire.Live := ⟨reads.contains,writes.contains,old.contains,
    fun id p => rows.contains (id,p),
    fun id => fresh.contains (id,true),fun id => seen.contains (id,true),allowModules⟩
  let accepted := BonsaiWire.publish s before delta
  if let .null := hashes then return .flag accepted.isSome
  let known ← vector (fun pair => do
    let .array [.bytes raw,.bytes result] := pair | none
    return (WireCbor.preimage .tree raw,result)) hashes
  let digest := fun input => (known.find? fun p => decide (p.1 = input)).map Prod.snd
  match accepted.bind (BonsaiTree.tree digest) with
  | none => return .null
  | some t => return .array [.bytes t.id,.bytes t.raw,.flag t.conflict,.flag t.submodule]

#print axioms canonical
#print axioms unspecified
end Wvn.ProjectionArgs
