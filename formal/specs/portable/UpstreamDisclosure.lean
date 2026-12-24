import ConsumerCheck
import MemberScope

/- PS-WIRE-CHK-01, PS-WIRE-LOG-04, PS-WIRE-REL-01. Extract only the optional Digest
   from each downstream carrier. Its opening belongs to a full view. -/
namespace Wvn.UpstreamDisclosure
open ReceiptBytes (envelope parse binding)
open WireCbor (Data)
open SequenceWire (Digest)
open EvidenceClosure (opened)

def source : Data → Option (Option Digest)
  | .array fields => fields.getLast?.bind binding
  | _ => none

def extract (role : Nat) (bs : ByteArray) : Option (Option Digest) := do
  match role with
  | 9 => source (← envelope SignedRecords.signedReceipt bs).value
  | 8 =>
    let .array [_,_,lease,_] := (← envelope SignedRecords.signedSettlement bs).value | none
    source lease
  | 13 =>
    let entry ← RecordCbor.decode bs
    guard (LogSchemas.inspect entry = some 13)
    let .array [_,_,.array [_,lease]] := entry | none
    source lease
  | _ => none

theorem opaqueField (hit : source d = some (some committed)) :
    ∃ fields, d = .array fields ∧ fields.getLast? = some committed.wire ∧
      RecordCbor.digest committed.wire = true := by
  cases d <;> try contradiction
  obtain ⟨last,m,eq⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rfl,shape⟩ := ReceiptBytes.upstreamFields eq
  exact ⟨_,rfl,m,shape⟩

theorem noPlaintext (last : xs.getLast? = some (.array [.text r,.text b,v,t])) :
    source (.array xs) = none := by simp [source,last,ReceiptBytes.noLiteral]

theorem clear (ok : parse d = some c) : source d = some c.upstream := by
  unfold parse at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
    rcases ok with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,up,rfl⟩
    simpa [source] using up
  · contradiction

theorem retained (ok : ConsumerCheck.verifyAt r v h q cut x ws = some (s,c)) :
    ∃ bytes committed, UpstreamCommit.calculate r.hash h q.downstream.1 q.source = some committed ∧
      opened r s.receipt 9 = some bytes ∧ extract 9 bytes = some (some committed) := by
  obtain ⟨_,_,_,evidence,_⟩ := ConsumerCheck.sameRow ok
  obtain ⟨_,_,_,_,_,_,_,bs,_,read,_,live⟩ := ReceiptCut.verified evidence
  obtain ⟨_,_,_,_,env,_,wire,_,_,_,_,parsed⟩ := ReceiptBytes.both read
  obtain ⟨_,input,up⟩ := (ConsumerCheck.bothEndpoints ok).2.2.2.1
  refine ⟨bs,_,input,(ReceiptCut.threeRoles live).2.1,?_⟩
  simp [extract,wire,clear parsed,up]

#print axioms opaqueField
#print axioms noPlaintext
#print axioms clear
#print axioms retained

end Wvn.UpstreamDisclosure
