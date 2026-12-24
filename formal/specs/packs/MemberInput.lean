import CompanionRecords
import EntryMerkle
import CoreManifest

/- PS-WIRE-PACK-01..03. The worked vectors index 8 and 9 by the
   signed payload, 3 to 5 by raw bytes and 10 to 16 separately.
   Signature verification and authority are independent checks. -/
namespace Wvn.MemberInput
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)

def message (domain : String) (payload : ByteArray) :=
  domain.toUTF8.push 0 ++ payload

def encoded (domain : String) (test : SignedRecords.Test) (raw : ByteArray) : Option ByteArray := do
  let value ← RecordCbor.decode raw
  guard (test value)
  return message domain raw

def signed (domain : String) (test : SignedRecords.Test) (raw : ByteArray) : Option ByteArray := do
  let value ← RecordCbor.decode raw
  guard (test value)
  let .array [.bytes payload,_] := value | none
  return message domain payload

def page (hash : Hash) (pair : Data × Data) :=
  (do
    let d ← Digest.read pair.1
    let raw ← JournalCbor.encodeAt 32 pair.2
    let actual ← evaluate hash d.alg (message "wvn-scope-page-v1" raw)
    return decide (d = actual) : Option Bool).any id

def preimage (_hash : Hash) (kind : Nat) (raw : ByteArray) : Option ByteArray :=
  match kind with
  | 1 => encoded "wvn-tree-v1" CoreTree.tree raw
  | 2 => if (CoreManifest.parse raw).isSome then some (message "wvn-chunk-manifest-v1" raw) else none
  | 3|4|5 => some raw
  | 6 => encoded "wvn-rev-v1" CoreRevision.revision raw
  | 7 => encoded "wvn-intent-v1" SignedRecords.intent raw
  | 8 => signed "wvn-settlement-v1" SignedRecords.signedSettlement raw
  | 9 => signed "wvn-receipt-v1" SignedRecords.signedReceipt raw
  | 10 => encoded "wvn-scope-v1" CoreRevision.manifest raw
  | 11 => encoded "wvn-check-spec-v1" SignedRecords.spec raw
  | 12 => encoded "wvn-env-fp-v1" SignedRecords.environment raw
  | 13 => encoded "wvn-policy-v1" CompanionRecords.policy raw
  | 14 => encoded "wvn-scope-page-v1" CoreRevision.page raw
  | 15 => encoded "wvn-fc-page-v1" CoreRevision.fileChangePage raw
  | 16 => some (message "wvn-widx-v1" raw)
  | _ => none

def identify (hash : Hash) (alg kind : Nat) (raw : ByteArray) :=
  (preimage hash kind raw).bind (evaluate hash alg)

variable {hash : Hash}

theorem exactInput (ok : identify hash alg k raw = some d) :
    d.alg = alg ∧ RecordCbor.digest d.wire = true ∧
      ∃ msg, preimage hash k raw = some msg ∧ hash alg msg = some d.bytes := by
  obtain ⟨msg,input,test⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨kind,h,valid⟩ := EntryMerkle.observed test
  exact ⟨kind,valid,msg,input,h⟩

theorem retiredInput (ok : identify hash alg 16 raw = some target) :
    hash alg (message "wvn-widx-v1" raw) = some target.bytes := by
  obtain ⟨_,_,msg,h,a⟩ := exactInput ok
  cases Option.some.inj h
  exact a

theorem standalone (ok : encoded domain test raw = some msg) :
    msg = message domain raw ∧ ∃ x, RecordCbor.decode raw = some x ∧
      JournalCbor.encodeAt 32 x = some raw ∧ test x = true := by
  simp [encoded,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,h,t,rfl⟩ := ok
  exact ⟨rfl,x,h,(RecordCbor.canonical h).1,t⟩

theorem pageContents (ok : identify hash alg 14 raw = some target) :
    (∃ x, RecordCbor.decode raw = some x ∧ JournalCbor.encodeAt 32 x = some raw ∧
      CoreRevision.page x = true) ∧ hash alg (message "wvn-scope-page-v1" raw) = some target.bytes := by
  obtain ⟨_,_,msg,h,a⟩ := exactInput ok
  obtain ⟨rfl,b⟩ := standalone (domain := "wvn-scope-page-v1") (test := CoreRevision.page) (raw := raw) h
  exact ⟨b,a⟩

theorem changeContents (ok : identify hash alg 15 raw = some target) :
    (∃ x, RecordCbor.decode raw = some x ∧ JournalCbor.encodeAt 32 x = some raw ∧
      CoreRevision.fileChangePage x = true) ∧ hash alg (message "wvn-fc-page-v1" raw) = some target.bytes := by
  obtain ⟨_,_,msg,h,a⟩ := exactInput ok
  obtain ⟨rfl,b⟩ := standalone (domain := "wvn-fc-page-v1") (test := CoreRevision.fileChangePage) (raw := raw) h
  exact ⟨b,a⟩

theorem dataRaw (ok : identify hash alg k raw = some d) (data : k = 3 ∨ k = 4 ∨ k = 5) :
    hash alg raw = some d.bytes := by
  obtain ⟨_,_,msg,input,found⟩ := exactInput ok
  rcases data with rfl | rfl | rfl <;> cases Option.some.inj input <;> exact found

theorem signedPayload (ok : signed domain test raw = some msg) :
    ∃ payload sig, RecordCbor.decode raw = some (.array [.bytes payload,sig]) ∧
      test (.array [.bytes payload,sig]) = true ∧ msg = message domain payload := by
  simp only [signed,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨v,h,_,good,out⟩ := ok
  have shape : test v = true := by split at good <;> first | assumption | contradiction
  split at out
  · exact ⟨_,_,h,shape,(Option.some.inj out).symm⟩
  · contradiction

theorem pageInput (ok : page hash (target,p) = true) :
    ∃ d raw, Digest.read target = some d ∧ JournalCbor.encodeAt 32 p = some raw ∧
      hash d.alg (message "wvn-scope-page-v1" raw) = some d.bytes := by
  simp [page,Option.any_eq_true,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,raw,encoded,check⟩ := ok
  exact ⟨d,raw,h,encoded,(EntryMerkle.observed check).2.1⟩

theorem manifestInput (ok : identify hash alg 2 raw = some target) :
    ∃ m, CoreManifest.parse raw = some m ∧ CoreManifest.valid m = true ∧
      hash alg (message "wvn-chunk-manifest-v1" raw) = some target.bytes := by
  obtain ⟨_,_,msg,x,y⟩ := exactInput ok
  simp only [preimage] at x
  cases h : CoreManifest.parse raw with
  | none => simp [h] at x
  | some m =>
    simp [h] at x
    subst msg
    exact ⟨m,rfl,(CoreManifest.exactInput.mp h).2,y⟩

#print axioms exactInput
#print axioms retiredInput
#print axioms standalone
#print axioms pageContents
#print axioms changeContents
#print axioms dataRaw
#print axioms signedPayload
#print axioms pageInput
#print axioms manifestInput

end Wvn.MemberInput
