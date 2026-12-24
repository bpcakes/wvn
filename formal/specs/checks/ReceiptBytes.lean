import SignatureBinding
import ColdJob
import PackLookup
/- PS-WIRE-CHK-01,03 and PS-WIRE-LOG-04. Read the actual canonical
   RecordSettlement slot, the signed settlement and the indexed Receipt.
   Require a single origin and identical embedded and indexed bytes. -/
namespace Wvn.ReceiptBytes
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open RecordCbor (decode)

structure Slot where
  repo : String
  settlement : Digest
  origin : Data
  job : String
  runner : String
  signer : Digest
  epoch : Nat
  receipt : Digest
  target : Data
  added : List Data

def parseSlot : Data → Option Slot
  | .array [.text repo,.nat 14,.array [sid,origin,.nat 0,rid,q,.array added]] => do
    let .array [.text owner,_,.text job,_,.text runner,kid,_,.nat epoch] := origin | none
    guard (repo = owner)
    return ⟨repo,← Digest.read sid,origin,job,runner,← Digest.read kid,epoch,← Digest.read rid,q,added⟩
  | _ => none

def slot (raw : ByteArray) : Option Slot := do
  let entry ← decode raw
  guard (LogSchemas.inspect entry = some 14)
  parseSlot entry

structure Artifact where
  blob : Digest
  representation : Digest
  chunked : Bool
  size : Nat
  deriving DecidableEq

def artifact : Data × Data → Option (Option (String × Artifact))
  | (.text name,.array [.nat 0,.array [b,r,.flag c,.nat n,_,_]]) => do
    return some (name,⟨← Digest.read b,← Digest.read r,c,n⟩)
  | (.text _,.array [.nat 1,_]) => some none
  | _ => none

abbrev Upstream := String × String × Digest × Digest

def binding : Data → Option (Option Digest)
  | .null => some none
  | d@(.array [.nat alg,.bytes bs]) => do
    guard (RecordCbor.digest d)
    return some ⟨alg,bs⟩
  | _ => none

theorem upstreamFields (ok : binding value = some (some committed)) :
    value = committed.wire ∧ RecordCbor.digest value = true := by
  unfold binding at ok
  split at ok
  · cases ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨shape,rfl⟩ := ok
    exact ⟨rfl,shape⟩
  · contradiction

theorem noLiteral : binding (.array [.text repo,.text branch,rev,tree]) = none := rfl

structure Claim where
  repo : String
  signer : Digest
  checkId : String
  spec : Digest
  assurance : Nat
  platform : String
  variant : String
  root : Digest
  scope : Digest
  base : Option Digest
  strict : Bool
  generation : Nat
  env : Digest
  discovered : Nat
  members : List (String × Artifact)
  log : Option Digest
  started : Nat
  settled : Nat
  upstream : Option Digest
  deriving DecidableEq

def Claim.internal (c : Claim) := c.members.map Prod.snd

theorem named {c : Claim} (m : (path,file) ∈ c.members) : file ∈ Claim.internal c :=
  List.mem_map.mpr ⟨_,m,rfl⟩

def parse : Data → Option Claim
  | .array [.nat 1,.text repo,sig,.text name,spec,.nat level,.text platform,.text variant,
      root,scope,base,.flag strict,.nat taint,env,.nat 0,.flag true,.flag true,.nat tests,
      .map artifacts,log,.nat start,.nat finish,source] => do
    let inside ← artifacts.mapM artifact
    return ⟨repo,← Digest.read sig,name,← Digest.read spec,level,platform,variant,← Digest.read root,
      ← Digest.read scope,← SequenceWire.readDigest base,strict,taint,← Digest.read env,tests,
      inside.filterMap id,← SequenceWire.readDigest log,start,finish,← binding source⟩
  | _ => none

structure Envelope where
  body : ByteArray
  signature : Data
  value : Data

def envelope (test : SignedRecords.Test) (raw : ByteArray) : Option Envelope := do
  let wrapper ← decode raw
  guard (test wrapper)
  let .array [.bytes payload,sig] := wrapper | none
  return ⟨payload,sig,← decode payload⟩

def binds (s : Slot) (receipt : ByteArray) : Data → Bool
  | .array [.nat 1,origin,_,.array [.nat 0,r]] =>
    EntryLinks.eqBytes origin s.origin && decide (JournalCbor.encodeAt 32 r = some receipt)
  | _ => false

def read (hash : Hash) (verify : Verify) (s : Slot) (vk : Data)
    (settlement receipt : ByteArray) : Option Claim := do
  let a ← envelope SignedRecords.signedSettlement settlement
  let b ← envelope SignedRecords.signedReceipt receipt
  guard ((ColdJob.authorized hash s.origin s.target 0 a.value).isSome)
  guard (binds s receipt a.value = true)
  guard (SignatureBinding.accept hash verify SignatureBinding.settlementDomain a.body s.signer vk a.signature = true)
  guard (SignatureBinding.accept hash verify SignatureBinding.receiptDomain b.body s.signer vk b.signature = true)
  let c ← parse b.value
  guard (c.signer = s.signer ∧ c.repo = s.repo ∧ c.checkId = s.job)
  return c

variable {hash : Hash} {verify : Verify}

theorem slotInput (ok : slot bs = some s) :
    ∃ value, decode bs = some value ∧ JournalCbor.encodeAt 32 value = some bs ∧
      LogSchemas.inspect value = some 14 ∧ parseSlot value = some s := by
  simp [slot,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hit,shape,fields⟩ := ok
  exact ⟨x,hit,(RecordCbor.canonical hit).1,shape,fields⟩

theorem sameBytes (ok : binds s receipt value = true) :
    ∃ origin inputs r, value = .array [.nat 1,origin,inputs,.array [.nat 0,r]] ∧
      EntryLinks.eqBytes origin s.origin = true ∧ JournalCbor.encodeAt 32 r = some receipt := by
  unfold binds at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨_,_,_,rfl,ok⟩
  · contradiction

theorem both (ok : read hash verify s vk sa rb = some c) :
    c.signer = s.signer ∧ c.repo = s.repo ∧ c.checkId = s.job ∧
    ∃ a b, envelope SignedRecords.signedSettlement sa = some a ∧
      envelope SignedRecords.signedReceipt rb = some b ∧
      (ColdJob.authorized hash s.origin s.target 0 a.value).isSome = true ∧ binds s rb a.value = true ∧
      SignatureBinding.accept hash verify SignatureBinding.settlementDomain a.body s.signer vk a.signature = true ∧
      SignatureBinding.accept hash verify SignatureBinding.receiptDomain b.body s.signer vk b.signature = true ∧
      parse b.value = some c := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,ma,b,mb,auth,eq,va,vb,p,kid,repo,job⟩ := ok
  exact ⟨kid,repo,job,a,b,ma,mb,by cases hs : ColdJob.authorized hash s.origin s.target 0 a.value <;> simp_all,eq,va,vb,p⟩

theorem canonical (ok : envelope test raw = some x) :
    JournalCbor.encodeAt 32 (.array [.bytes x.body,x.signature]) = some raw ∧
    test (.array [.bytes x.body,x.signature]) = true ∧
    JournalCbor.encodeAt 32 x.value = some x.body := by
  simp [envelope,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨wrapper,encoded,good,shape⟩ := ok
  split at shape
  · simp [Option.bind_eq_some_iff] at shape
    obtain ⟨val,read,rfl⟩ := shape
    exact ⟨(RecordCbor.canonical encoded).1,good,(RecordCbor.canonical read).1⟩
  · contradiction

#print axioms upstreamFields
#print axioms noLiteral
#print axioms named
#print axioms slotInput
#print axioms sameBytes
#print axioms both
#print axioms canonical

end Wvn.ReceiptBytes
