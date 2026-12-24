import EntryMerkle
/- PS-CORE-02 and PS-WIRE-TOK-02. The cryptographic primitives are
   external, with an explicit empty context. Enrolled key resolution and
   the authenticated prefix decide which VerifyingKey is eligible. -/
namespace Wvn.SignatureBinding
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)
open RecordCbor (names decode)

abbrev Verify := Nat → ByteArray → ByteArray → ByteArray → ByteArray → Bool

-- The job commitment is a digest preimage. Only the four signed
-- records below have corresponding signature domains.
def receiptDomain := 30
def settlementDomain := 31
def recoveryDomain := 32
def bundleDomain := 36
def allowed := [1,3,4,5,6,14,receiptDomain,settlementDomain,recoveryDomain,bundleDomain]

def input (index : Nat) (body : ByteArray) : Option ByteArray := do
  guard (index ∈ allowed)
  let name ← names[index]?
  return name.toUTF8.push 0 ++ body

def signed (verify : Verify) (index : Nat) (body : ByteArray) (vk sig : Data) : Bool :=
  match vk,sig with
  | .array [.nat i,.bytes pk],.array [.nat _,.bytes signature] =>
    RecordCbor.bindsFamily vk sig && (input index body).any fun msg =>
      verify i pk ByteArray.empty msg signature
  | _,_ => false

def key (hash : Hash) (kid : Digest) (vk : Data) : Bool :=
  RecordCbor.verifyingKey vk && (JournalCbor.encodeAt 32 vk).any (fun bytes =>
    decide (evaluate hash kid.alg ("wvn-pubkey-v1".toUTF8.push 0 ++ bytes) = some kid))

def accept (hash : Hash) (verify : Verify) (index : Nat) (body : ByteArray)
    (kid : Digest) (vk sig : Data) := key hash kid vk && signed verify index body vk sig

variable {hash : Hash} {verify : Verify}

theorem keyId (ok : key hash kid vk = true) :
    RecordCbor.verifyingKey vk = true ∧ RecordCbor.digest kid.wire = true ∧
    ∃ bytes, JournalCbor.encodeAt 32 vk = some bytes ∧
      hash kid.alg ("wvn-pubkey-v1".toUTF8.push 0 ++ bytes) = some kid.bytes := by
  simp only [key,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨shape,bytes,enc,h⟩ := ok
  have observed := EntryMerkle.observed h
  exact ⟨shape,observed.2.2,bytes,enc,observed.2.1⟩

theorem domain (ok : input index body = some msg) :
    index ∈ allowed ∧ ∃ x, names[index]? = some x ∧ msg = x.toUTF8.push 0 ++ body := by
  simp [input,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,x,p,rfl⟩ := ok
  exact ⟨a,x,p,rfl⟩

theorem noMismatch (ok : signed verify tag body (.array [.nat i,.bytes pk]) (.array [.nat j,.bytes sig]) = true) :
    i = j ∧ ((i = 1 ∧ pk.size = 2592 ∧ sig.size = 4627) ∨
      (i = 2 ∧ pk.size = 64 ∧ sig.size = 29792)) := by
  exact RecordCbor.family.mp (Bool.and_eq_true_iff.mp ok).1

theorem verified (ok : signed verify tag body vk sig = true) :
    ∃ i pk signature msg, vk = .array [.nat i,.bytes pk] ∧ sig = .array [.nat i,.bytes signature] ∧
      input tag body = some msg ∧ verify i pk ByteArray.empty msg signature = true := by
  unfold signed at ok
  split at ok
  · rename_i i pk j s
    simp only [Bool.and_eq_true,RecordCbor.family,Option.any_eq_true] at ok
    obtain ⟨⟨rfl,_⟩,msg,read,h⟩ := ok
    exact ⟨i,pk,s,msg,rfl,rfl,read,h⟩
  · contradiction

theorem combined (ok : accept hash verify index bytes kid vk sig = true) :
    key hash kid vk = true ∧ signed verify index bytes vk sig = true := Bool.and_eq_true_iff.mp ok

theorem command (bs : ByteArray) :
    input 3 bs = some ("wvn-op-sign-v1".toUTF8.push 0 ++ bs) := by rfl

theorem approval (bs : ByteArray) :
    input 4 bs = some ("wvn-approval-v1".toUTF8.push 0 ++ bs) := by rfl

theorem writer (bs : ByteArray) :
    input 14 bs = some ("wvn-jframe-sig-v1".toUTF8.push 0 ++ bs) := by rfl

theorem caller (bs : ByteArray) :
    input 5 bs = some ("wvn-caller-auth-v1".toUTF8.push 0 ++ bs) := by rfl

theorem moduleAuth (bs : ByteArray) :
    input 6 bs = some ("wvn-mod-auth-v1".toUTF8.push 0 ++ bs) := by rfl

theorem signedRecords (bs : ByteArray) :
    input receiptDomain bs = some ("wvn-receipt-v1".toUTF8.push 0 ++ bs) ∧
    input settlementDomain bs = some ("wvn-settlement-v1".toUTF8.push 0 ++ bs) ∧
    input recoveryDomain bs = some ("wvn-recover-job-v1".toUTF8.push 0 ++ bs) ∧
    input bundleDomain bs = some ("wvn-bundle-v1".toUTF8.push 0 ++ bs) ∧
    input 28 bs = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem excludesDigests (bs : ByteArray) :
    input 9 bs = none ∧ input 10 bs = none ∧ input 11 bs = none := ⟨rfl,rfl,rfl⟩

#print axioms keyId
#print axioms domain
#print axioms noMismatch
#print axioms verified
#print axioms combined
#print axioms command
#print axioms approval
#print axioms writer
#print axioms caller
#print axioms moduleAuth
#print axioms signedRecords
#print axioms excludesDigests

end Wvn.SignatureBinding
