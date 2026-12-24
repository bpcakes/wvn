import RootAction
import LookupOracle
/- Only the primitive result is supplied. Lean reconstructs both
   preimages and checks domain, key ownership, payload, signer family
   and command authority where applicable. -/
namespace Wvn.EvidenceOracle
open OracleArgs OracleCbor
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open SignatureBinding (Verify)

structure SignatureUse where
  alg : Nat
  publicKey : ByteArray
  context : ByteArray
  message : ByteArray
  signature : ByteArray
  accepted : Bool

def verify (u : SignatureUse) : Verify := fun a k ctx m sig =>
  u.accepted && decide (u.alg = a ∧ u.publicKey = k ∧ u.context = ctx ∧ u.message = m ∧ u.signature = sig)

def useRecord : Value → Option SignatureUse
  | .array [.nat i,.bytes pk,.bytes ctx,.bytes msg,.bytes sig,.flag ok] =>
    some ⟨i,pk,ctx,msg,sig,ok⟩
  | _ => none

def resolve (v : Value) := do RecordCbor.decode (← bytes v)
def text (v : Value) := do WireCbor.utf8 (← bytes v)
def scope : Value → Option (String × String)
  | .array [r,b] => do return (← text r,← text b)
  | _ => none

def signer (vk : Data) : Value → Option RootAction.Signer
  | .array [s,d,.flag live,.flag global,localRepos,owners,.nat kind] => do
    return ⟨← text s,kind,← LookupOracle.target d,vk,live,global,
      ← vector text localRepos,← vector scope owners⟩
  | _ => none

structure Request where
  kid : Digest
  vk : Data
  sig : Data
  body : ByteArray
  primitive : MixedOracle.Observation
  call : SignatureUse

def request : Value → Option Request
  | .array [kid,vk,sig,.bytes body,primitive,call] => do
    return ⟨← LookupOracle.target kid,← resolve vk,← resolve sig,body,
      ← MixedOracle.observation primitive,← useRecord call⟩
  | _ => none

def test (index : Nat) (r : Request) :=
  SignatureBinding.accept (MixedOracle.primitive [r.primitive]) (verify r.call) index r.body r.kid r.vk r.sig

def permitted (r : Request) (p : RootAction.Signer) (ep now tag : Nat) :=
  RootAction.inspect (MixedOracle.primitive [r.primitive]) (verify r.call)
    p ep now tag r.body r.kid r.sig

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 237,[.nat index,v] =>
    some (.flag ((request v).any (test index)))
  | 238,[v,s,.nat ep,.nat now,.nat tag] =>
    let ok := (request v).any fun r =>
      (signer r.vk s).any fun p => (permitted r p ep now tag).isSome
    some (.flag ok)
  | _,_ => none

theorem single (yes : verify u a k ctx msg sig = true) :
    u.accepted = true ∧ u.alg = a ∧ u.publicKey = k ∧ u.context = ctx ∧
      u.message = msg ∧ u.signature = sig :=
  ⟨(Bool.and_eq_true_iff.mp yes).1,of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2⟩

theorem useExact (ok : test n r = true) :
    r.call.accepted = true ∧ r.call.context = ByteArray.empty ∧
    SignatureBinding.input n r.body = some r.call.message ∧
    r.vk = .array [.nat r.call.alg,.bytes r.call.publicKey] ∧
    r.sig = .array [.nat r.call.alg,.bytes r.call.signature] := by
  obtain ⟨_,_,_,_,a,b,msg,used⟩ := SignatureBinding.verified (SignatureBinding.combined ok).2
  obtain ⟨verified,alg,pk,context,exactMessage,sig⟩ := single used
  rw [alg,pk,exactMessage,sig]
  exact ⟨verified,context,msg,a,b⟩

theorem keyExact (ok : test n r = true) :
    ∃ bytes, JournalCbor.encodeAt 32 r.vk = some bytes ∧
      r.primitive = (r.kid.alg,"wvn-pubkey-v1".toUTF8.push 0 ++ bytes,r.kid.bytes) := by
  obtain ⟨_,_,bs,enc,observed⟩ := SignatureBinding.keyId (SignatureBinding.combined ok).1
  exact ⟨bs,enc,(List.mem_singleton.mp (MixedOracle.exactInput observed)).symm⟩

theorem commandUse (ok : permitted r p ep now tag = some c) :
    p.active = true ∧ r.kid = p.kid ∧ c.epoch = ep ∧ c.start ≤ now ∧ now < c.expiry ∧
      r.call.message = "wvn-op-sign-v1".toUTF8.push 0 ++ r.body := by
  obtain ⟨_,same,live,_,epoch,_,valid,expiry,_⟩ := RootAction.qualified ok
  obtain ⟨_,_,_,_,_,_,_,used⟩ := RootAction.boundBytes ok
  exact ⟨live,same,epoch,valid,expiry,(single used).2.2.2.2.1⟩

#print axioms single
#print axioms useExact
#print axioms keyExact
#print axioms commandUse

end Wvn.EvidenceOracle
