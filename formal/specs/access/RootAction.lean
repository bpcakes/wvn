import SignatureBinding
import LogSchemas

/- Authentication of the embedded operator envelope at one log cut.
   Principal liveness, eligible roles and public keys are resolved from
   the same pre-entry view. PolicyOverride has its own owner quorum. -/
namespace Wvn.RootAction
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash)

structure Signer where
  name : String
  kind : Nat
  kid : Digest
  vk : Data
  active : Bool
  globalAdmin : Bool
  repoAdmin : List String
  policyOwner : List (String × String)

structure Command where
  epoch : Nat
  sponsor : String
  idem : String
  start : Nat
  expiry : Nat
  tag : Nat
  fields : Data

def wire (c : Command) := Data.array [.nat 1,.nat c.epoch,.text c.sponsor,.text c.idem,
    .nat c.start,.nat c.expiry,.array [.nat c.tag,c.fields]]

def parse : Data → Option Command
  | .array [.nat 1,.nat e,.text s,.text k,.nat b,.nat t,.array [.nat tag,f]] =>
      some ⟨e,s,k,b,t,tag,f⟩
  | _ => none

def body (bs : ByteArray) (tag : Nat) := do
  let value ← RecordCbor.decode bs
  let c ← parse value
  guard (0 < bs.size ∧ bs.size ≤ 262144 ∧ c.tag = tag ∧ LogSchemas.command tag value = true)
  return c

def self (p : Signer) (c : Command) :=
  match c.tag,c.fields with
  | 4,.array [.array [.nat k,.text who],_,_] =>
    decide (k = p.kind ∧ k ∈ [0,2,3] ∧ who = p.name)
  | _,_ => false

def localAdmin (p : Signer) (c : Command) :=
  match c.tag,c.fields with
  | 7,.array [.nat 0,.array [_,.text repo,_,.nat r]] =>
    decide (p.kind = 0 ∧ repo ∈ p.repoAdmin ∧ 2 ≤ r ∧ r ≤ 5)
  | 7,.array [.nat 1,.array [_,.text repo,_]] => decide (p.kind = 0 ∧ repo ∈ p.repoAdmin)
  | _,_ => false

def owner (p : Signer) (c : Command) :=
  match c.tag,c.fields with
  | 17,.array (.text r :: .text b :: _) => decide ((r,b) ∈ p.policyOwner)
  | _,_ => false

def authorized (p : Signer) (c : Command) :=
  if c.tag = 17 then p.kind == 0 && owner p c
  else (p.kind == 0 && p.globalAdmin) || self p c || localAdmin p c

def eligible (p : Signer) (epoch now : Nat) (c : Command) :=
  p.active && authorized p c &&
    decide (c.epoch = epoch ∧ c.sponsor = p.name ∧ c.start ≤ now ∧ now < c.expiry)

def inspect (hash : Hash) (verify : Verify) (p : Signer) (epoch now tag : Nat)
    (bytes : ByteArray) (kid : Digest) (sig : Data) : Option Command := do
  let c ← body bytes tag
  guard (kid = p.kid ∧ eligible p epoch now c = true)
  guard (SignatureBinding.accept hash verify 3 bytes kid p.vk sig)
  return c

variable {hash : Hash} {verify : Verify}

theorem roundTrip (c : Command) : parse (wire c) = some c := rfl
theorem inverse (ok : parse x = some c) : wire c = x := by
  unfold parse at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem decoded (ok : body bs t = some c) :
    JournalCbor.encodeAt 32 (wire c) = some bs ∧ LogSchemas.command t (wire c) = true ∧
    0 < bs.size ∧ bs.size ≤ 262144 ∧ c.tag = t := by
  simp [body,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,encoded,parsed,size,limit,same,typed⟩ := ok
  rw [inverse parsed]
  exact ⟨(RecordCbor.canonical encoded).1,typed,size,limit,same⟩

theorem qualified (ok : inspect hash verify p ep now tag bs kid sig = some c) :
    body bs tag = some c ∧ kid = p.kid ∧ p.active = true ∧ authorized p c = true ∧
      c.epoch = ep ∧ c.sponsor = p.name ∧ c.start ≤ now ∧ now < c.expiry ∧
      SignatureBinding.accept hash verify 3 bs kid p.vk sig = true := by
  simp [inspect,eligible,guard,Option.bind_eq_some_iff] at ok
  grind

theorem boundBytes (ok : inspect hash verify p ep now tag bs kid sig = some c) :
    JournalCbor.encodeAt 32 (wire c) = some bs ∧ c.tag = tag ∧
    ∃ i pk signature, p.vk = .array [.nat i,.bytes pk] ∧ sig = .array [.nat i,.bytes signature] ∧
      verify i pk ByteArray.empty ("wvn-op-sign-v1".toUTF8.push 0 ++ bs) signature = true := by
  obtain ⟨hit,_,_,_,_,_,_,_,signed⟩ := qualified ok
  obtain ⟨i,pk,s,msg,vk,sig',msg',valid⟩ :=
    SignatureBinding.verified (SignatureBinding.combined signed).2
  rw [SignatureBinding.command] at msg'
  cases Option.some.inj msg'
  have data := decoded hit
  exact ⟨data.1,data.2.2.2.2,i,pk,s,vk,sig',valid⟩

theorem revoked (denied : p.active = false) : inspect hash verify p ep now tag bs kid sig = none := by
  simp [inspect,eligible,denied,guard]

theorem primary (ok : inspect hash verify p ep now 7 bs kid sig = some c)
    (grant : c.fields = .array [.nat 2,.array [.text repo,.text branch]]) :
    p.active = true ∧ p.kind = 0 ∧ p.globalAdmin = true := by
  obtain ⟨hit,_,live,auth,_⟩ := qualified ok
  have tag := (decoded hit).2.2.2.2
  simp [authorized,self,localAdmin,tag,grant] at auth
  exact ⟨live,auth⟩

theorem closed (ok : inspect hash verify p ep now tag bs kid sig = some c)
    (strict : tag ≠ 4 ∧ tag ≠ 7 ∧ tag ≠ 17) : p.globalAdmin = true := by
  obtain ⟨h,_,_,auth,_⟩ := qualified ok
  have eq := (decoded h).2.2.2.2
  simp only [authorized,self,localAdmin,eq,if_neg strict.2.2] at auth
  split at auth <;> try contradiction
  all_goals split at auth <;> simp_all

theorem selfBound (ok : self p c = true) :
    c.tag = 4 ∧ p.kind ∈ [0,2,3] ∧
    ∃ add remove, c.fields = .array [.array [.nat p.kind,.text p.name],add,remove] := by
  unfold self at ok
  split at ok
  · simp only [decide_eq_true_eq] at ok
    grind
  · contradiction

theorem noIssuerSelf (issuer : p.kind = 1) : self p c = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have good := (selfBound h).2.1
  simp [issuer] at good

#print axioms roundTrip
#print axioms inverse
#print axioms decoded
#print axioms qualified
#print axioms boundBytes
#print axioms revoked
#print axioms primary
#print axioms closed
#print axioms selfBound
#print axioms noIssuerSelf

end Wvn.RootAction
