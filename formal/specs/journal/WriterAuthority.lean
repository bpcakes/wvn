import SignatureBinding
import CheckedFrame

/- PS-WIRE-JF-01 and PS-WIRE-LOG-01. The resolver is the authenticated
   view immediately before admission. Only the anchored genesis frame
   may supply a verifying key directly. Rekeying in this frame affects
   only subsequent lookups. -/
namespace Wvn.WriterAuthority
open CheckedFrame SequenceWire
open WireCbor (Data)
open SignatureBinding (Verify)
open EntryMerkle (Hash)

abbrev Keys := String → Digest → Option Data
structure Pre where
  node : Option String
  active : Keys
  anchor : Digest

def fresh (v : Verified) (kid : Digest) : Option Data :=
  match v.data.entries with
  | [.array [.null,.nat 0,.array [_,_,_,_,_,_,_,.text n,k,vk]]] =>
    if decide (n = v.fields.writer ∧ Digest.read k = some kid) then some vk else none
  | _ => none

def takeover (v : Verified) :=
  match v.data.entries with
  | [.array [.null,.nat 1,.array [.nat e,.text n,_]]] =>
    decide (v.fields.writer = n ∧ v.fields.epoch = e)
  | _ => false

def resolve (s : Pre) (v : Verified) (kid : Digest) : Option Data :=
  if v.fields.ordinal = 0 then
    if v.id = s.anchor ∧ v.fields.epoch = 1 ∧ s.node = none then fresh v kid else none
  else if (if v.data.tags = [1] then takeover v else decide (s.node = some v.fields.writer)) then
    s.active v.fields.writer kid
  else none

def authenticated (hash : Hash) (verify : Verify) (s : Pre) (v : Verified) := do
  let kid ← Digest.read v.data.kid
  let vk ← resolve s v kid
  guard (SignatureBinding.accept hash verify 14 v.data.bytes kid vk v.data.sig)
  return kid

def step (hash : Hash) (verify : Verify) (s : Pre) (cursor : LogOrder.Cursor)
    (src : Source) : Option (Verified × LogOrder.Cursor) := do
  let v ← read hash src
  let next ← LogOrder.step cursor v.order
  let _ ← authenticated hash verify s v
  return (v,next)

variable {hash : Hash} {verify : Verify}

theorem verified (ok : authenticated hash verify s v = some k) :
    Digest.read v.data.kid = some k ∧ ∃ vk, resolve s v k = some vk ∧
      SignatureBinding.key hash k vk = true ∧
      ∃ i pk sig, vk = .array [.nat i,.bytes pk] ∧ v.data.sig = .array [.nat i,.bytes sig] ∧
        verify i pk ByteArray.empty ("wvn-jframe-sig-v1".toUTF8.push 0 ++ v.data.bytes) sig = true := by
  simp [authenticated,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,hk,vk,hv,h,rfl⟩ := ok
  obtain ⟨key,signed⟩ := SignatureBinding.combined h
  obtain ⟨i,pk,sig,msg,a,b,inp,yes⟩ := SignatureBinding.verified signed
  rw [SignatureBinding.writer] at inp
  cases Option.some.inj inp
  exact ⟨hk,vk,hv,key,i,pk,sig,a,b,yes⟩

theorem genesis (ok : resolve s v k = some vk) (zero : v.fields.ordinal = 0) :
    v.id = s.anchor ∧ v.fields.epoch = 1 ∧ s.node = none ∧
    ∃ a b c d e f g key, Digest.read key = some k ∧
    v.data.entries = [.array [.null,.nat 0,
      .array [a,b,c,d,e,f,g,.text v.fields.writer,key,vk]]] := by
  simp [resolve,zero] at ok
  obtain ⟨⟨a,b,c⟩,h⟩ := ok
  refine ⟨a,b,c,?_⟩
  unfold fresh at h
  split at h
  · simp at h
    obtain ⟨⟨rfl,d⟩,rfl⟩ := h
    grind
  · contradiction

theorem prefixKey (ok : resolve s v k = some vk) (pos : v.fields.ordinal ≠ 0) :
    s.active v.fields.writer k = some vk ∧
    (v.data.tags = [1] → takeover v = true) ∧
    (v.data.tags ≠ [1] → s.node = some v.fields.writer) := by
  by_cases h : v.data.tags = [1] <;> simp [resolve,pos,h] at ok ⊢ <;> exact ok.symm

theorem ordered (ok : step hash verify s cursor src = some (v,next)) :
    read hash src = some v ∧ LogOrder.step cursor v.order = some next ∧
    JournalCbor.encodeAt 32 v.data.head = some v.data.bytes ∧
    ∃ k, authenticated hash verify s v = some k := by
  simp only [step,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,h,_,hs,k,ha,eq⟩ := ok
  cases Option.some.inj eq
  exact ⟨h,hs,(LogSchemas.exactHeader (checked h).1).1,k,ha⟩

#print axioms verified
#print axioms genesis
#print axioms prefixKey
#print axioms ordered

end Wvn.WriterAuthority
