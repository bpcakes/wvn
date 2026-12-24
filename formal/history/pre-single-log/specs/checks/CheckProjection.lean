import PolicyWire
import CheckDecision
import RetractEpoch
import WireAtoms
/- RFC §6.3, sharded WIRE-CHK-01..02 and sharded MUT-CHK-02. Build one decision
   snapshot from typed bytes. The cut carries enrolled and denied signer
   sets for exactly this Repository, platform and assurance. The caller
   first identifies the scope, the eligible signers and live qualification.
   Reject disagreement between the two min_discovered_tests fields. -/
namespace Wvn.CheckProjection
open WireCbor WireAtoms CheckDecision

abbrev Digest := ByteArray → ByteArray

def definition (digest : Digest) (repo : String) (narrow : Bool)
    (spec policy : ByteArray) : Option Policy := do
  let item ← PolicyWire.entry (← ProtocolCbor.read policy)
  let config ← ProtocolCbor.read spec
  guard (CheckWire.spec config && WireFields.identifier true repo)
  let .array [_,.text check,_,.flag strict,.flag diff,_,_,_,_,minTests,_] := config | none
  let minN ← WireSettlement.optional PolicyWire.integer minTests
  guard (item.spec = digest (preimage .checkSpec spec) ∧ minN = item.minimum)
  return ⟨⟨name repo,name check,octets item.spec,name item.platform,item.tier == 1⟩,
    strict,narrow,diff,item.minimum,item.age,item.variants.map octets,item.envs.map octets⟩

theorem policyBound (ok : definition d repo narrow spec body = some p) :
    p.key.repo = name repo ∧ p.key.spec = octets (d (preimage .checkSpec spec)) ∧
    ∃ cfg doc item, ProtocolCbor.Canonical spec cfg ∧ CheckWire.spec cfg = true ∧
      ProtocolCbor.Canonical body doc ∧ PolicyWire.entry doc = some item ∧
      p.maxAge = item.age ∧ p.minimum = item.minimum ∧
      p.variants = item.variants.map octets ∧ p.environments = item.envs.map octets := by
  simp [definition,Option.bind_eq_some_iff] at ok
  obtain ⟨doc,decoded,item,entry,cfg,read,checked,rest⟩ := ok
  simp [guard] at checked
  split at rest <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨_,_,⟨eq,_⟩,rfl⟩ := rest
  exact ⟨rfl,congrArg octets eq,_,doc,item,ProtocolCbor.exact.mp read,
    checked.1,ProtocolCbor.exact.mp decoded,entry,rfl,rfl,rfl,rfl⟩

def row (r : ReceiptWire.Receipt) : Row :=
  ⟨⟨name r.repo,name r.check,octets r.spec,name r.platform,r.assurance == 1⟩,
    true,0,true,true,r.tests,octets r.signer,octets r.variant.toUTF8,r.strict,octets r.scope,
    r.base.map octets,r.taint,octets r.env,r.settled,octets r.tree⟩

def signedRow (v : WireSettlement.Verify) (bs : ByteArray) : Option Row := do
  return row (← ReceiptWire.signed v (← ProtocolCbor.read bs))

theorem bound (ok : signedRow v bs = some r) :
    ∃ x raw sig, ProtocolCbor.Canonical bs (WireSettlement.envelope raw sig) ∧
      ProtocolCbor.Canonical raw x.wire ∧ x.valid = true ∧ sig.size = 64 ∧
      v x.signer (preimage .receipt raw) sig = true ∧ r = row x := by
  simp [signedRow,Option.bind_eq_some_iff] at ok
  obtain ⟨doc,read,x,yes,rfl⟩ := ok
  obtain ⟨raw,sig,rfl,good,width,signed⟩ := ReceiptWire.signedExact.mp yes
  exact ⟨x,raw,sig,ProtocolCbor.exact.mp read,(ReceiptWire.exact.mp good).2.1,
    (ReceiptWire.exact.mp good).2.2,width,signed,rfl⟩

structure Cut where
  now : Nat
  ceiling : Nat
  epoch : Nat
  localGen : Nat
  tree : ByteArray
  base : ByteArray
  scope : ByteArray
  baseScope : ByteArray
  allowed : List ByteArray
  denied : List ByteArray
  qualified : Bool

def valid (s : Cut) :=
  decide (s.now ≤ s.ceiling ∧ s.ceiling < JournalFrame.maxSQL ∧
    s.epoch < JournalFrame.maxSQL ∧ s.localGen < JournalFrame.maxSQL-s.epoch) &&
    ([s.tree,s.base,s.scope,s.baseScope] ++ s.allowed ++ s.denied).all (fun b => decide (b.size = 32))

def snapshot (p : Policy) (s : Cut) : Snapshot :=
  ⟨octets s.tree,octets s.base,s.now,octets s.scope,octets s.baseScope,s.epoch+s.localGen,
   s.allowed.map octets,s.denied.map octets,if s.qualified then [p.key] else []⟩

theorem bounded (yes : valid s = true) :
    s.now ≤ s.ceiling ∧ s.ceiling < JournalFrame.maxSQL ∧
    (snapshot p s).generation < JournalFrame.maxSQL := by
  have limits := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  simp only [snapshot]
  omega

def evaluate (p : Policy) (s : Cut) (xs : List (ByteArray × WireSettlement.Verify)) :=
  valid s && satisfied p (snapshot p s) (xs.filterMap fun x => signedRow x.2 x.1)

theorem one (yes : evaluate p s xs = true) :
    valid s = true ∧ ∃ x ∈ xs, ∃ r, signedRow x.2 x.1 = some r ∧ Eligible p (snapshot p s) r := by
  obtain ⟨cut,result⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨r,found,ok⟩ := anyRow.mp result
  obtain ⟨pair,hit,good⟩ := List.mem_filterMap.mp found
  exact ⟨cut,pair,hit,r,good,ok⟩

theorem noSplicing (yes : evaluate p s xs = true) :
    ∃ x ∈ xs, ∃ r, signedRow x.2 x.1 = some r ∧
      r.signer ∈ (snapshot p s).enrolled ∧ r.signer ∉ (snapshot p s).tainted ∧
      r.generation = s.epoch+s.localGen ∧ r.baseScope = expected p (snapshot p s) ∧
      r.settled ≤ s.now ∧ (∀ maxAge, p.maxAge = some maxAge → s.now-r.settled ≤ maxAge) ∧
      (r.root ≠ octets s.tree → p.strict = true ∧ s.qualified = true) := by
  obtain ⟨_,x,hit,r,good,accepted⟩ := one yes
  have all := correct.mpr accepted
  simp only [accepts,firstTen,Bool.and_eq_true,decide_eq_true_eq,underIff] at all
  have iff : p.key ∈ (snapshot p s).live ↔ s.qualified = true := by
    cases h : s.qualified <;> simp [snapshot,h]
  refine ⟨x,hit,r,good,?_⟩
  simp only [iff] at all
  change _ ∧ _ ∧ r.generation = (snapshot p s).generation ∧ _ ∧
    r.settled ≤ (snapshot p s).now ∧
    (∀ m, p.maxAge = some m → (snapshot p s).now - r.settled ≤ m) ∧
    (r.root ≠ (snapshot p s).candidate → _)
  grind

theorem noFuture (yes : evaluate p s xs = true) :
    ∃ x ∈ xs, ∃ r, signedRow x.2 x.1 = some r ∧ r.settled ≤ s.ceiling := by
  obtain ⟨x,h,r,sig,_,_,_,_,fresh,_⟩ := noSplicing yes
  exact ⟨x,h,r,sig,Nat.le_trans fresh (bounded (p:=p) (one yes).1).1⟩

#print axioms policyBound
#print axioms bound
#print axioms bounded
#print axioms one
#print axioms noSplicing
#print axioms noFuture
end Wvn.CheckProjection
