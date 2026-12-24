import BundleInventory
import RootAction

/- PS-MUT-REL-01. The resolver supplies the effective signer at the
   authenticated terminal cut. Full bundles require a GlobalAdmin.
   Single-Repository bundles can use that Repository's RepoAdmin.
   Journal anchoring and media availability are checked separately. -/
namespace Wvn.BundleSeal
open WireCbor (Data)
open SequenceWire (Digest)
open RootAction (Signer)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open BundleInventory

structure End where
  scope : Option String
  len : Nat
  tip : Digest
  signer : Signer

def eligible (e : End) :=
  decide (e.signer.kind = 0 ∧ e.signer.active = true ∧
    (e.signer.globalAdmin = true ∨ ∃ repo ∈ e.signer.repoAdmin, e.scope = some repo))

def approved (h : Hash) (v : Verify) (e : End) (d : Data) : Option ByteArray := do
  let .array [.bytes bs,k,sig] := d | none
  let id ← Digest.read k
  guard (eligible e && decide (id = e.signer.kid) && CompanionRecords.signedManifest d &&
    SignatureBinding.accept h v SignatureBinding.bundleDomain bs id e.signer.vk sig)
  return bs

def parse (h : Hash) (v : Verify) (e : End) (record : ByteArray) : Option Inventory := do
  guard (record.size < 2^32)
  let d ← RecordCbor.decode record
  let bs ← approved h v e d
  let m ← contents (← RecordCbor.decode bs)
  guard (m.scope = e.scope ∧ m.len = e.len ∧ m.tip = e.tip)
  return m

def check (h : Hash) (v : Verify) (e : End) (record : ByteArray)
    (blocks : List ByteArray) : Option (Inventory × List Page) := do
  let m ← parse h v e record
  return (m,← read h m blocks)

variable {h : Hash} {v : Verify} {e : End} {m : Inventory}

theorem authority (ok : approved h v e d = some bs) :
    eligible e = true ∧ CompanionRecords.signedManifest d = true ∧
    ∃ k sig, d = .array [.bytes bs,k,sig] ∧ Digest.read k = some e.signer.kid ∧
      SignatureBinding.accept h v SignatureBinding.bundleDomain bs e.signer.kid e.signer.vk sig = true := by
  unfold approved at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,read,⟨good,rfl,wire,auth⟩,rfl⟩ := ok
    exact ⟨good,wire,_,_,rfl,read,auth⟩
  · contradiction

theorem locked (ok : parse h v e raw = some m) :
    m.scope = e.scope ∧ m.len = e.len ∧ m.tip = e.tip ∧
    ∃ d bs info, RecordCbor.decode raw = some d ∧ approved h v e d = some bs ∧
      RecordCbor.decode bs = some info ∧ contents info = some m := by
  simp [parse,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,d,decode,bs,auth,info,found,read,scope,len,tip⟩ := ok
  exact ⟨scope,len,tip,d,bs,info,decode,auth,found,read⟩

theorem committed (ok : check h v e raw blocks = some (m,ps)) :
    parse h v e raw = some m ∧ read h m blocks = some ps := by
  simpa [check,Option.bind_eq_some_iff] using ok

theorem live (ok : check h v e raw blocks = some (m,ps)) :
    e.signer.kind = 0 ∧ e.signer.active = true ∧
    (e.signer.globalAdmin = true ∨ ∃ repo ∈ e.signer.repoAdmin, m.scope = some repo) := by
  obtain ⟨same,_,_,_,_,_,_,auth,_⟩ := locked (committed ok).1
  rw [same]
  exact of_decide_eq_true (authority auth).1

theorem full (ok : check h v e raw blocks = some (m,ps)) (all : m.scope = none) :
    e.signer.globalAdmin = true := by
  rcases (live ok).2.2 with global|⟨_,_,repo⟩
  · exact global
  · simp [all] at repo

theorem signed (ok : check h v e raw blocks = some (m,ps)) :
    ∃ bs info sig, RecordCbor.decode bs = some info ∧ contents info = some m ∧
      SignatureBinding.accept h v SignatureBinding.bundleDomain bs e.signer.kid e.signer.vk sig = true := by
  obtain ⟨_,_,_,_,bs,info,_,auth,found,contentsOk⟩ := locked (committed ok).1
  obtain ⟨_,_,_,sig,_,_,valid⟩ := authority auth
  exact ⟨bs,info,sig,found,contentsOk,valid⟩

theorem totals (ok : check h v e raw blocks = some (m,ps)) :
    0 < ps.length ∧ ps.length ≤ 65536 ∧
    (ps.flatMap BundleStream.Block.packs).length = m.packs ∧
    (ps.flatMap BundleStream.Block.erased).length = m.erased ∧
    (ps.flatMap BundleStream.Block.retired).length = m.retired :=
  BundleStream.counts (verified (committed ok).2).2.2.1

theorem everyReference (ok : check h v e raw blocks = some (m,ps))
    (p : (page,n) ∈ ps.zipIdx) :
    page.index = n ∧ page.packs.length ≤ 65536 ∧ page.erased.length ≤ 65536 ∧
    page.retired.length ≤ 65536 ∧ page.encodedBytes ≤ 16777216 :=
  BundleStream.contiguous (verified (committed ok).2).2.2.1 p

#print axioms authority
#print axioms locked
#print axioms committed
#print axioms live
#print axioms full
#print axioms signed
#print axioms totals
#print axioms everyReference

end Wvn.BundleSeal
