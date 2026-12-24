import BundleStream
import InventoryPlan
import CompanionRecords
import EvidenceClosure

/- PS-WIRE-REL-01. Decode every page, bind its full bytes to its named
   digest and check each physical reference independently. The caller
   still compares this inventory with the fold at the signed length.
   A group of rows can satisfy all three counts and still exceed the
   encoded byte bound. Check the actual greedy page boundaries as well. -/
namespace Wvn.BundleInventory
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open BundleStream (Block verifyMeta)

abbrev Page := Block Data Data Data

structure Inventory where
  scope : Option String
  len : Nat
  tip : Digest
  packs : Nat
  erased : Nat
  retired : Nat
  digests : List Digest

def contents : Data → Option Inventory
  | .array [_,_,s,_,.nat n,d,.nat p,.nat r,.nat t,.array ds] =>
    return ⟨← SequenceWire.readString s,n,← Digest.read d,p,r,t,← ds.mapM Digest.read⟩
  | _ => none

def address (k repo : String) (typ : Nat) (expected : Option ByteArray) : Option String := do
  let (sum,inc) ← PackWire.parts k repo typ
  guard (RecordCbor.fixed inc ∧ expected.all (fun hs => decide (sum = PackWire.hex hs)))
  return inc

def visible (scope : Option String) (repo : String) := decide (scope = none ∨ scope = some repo)

def active (s : Option String) : Data → Option String
  | .array [.text k,.text r,.array [.nat 1,.bytes d],_,.nat typ,_,_,_,_,_] => do
    guard (visible s r)
    address k r typ (some d)
  | _ => none

def retired (s : Option String) : Data → Option String
  | .array [.text r,.text k,.nat typ,_,_] => do
    guard (visible s r)
    address k r typ none
  | _ => none

def erased (s : Option String) (len : Nat) : Data → Option (String × Digest)
  | .array [.text r,d,.nat i] => do
    guard (visible s r ∧ i < len)
    return (r,← Digest.read d)
  | _ => none

def openPage (h : Hash) (input : Digest × ByteArray) : Option Page := do
  let (d,bs) := input
  guard (EntryMerkle.evaluate h d.alg ("wvn-bundle-page-v1".toUTF8.push 0 ++ bs) = some d)
  let v ← RecordCbor.decode bs
  guard (CompanionRecords.metaPage v)
  let .array [_,.nat i,.array ps,.array es,.array rs] := v | none
  return ⟨i,ps,es,rs,bs.size⟩

def checkNames (m : Inventory) (pages : List Page) : Option Unit := do
  let ps ← (pages.flatMap Block.packs).mapM (active m.scope)
  let rs ← (pages.flatMap Block.retired).mapM (retired m.scope)
  let es ← (pages.flatMap Block.erased).mapM (erased m.scope m.len)
  guard ((ps ++ rs).Nodup ∧ es.Nodup)

def encodedWidth (x : Data) := (JournalCbor.encodeAt 32 x).map ByteArray.size

def costs (b : Page) : Option MetaBudget.Costs := do
  let ns : MetaBudget.Costs := ⟨← b.packs.mapM encodedWidth,
    ← b.erased.mapM encodedWidth,← b.retired.mapM encodedWidth⟩
  guard (MetaBudget.page b.index ns = b.encodedBytes)
  return ns

def planned (pages : List Page) :=
  (pages.mapM costs).any InventoryPlan.accepted

def read (h : Hash) (m : Inventory) (blocks : List ByteArray) : Option (List Page) := do
  guard (blocks.length = m.digests.length)
  let pages ← (m.digests.zip blocks).mapM (openPage h)
  guard (verifyMeta m.packs m.erased m.retired pages)
  guard (planned pages)
  let _ ← checkNames m pages
  return pages

variable {h : Hash} {m : Inventory} {pages : List Page} {blocks : List ByteArray}

theorem verified (ok : read h m blocks = some pages) :
    blocks.length = m.digests.length ∧
    (m.digests.zip blocks).mapM (openPage h) = some pages ∧
    verifyMeta m.packs m.erased m.retired pages = true ∧ checkNames m pages = some () := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨len,_,readAll,counts,_,⟨⟨⟩,authorized⟩,rfl⟩ := ok
  exact ⟨len,readAll,counts,authorized⟩

theorem slicing (ok : read h m blocks = some pages) :
    ∃ schedule, pages.mapM costs = some schedule ∧ InventoryPlan.accepted schedule = true ∧
      ∀ p ∈ pages, ∃ ns ∈ schedule, costs p = some ns ∧
        MetaBudget.page p.index ns = p.encodedBytes := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,plan,_,rfl⟩ := ok
  simp only [planned,Option.any_eq_true] at plan
  obtain ⟨sched,found,pass⟩ := plan
  refine ⟨_,found,pass,?_⟩
  intro p mem
  obtain ⟨ns,inSet,measured⟩ := EvidenceClosure.allInputs found mem
  refine ⟨_,inSet,measured,?_⟩
  simp [costs,guard,Option.bind_eq_some_iff] at measured
  obtain ⟨_,_,_,_,_,_,hit,rfl⟩ := measured
  exact hit

theorem authenticated (ok : read h m blocks = some pages)
    (b : (d,bs) ∈ m.digests.zip blocks) :
    h d.alg ("wvn-bundle-page-v1".toUTF8.push 0 ++ bs) = some d.bytes ∧
    ∃ p ∈ pages, openPage h (d,bs) = some p ∧ p.encodedBytes = bs.size := by
  obtain ⟨p,mem,hit⟩ := EvidenceClosure.allInputs (verified ok).2.1 b
  refine ⟨?_,p,mem,hit,?_⟩
  · simp [openPage,guard,Option.bind_eq_some_iff] at hit
    exact (EntryMerkle.observed hit.1).2.1
  · simp [openPage,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,shape⟩ := hit
    split at shape <;> simp at shape
    cases shape
    rfl

theorem exactName (ok : address k r typ expected = some inc) :
    RecordCbor.fixed inc = true ∧ ∃ sum, k = PackWire.key r typ sum inc ∧
      ∀ d, expected = some d → sum = PackWire.hex d := by
  simp [address,guard,Option.bind_eq_some_iff,Option.all_eq_true] at ok
  obtain ⟨a,parse,shape,agree⟩ := ok
  exact ⟨shape,a,(PackWire.binds parse).1,agree⟩

theorem noAlias (ok : checkNames m pages = some ()) :
    ∃ ps rs es, (pages.flatMap Block.packs).mapM (active m.scope) = some ps ∧
      (pages.flatMap Block.retired).mapM (retired m.scope) = some rs ∧
      (pages.flatMap Block.erased).mapM (erased m.scope m.len) = some es ∧
      (ps ++ rs).Nodup ∧ es.Nodup := by
  simp [checkNames,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,pm,rs,rm,es,em,h⟩ := ok
  exact ⟨ps,rs,es,pm,rm,em,h⟩

theorem filteredStamp (ok : read h m blocks = some pages) (s : m.scope = some repo)
    (row : Data.array [.text r,.text k,.nat typ,a,b] ∈ pages.flatMap Block.retired) :
    r = repo ∧ ∃ checksum inc, k = PackWire.key repo typ checksum inc ∧ RecordCbor.fixed inc = true := by
  obtain ⟨_,_,_,_,checked,_⟩ := noAlias (verified ok).2.2.2
  obtain ⟨inc,_,hit⟩ := EvidenceClosure.allInputs checked row
  simp [retired,visible,s,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨rfl,addr⟩ := hit
  obtain ⟨valid,checksum,name,_⟩ := exactName addr
  exact ⟨rfl,checksum,inc,name,valid⟩

theorem filteredPack (ok : read h m blocks = some pages) (s : m.scope = some repo)
    (row : Data.array [.text k,.text r,.array [.nat 1,.bytes d],wid,.nat typ,a,b,c,x,y] ∈
      pages.flatMap Block.packs) :
    r = repo ∧ ∃ inc, k = PackWire.key repo typ (PackWire.hex d) inc ∧ RecordCbor.fixed inc = true := by
  obtain ⟨_,_,_,checked,_⟩ := noAlias (verified ok).2.2.2
  obtain ⟨inc,_,hit⟩ := EvidenceClosure.allInputs checked row
  simp [active,visible,s,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨rfl,addr⟩ := hit
  obtain ⟨valid,_,name,same⟩ := exactName addr
  exact ⟨rfl,inc,by rw [← same _ rfl]; exact name,valid⟩

theorem filteredErasure (ok : read h m blocks = some pages) (s : m.scope = some repo)
    (row : Data.array [.text r,d,.nat n] ∈ pages.flatMap Block.erased) :
    r = repo ∧ n < m.len := by
  obtain ⟨_,_,_,_,_,checked,_⟩ := noAlias (verified ok).2.2.2
  obtain ⟨_,_,hit⟩ := EvidenceClosure.allInputs checked row
  simp [erased,visible,s,guard,Option.bind_eq_some_iff] at hit
  exact ⟨hit.1.1.symm,hit.1.2⟩

#print axioms verified
#print axioms slicing
#print axioms authenticated
#print axioms exactName
#print axioms noAlias
#print axioms filteredStamp
#print axioms filteredPack
#print axioms filteredErasure

end Wvn.BundleInventory
