import ReceiptCut
import PublicationBinding
import CatalogAudit
import HistoricalLookup
import IncarnationCode
import TreeSplice

/- PS-MUT-PUB-01. Use the actual tag 10 slot and construct its cut
   from the authenticated pre-frame inventory and only this slot's
   additions. Newly uploaded packs must have
   been allocated under the current writer. Earlier accepted packs
   may span many writer epochs. -/
namespace Wvn.SubmitCatalog
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)
open CatalogFrame (Source Pack)
open EvidenceClosure (Reader opened)
open PublicationBinding (Roots)
open EntryMerkle (Hash)

structure Slot where
  repo : String
  roots : Roots
  added : List Data

def parse : Data → Option Slot
  | e@(.array [.text repo,.nat 10,.array [_,_,_,_,_,_,_,.array added,_,_,_,_,_]]) =>
    return ⟨repo,← PublicationBinding.project e,added⟩
  | _ => none

def slot (bs : ByteArray) : Option Slot := do
  let e ← decode bs
  guard (LogSchemas.inspect e = some 10)
  parse e

structure Inputs where
  hash : Hash
  codec : PackLookup.Codec
  gear : FastCDC.Gear
  removed : List Digest
  epoch : Nat
  prior : List Source
  staged : List ByteArray

structure Cuts where
  old : Reader
  active : Reader

def reader (i : Inputs) (ps : List Pack) : Reader :=
  ⟨i.hash,i.codec,i.gear,ps,i.removed⟩

def cuts (i : Inputs) (s : Slot) : Option Cuts := do
  let own ← ReceiptCut.addSources s.added i.staged
  let old ← CatalogAudit.verify i.hash i.codec s.repo i.prior
  let ps ← CatalogAudit.verify i.hash i.codec s.repo (i.prior ++ own)
  guard (HistoricalLookup.clean ⟨ArchiveDirectory.capture ps,i.removed⟩)
  guard ((ps.drop old.length).all (fun p => IncarnationCode.validFor i.epoch p.incarnation))
  return ⟨reader i old,reader i ps⟩

theorem isolated (ok : cuts i s = some out) :
    ∃ own old extra, own.map Source.metadata = s.added ∧ own.map Source.raw = i.staged ∧
      CatalogAudit.verify i.hash i.codec s.repo i.prior = some old ∧
      CatalogAudit.verify i.hash i.codec s.repo (i.prior ++ own) = some (old ++ extra) ∧
      PackLookup.catalog i.hash s.repo own = some extra ∧
      (∀ p ∈ extra, IncarnationCode.validFor i.epoch p.incarnation = true) ∧
      out.old = reader i old ∧ out.active = reader i (old ++ extra) := by
  simp [cuts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨own,added,old,before,ps,after,_,epoch,rfl⟩ := ok
  have prior := (CatalogAudit.checked before).1
  have all := (CatalogAudit.checked after).1
  unfold PackLookup.catalog at prior all
  rw [List.mapM_append,prior] at all
  cases h : own.mapM (CatalogFrame.inspect i.hash s.repo) with
  | none => simp [h] at all
  | some rest =>
    simp [h] at all
    subst ps
    obtain ⟨metas,raws⟩ := ReceiptCut.additionsOnly added
    exact ⟨own,old,rest,metas,raws,before,after,h,by simpa using epoch,rfl,rfl⟩

theorem noReintroduction (ok : cuts i s = some out)
    (pack : p ∈ out.active.packs) (row : e ∈ p.entries) :
    CatalogAudit.key p e ∉ i.removed := by
  simp [cuts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ps,_,clean,_,rfl⟩ := ok
  apply HistoricalLookup.absent (d := CatalogAudit.key p e) (k := e.row.kind) clean
  exact ⟨_, List.mem_map.mpr ⟨p,pack,rfl⟩,List.mem_map.mpr ⟨e,row,rfl⟩⟩

def read (r : Reader) (s : Slot) (request entry : ByteArray) :
    Option PublicationBinding.Source := do
  let rev ← opened r s.roots.revision 6
  let tree ← opened r s.roots.tree 1
  let intent ← opened r s.roots.intent 7
  let x : PublicationBinding.Source := ⟨request,entry,rev,tree,intent⟩
  guard (PublicationBinding.resolve r.hash x = some s.roots)
  return x

theorem bound (ok : read r s request entry = some x) :
    x.submit = request ∧ x.publish = entry ∧
    opened r s.roots.revision 6 = some x.header ∧ opened r s.roots.tree 1 = some x.tree ∧
    opened r s.roots.intent 7 = some x.intent ∧
    PublicationBinding.resolve r.hash x = some s.roots := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rev,_,tree,_,why,link,rfl⟩ := ok
  exact ⟨rfl,rfl,rev,tree,why,link⟩

def trees (r : Reader) (ids : List Digest) : Option TreeSplice.Trees := do
  let nodes ← ids.mapM fun d => do return (d.alg,← opened r d 1)
  let (_,ts) ← TreeSplice.run r.hash true nodes
  return ts

theorem indexed (ok : trees r ids = some ts) :
    ∃ nodes summary, TreeSplice.run r.hash true nodes = some (summary,ts) ∧
      TreeCatalog.build r.hash nodes = some summary ∧
      ∀ n ∈ nodes, ∃ d ∈ ids, d.alg = n.1 ∧ opened r d 1 = some n.2 := by
  simp [trees,Option.bind_eq_some_iff] at ok
  obtain ⟨nodes,h,summary,run⟩ := ok
  refine ⟨nodes,summary,run,TreeSplice.refines run,?_⟩
  intro n hit
  obtain ⟨d,mem,e⟩ := EvidenceClosure.allOutputs h hit
  simp [Option.bind_eq_some_iff] at e
  obtain ⟨raw,opened,rfl⟩ := e
  exact ⟨d,mem,rfl,opened⟩

#print axioms isolated
#print axioms noReintroduction
#print axioms bound
#print axioms indexed

end Wvn.SubmitCatalog
