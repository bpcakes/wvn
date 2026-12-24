import ReleasePublication
import SubmitCatalog
import SubmitClosure
import ChangePages
import ArchiveLedger
/- PS-CORE-05, PS-MUT-REL-01. Traverse the released Revision using
   only the pinned Packs. The catalog order may be different at the
   verification cut. Later copies cannot supply a missing original role.
   A tombstone is provenance, never a recovered payload. -/
namespace Wvn.ReleaseResources
open EvidenceClosure (Reader opened)
open ReleasePublication (Bundle pins)
open SequenceWire (Digest)
open WireCbor (Data)
open SubmitClosure (optionalWhole complete)
open ArchiveLedger (issuedAt)
open ArchiveDirectory (atSlot)

def content (r : Reader) (b : Bundle) : Data → Bool
  | .array [_,.text repo,_,_,_,delta,root,intent,_,_,desc,_,_] =>
    decide (repo = b.repo ∧ Digest.read root = some b.root) &&
    (Digest.read intent).any (fun d => (opened r d 7).any (SubmitClosure.intent r)) &&
    (SequenceWire.readDigest desc).any (SubmitClosure.salted r SignedRecords.saltedText) &&
    (ChangePages.read r delta).any (fun changes => changes.all (fun e =>
      optionalWhole r 1024 e.pointer && complete r e.value))
  | _ => false

def check (r : Reader) (b : Bundle) (nodes : List Digest) : Option TreeSplice.Leaves := do
  let cut ← pins r b
  let raw ← opened cut b.rev 6
  guard (content cut b (← RecordCbor.decode raw))
  let ts ← SubmitCatalog.trees cut nodes
  let xs ← ts.lookup b.root
  guard (SubmitClosure.allLeaves cut xs)
  return xs

theorem isolation (ok : check r b nodes = some xs) :
    ∃ cut raw hdr trees, pins r b = some cut ∧ opened cut b.rev 6 = some raw ∧
      RecordCbor.decode raw = some hdr ∧ content cut b hdr = true ∧
      SubmitCatalog.trees cut nodes = some trees ∧ trees.lookup b.root = some xs ∧
      ∀ p x, (p,x) ∈ xs → complete cut (some x) = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨cut,c,raw,v,hdr,d,ok,ts,t,m,y⟩ := ok
  exact ⟨_,_,_,_,c,v,d,ok,t,m,fun _ _ h => SubmitClosure.eachLeaf y h⟩

theorem backed (read : content cut b (.array [v,.text repo,c,prev,ps,delta,root,intent,tip,
    source,desc,author,when']) = true) :
    (∃ d raw, Digest.read intent = some d ∧ opened cut d 7 = some raw ∧
      SubmitClosure.intent cut raw = true) ∧
    (∃ ds, ChangePages.read cut delta = some ds ∧ ∀ x ∈ ds, optionalWhole cut 1024 x.pointer = true ∧
      complete cut x.value = true) := by
  simp only [content,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at read
  obtain ⟨⟨⟨_,i,hit,msg,found,intentOk⟩,_⟩,edits,precise,all⟩ := read
  exact ⟨⟨i,msg,hit,found,intentOk⟩,_,precise,all⟩

theorem atPin (atCut : issuedAt s b.repo r.packs) (held : pins r b = some cut) :
    issuedAt s b.repo cut.packs := by
  intro p m
  exact atCut p ((ReleasePublication.contained held).2 p m).1

theorem durable {hash : EntryMerkle.Hash} (atCut : issuedAt s b.repo r.packs) (held : pins r b = some cut)
    (good : ArchiveLedger.sound s) (later : LogReplay.replay ArchiveLedger.step s changes = some t)
    (orig : CatalogAudit.verify hash codec b.repo initial = some cut.packs)
    (last : CatalogAudit.verify hash codec b.repo final = some ps)
    (physical : t.current.live = ArchiveDirectory.capture ps) :
    (HistoricalLookup.fetch hash codec (atSlot b.repo cut.packs []) (ArchiveLedger.directory t)
      ps t.current.erased (d,k)).isSome = true ↔
      (PackLookup.member hash codec cut.packs d k).isSome = true := by
  have issued : issuedAt s b.repo (cut.packs ++ []) := by simpa using atPin atCut held
  have verified : CatalogAudit.verify hash codec b.repo initial = some (cut.packs ++ []) := by
    simpa using orig
  simpa only [List.append_nil] using ArchiveLedger.restore (d:=d) (k:=k)
    good later issued verified last physical

#print axioms isolation
#print axioms backed
#print axioms atPin
#print axioms durable

end Wvn.ReleaseResources
