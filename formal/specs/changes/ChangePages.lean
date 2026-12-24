import ChangeLimit
import SubmitCatalog
import BonsaiProjection

/- PS-WIRE-TREE-02 and PS-WIRE-LOG-03. Open each change page using the
   reader of one PublishRevision. Page numbers follow digest positions.
   CBOR sorts each map in encoded order. The path validator reorders
   the union for the Repository's raw UTF-8 comparison and detects
   duplicate, ancestor and case-fold conflicts across page boundaries. -/
namespace Wvn.ChangePages
open WireCbor (Data)
open SequenceWire (Digest)
open EvidenceClosure (Reader opened)
open BonsaiProjection (Change)

abbrev Rows := List (Data × Data)

def page (r : Reader) (position : Data × Nat) : Option Rows := do
  let d ← Digest.read position.1
  let bs ← opened r d 15
  let x ← RecordCbor.decode bs
  let .array [_,.nat n,.map rows] := x | none
  guard (position.2 = n ∧ rows.length ≤ 65536 ∧ CoreRevision.fileChangePage x = true)
  return rows

-- Apply the order predicate before RepoPath normalization reorders keys.
-- Canonical page cuts are determined from the size of the encoded pairs,
-- including the actual index width and the current map header.
def sliced (keys : List ByteArray) (slices : List (List Nat)) :=
  let ns := slices.flatten
  WireCbor.increasing id keys &&
    decide (ns.length ≤ 1048576 ∧ PageAdmission.total ns ≤ 268435456) &&
    ns.all (fun n => decide (n ≤ ChangeLimit.rowLimit)) &&
    decide (slices = ChangePlanner.schedule 64 0 ns)

def boundaries (blocks : List Rows) := Id.run do
  let some keys := blocks.flatten.mapM (fun x => JournalCbor.encodeAt 32 x.1) | return false
  let some slices := blocks.mapM (fun b => b.mapM CoreRevision.rowBytes) | return false
  return sliced keys slices

theorem encoded (ok : boundaries blocks = true) :
    ∃ keys slices,
      blocks.flatten.mapM (fun x => JournalCbor.encodeAt 32 x.1) = some keys ∧
      keys.Pairwise (fun a b => a.toList < b.toList) ∧
      blocks.mapM (fun b => b.mapM CoreRevision.rowBytes) = some slices ∧
      slices = ChangePlanner.schedule 64 0 slices.flatten ∧ slices.length ≤ 26 := by
  unfold boundaries at ok
  simp only [Id.run] at ok
  split at ok
  · rename_i keys ke
    split at ok
    · rename_i slices se
      change sliced keys slices = true at ok
      simp only [sliced,Bool.and_eq_true,WireCbor.increasingExact, id, decide_eq_true_eq,
        PageAdmission.totalEq,List.all_eq_true] at ok
      obtain ⟨⟨⟨order,⟨count,cap⟩⟩,small⟩,eq⟩ := ok
      have lim := ChangeLimit.greedyUpper count cap small
      rw [← eq] at lim
      exact ⟨_,_,ke,order,se,eq,lim⟩
    · contradiction
  · contradiction

def rows (r : Reader) : Data → Option Rows
  | .array [.nat 0,.map pairs] => if pairs.length ≤ 65536 then some pairs else none
  | .array [.nat 1,.array ids] => do
    guard (1 ≤ ids.length ∧ ids.length ≤ 64)
    let blocks ← ids.zipIdx.mapM (page r)
    guard (blocks.flatten.length ≤ 1048576 ∧ boundaries blocks = true)
    return blocks.flatten
  | _ => none

def read (r : Reader) (x : Data) : Option (List Change) := do
  let allRows ← rows r x
  let widths ← allRows.mapM CoreRevision.rowBytes
  guard (allRows.length ≤ 1048576 ∧ PageAdmission.total widths ≤ 268435456)
  BonsaiProjection.changes (.map allRows)

theorem measured (ok : read r x = some changes) :
    ∃ ps ns, rows r x = some ps ∧ ps.mapM CoreRevision.rowBytes = some ns ∧
      ps.length ≤ 1048576 ∧ ns.sum ≤ 268435456 ∧
      BonsaiProjection.changes (.map ps) = some changes := by
  simpa [read,guard,Option.bind_eq_some_iff,PageAdmission.totalEq,and_assoc] using ok

theorem exactPage (ok : page r p = some entries) :
    p.2 < 64 ∧ entries.length ≤ 65536 ∧
    ∃ d bs v framed, Digest.read p.1 = some d ∧ opened r d 15 = some bs ∧
      RecordCbor.decode bs = some (.array [v,.nat p.2,.map entries]) ∧
      JournalCbor.encodeAt 32 (.array [v,.nat p.2,.map entries]) = some framed ∧
      framed.size ≤ 25165824 := by
  simp [page,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,k,bs,m,x,raw,res⟩ := ok
  split at res
  · rename_i v n ps
    simp [Option.bind_eq_some_iff] at res
    obtain ⟨⟨eq,lim,admitted⟩,rfl⟩ := res
    obtain ⟨id,_,frame,bytes,cap⟩ := CoreRevision.fileChangeBounds admitted
    rw [eq]
    exact ⟨id,lim,_,_,_,_,k,m,raw,bytes,cap⟩
  · contradiction

theorem paged (ok : rows r (.array [.nat 1,.array ids]) = some xs) :
    1 ≤ ids.length ∧ ids.length ≤ 64 ∧ xs.length ≤ 1048576 ∧
    ∃ blocks, ids.zipIdx.mapM (page r) = some blocks ∧ xs = blocks.flatten ∧
    boundaries blocks = true ∧
    ∀ p ∈ ids.zipIdx, ∃ d bs, Digest.read p.1 = some d ∧ opened r d 15 = some bs := by
  simp [rows,guard,Option.bind_eq_some_iff, -List.length_flatten] at ok
  obtain ⟨⟨lo,hi⟩,blocks,walk,⟨cap,cut⟩,rfl⟩ := ok
  refine ⟨lo,hi,cap,_,walk,rfl,cut,?_⟩
  intro p mem
  obtain ⟨ps,_,hit⟩ := EvidenceClosure.allInputs walk mem
  obtain ⟨_,_,d,bs,_,_,key,h,_⟩ := exactPage hit
  exact ⟨d,bs,key,h⟩

theorem globalPaths (ok : read r x = some changes) :
    ∃ ps keys paths, rows r x = some ps ∧ ps.mapM BonsaiProjection.row = some changes ∧
      ps.mapM (CoreRevision.row CoreRevision.change) = some keys ∧
      (CoreRevision.raw keys).mapM RepoPath.normalized = some paths ∧
      RepoPath.safeSet paths := by
  simp [read,BonsaiProjection.changes,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,h,_,_,_,legal,fold⟩ := ok
  obtain ⟨keys,paths,parse,_,decoded,safe,_⟩ := CoreRevision.canonicalPaths legal
  exact ⟨_,_,_,h,fold,parse,decoded,safe⟩

#print axioms encoded
#print axioms measured
#print axioms exactPage
#print axioms paged
#print axioms globalPaths

end Wvn.ChangePages
