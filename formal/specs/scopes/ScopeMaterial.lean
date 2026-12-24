import ReceiptRule
import TreeSplice
import ScopeColumns
import RecordEquality

/- PS-WIRE-CHK-02 and PS-MUT-CHK-01, condition 7. Check the actual
   admitted Tree DAG, selected file representations, rules, and exact
   concatenations of pages. Within each map, decoded path order is
   independent of canonical CBOR key order. The directory stream is a
   list. A missing file, chunk or dictionary is never a cached pass. -/
namespace Wvn.ScopeMaterial
open WireCbor (Data)
open SequenceWire (Digest)
open EvidenceClosure (Reader opened closure)
open ScopeListing (Path prefixes)
open TreeSplice (Leaves)
open RecordCbor (decode)

def path (p : Path) := String.intercalate "/" p
def order (a b : Path) := decide ((path a).toUTF8.toList ≤ (path b).toUTF8.toList)

def rules : Data → Option (List String)
  | .array [_,_,_,_,_,_,_,_,.array rs,_,_] =>
    rs.mapM fun x => match x with | .text n => some n | _ => none
  | _ => none

def select (whole : Bool) (rs : List String) (xs : Leaves) : Leaves :=
  (xs.filter fun x => ScopeColumns.includePath whole rs x.1).mergeSort
    (fun x y => order x.1 y.1)

def row (r : Reader) : Data → Option Data
  | .array [.nat 0,.array [b,t,.flag chunk,exec,.nat n]] => do
    let a : ReceiptBytes.Artifact := ⟨← Digest.read b,← Digest.read t,chunk,n⟩
    let _ ← closure r a
    return .array [.nat 0,.array [b,exec,.nat n]]
  | .array [.nat 1,x] => some (.array [.nat 1,x])
  | .array [.nat 3,x] => some (.array [.nat 2,x])
  | _ => none

def edges (ps : List Path) := ps.flatMap prefixes
def dirs (ps : List Path) := (([]::(edges ps).map Prod.fst).eraseDups).mergeSort order
def children (ps : List Path) (p : Path) :=
  (((edges ps).filter fun x => x.1 == p).map Prod.snd).eraseDups.mergeSort
    (fun x y => decide (x.toUTF8.toList ≤ y.toUTF8.toList))
def listings (ps : List Path) :=
  (dirs ps).map fun p => Data.array [if p.isEmpty then .null else .text (path p),
    .array ((children ps p).map Data.text)]

abbrev Columns := List (Data × Data) × List Data

def expected (r : Reader) (xs : Leaves) : Option Columns := do
  let values ← xs.mapM fun (p,t) => do return (Data.text (path p),← row r t)
  return (values,listings (xs.map Prod.fst))

def key : Data × Data → List UInt8
  | (.text s,_) => s.toUTF8.toList
  | _ => []

def flatten : Data → Option Columns
  | .array [_,_,.map pairs,.array ds] =>
      some (pairs.mergeSort (fun a b => decide (key a ≤ key b)),ds)
  | _ => none

def narrow (r : Reader) (h : Data) (ids : List Data) (columns : Columns) : Bool :=
  ((ids.mapM (ReceiptCut.fetchedPage r)).any fun pages =>
    ScopeListing.bundle (.array [h,.array pages]) && (pages.mapM flatten).any fun blocks =>
      RecordEquality.same 32 (.map columns.1) (.map (blocks.flatMap Prod.fst)) &&
      RecordEquality.same 32 (.array columns.2) (.array (blocks.flatMap Prod.snd)))

def header (r : Reader) (root : Digest) (size : TreeExpansion.Size) (needWhole : Bool)
    (columns : Columns) : Data → Bool
  | h@(.array [_,.flag whole,.array ids,.nat f,.nat d]) =>
    decide (whole = needWhole) && CoreRevision.manifest h &&
    if whole then decide (ids.mapM Digest.read = some [root] ∧ f = size.files ∧ d = size.dirs)
    else narrow r h ids columns
  | _ => false

def tree (r : Reader) (d : Digest) : Option TreeCatalog.Source := do
  return (d.alg, ← opened r d 1)

structure Request where
  root : Digest
  spec : Digest
  scope : Digest
  whole : Bool
  trees : List Digest

def valid (r : Reader) (q : Request) : Option Leaves := do
  let rs ← rules (← decode (← opened r q.spec 11))
  let h ← decode (← opened r q.scope 10)
  let sources ← q.trees.mapM (tree r)
  let (cat,ts) ← TreeSplice.run r.hash false sources
  let summary ← cat.lookup q.root
  guard (!summary.conflicts)
  let xs ← ts.lookup q.root
  let ys := select q.whole rs xs
  let cols ← expected r ys
  guard (header r q.root summary.size q.whole cols h)
  return ys

theorem selected : (p,v) ∈ select whole rs xs ↔
    (p,v) ∈ xs ∧ ScopeGlob.selected whole rs p = true := by
  simp [select,ScopeColumns.selection]

theorem member : child ∈ children ps p ↔ ∃ leaf ∈ ps, ∃ rest, leaf = p ++ child::rest := by
  simp only [children,List.mem_mergeSort,DistinctKeys.idem,List.mem_map,List.mem_filter,
    edges,List.mem_flatMap,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨leaf,m,hit⟩,rfl⟩,rfl⟩
    exact ⟨leaf,m,ScopeListing.exact.mp hit⟩
  · rintro ⟨leaf,m,rest,h⟩
    exact ⟨(p,child),⟨⟨leaf,m,ScopeListing.exact.mpr ⟨rest,h⟩⟩,rfl⟩,rfl⟩

theorem directory : p ∈ dirs ps ↔ p = [] ∨ ∃ leaf ∈ ps, ∃ child rest, leaf = p ++ child::rest := by
  simp only [dirs,List.mem_mergeSort,DistinctKeys.idem,List.mem_cons,List.mem_map,
    edges,List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨⟨a,b⟩,⟨leaf,m,hit⟩,rfl⟩
    exact ⟨leaf,m,b,ScopeListing.exact.mp hit⟩
  · rintro ⟨leaf,m,child,rest,h⟩
    exact ⟨(p,child),⟨leaf,m,ScopeListing.exact.mpr ⟨rest,h⟩⟩,rfl⟩

theorem pageData (ok : narrow r h ids cs = true) :
    ∃ pages blocks, ids.mapM (ReceiptCut.fetchedPage r) = some pages ∧
      ScopeListing.bundle (.array [h,.array pages]) = true ∧ pages.mapM flatten = some blocks ∧
      cs.1 = blocks.flatMap Prod.fst ∧ cs.2 = blocks.flatMap Prod.snd := by
  simp only [narrow,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨ps,fill,cover,blocks,shape,files,names⟩ := ok
  exact ⟨ps,blocks,fill,cover,shape,Data.map.inj (RecordEquality.equal files),
    Data.array.inj (RecordEquality.equal names)⟩

theorem source (ok : valid r q = some ys) :
    ∃ ss c ts xs a rs h cs, q.trees.mapM (tree r) = some ss ∧
      TreeSplice.run r.hash false ss = some (c,ts) ∧ c.lookup q.root = some a ∧
      ts.lookup q.root = some xs ∧ a.conflicts = false ∧
      (∀ p v, (p,v) ∈ ys ↔ (p,v) ∈ xs ∧ ScopeGlob.selected q.whole rs p = true) ∧
      expected r ys = some cs ∧ header r q.root a.size q.whole cs h = true := by
  simp [valid,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,rs,_,_,_,h,_,ss,load,c,ts,step,a,root,good,xs,read,x,y,shape,hit,rfl⟩ := ok
  exact ⟨_,c,ts,xs,a,rs,h,(x,y),load,step,root,read,good,fun _ _ => selected,shape,hit⟩

theorem untainted (ok : valid r q = some ys)
    (m : (p,Data.array [.nat 0,.array [b,t,.flag chunk,exec,.nat n]]) ∈ ys) :
    ∃ d k ks, Digest.read b = some d ∧ Digest.read t = some k ∧
      closure r ⟨d,k,chunk,n⟩ = some ks ∧ ∀ x ∈ ks, x.1 ∉ r.removed := by
  obtain ⟨_,_,_,_,_,_,_,cs,_,_,_,_,_,_,admit,_⟩ := source ok
  simp [expected,Option.bind_eq_some_iff] at admit
  obtain ⟨_,all,_⟩ := admit
  obtain ⟨z,_,link⟩ := EvidenceClosure.allInputs all m
  simp [row,Option.bind_eq_some_iff] at link
  obtain ⟨_,⟨_,bId,_,tId,⟨_,clos⟩,_⟩,_⟩ := link
  exact ⟨_,_,_,bId,tId,clos,(EvidenceClosure.footprintComplete clos).1⟩

#print axioms selected
#print axioms member
#print axioms directory
#print axioms pageData
#print axioms source
#print axioms untainted

end Wvn.ScopeMaterial
