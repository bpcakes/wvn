import TreeReader
import ProjectionContext
/- sharded MUT-READ-01. Narrow a verified root to visible leaves under
   a directory and rebuild. This derives the canonical Tree bytes
   *before* selecting a transport codec and dictionary. -/
namespace Wvn.VisibleTree
open BonsaiWire BonsaiTree ScopeRoots

def select (g : Grant) (p : Path) (xs : List Row) : List Row :=
  (xs.filter fun r => read g r.1 && p.isPrefixOf r.1 && decide (p ≠ r.1)).map fun r =>
    (r.1.drop p.length,r.2)

theorem exact : (q,e) ∈ select g p xs ↔
    q ≠ [] ∧ (p ++ q,e) ∈ xs ∧ read g (p ++ q) = true := by
  simp only [select,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨a,v⟩,⟨hit,⟨⟨allowed,⟨tail,eq⟩⟩,diff⟩⟩,out⟩
    change p ++ tail = a at eq
    subst a
    simp at out diff
    obtain ⟨rfl,rfl⟩ := out
    exact ⟨diff,hit,allowed⟩
  · rintro ⟨ne,hit,allowed⟩
    exact ⟨(p ++ q,e),⟨hit,⟨⟨allowed,q,rfl⟩,by simp [ne]⟩⟩,by simp⟩

theorem noHidden (ok : TreeReader.read s key = some v) :
    (q,e) ∈ select g p v.rows ↔ q ≠ [] ∧
     TreeReader.Resolves s v.node (p ++ q) e ∧ read g (p ++ q) = true := by
  rw [exact,(TreeReader.exact ok).2.2.2]

theorem hiddenInsertion (no : read g q = false) :
    select g p (a ++ (q,e) :: b) = select g p (a ++ b) := by
  simp [select,no]

def direct (g : Grant) (p : Path) (dict : Bool) (xs : List Row) :=
  ProjectionContext.mode g p (!(select g p xs).isEmpty) dict

theorem cannotDirect (hidden : p <+: q) (denied : read g q = false) :
    direct g p dict xs = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact Bool.false_ne_true (denied.symm.trans ((ProjectionContext.sound allowed).2.2 q hidden))

def rebuild (d : Digest) (p : Path) (rows : List Row) :=
  build d 2049 p.isEmpty rows

theorem omitEmpty (h : p ≠ []) : rebuild d p [] = none := by
  have empty : names [] = [] := by simp [names,unique]
  have nonroot : p.isEmpty = false := by cases p <;> simp_all
  unfold rebuild
  rw [build]
  simp [nonroot,empty,finish,body,TreeWire.noEmptyChild,guard,failure]

def project (d : Digest) (g : Grant) (p : Path) (dict : Bool) (xs : List Row) :=
  (rebuild d p (select g p xs),direct g p dict xs)

theorem visible (source : TreeReader.read store key = some v)
    (out : rebuild d p (select g p v.rows) = some n)
    (hit : TreeReader.Resolves store v.node (p ++ q) e)
    (allowed : read g (p ++ q) = true) (nonempty : q ≠ []) :
    Verified d p.isEmpty n ∧ Resolves d n q e := by
  exact ⟨(opened out).1,covers out ((noHidden source).mpr ⟨nonempty,hit,allowed⟩)⟩

theorem sameView (equal : select g p xs = select g p ys) :
    project d g p dict xs = project d g p dict ys := by
  simp [project,direct,equal]

theorem noEffect (denied : read g q = false) :
    project d g p dict (a ++ (q,e) :: b) = project d g p dict (a ++ b) :=
  sameView (hiddenInsertion denied)

theorem packets (render : Option Node × Bool → List ProjectedStream.Part)
    (denied : read g q = false) :
    render (project d g p dict (a ++ (q,e) :: b)) = render (project d g p dict (a ++ b)) :=
  congrArg render (noEffect denied)

def query (s : TreeReader.Store) (key : ByteArray) (c : TokenWire.Claims)
    (p : Path) (dict : Bool) : Option (List Row × Node × Bool) := do
  guard (TokenWire.grantsVerb c.verbs .read)
  let g ← policy c
  let v ← TreeReader.read s key
  let xs := select g p v.rows
  let n ← rebuild (fun raw => some (s.digest raw)) p xs
  return (xs,n,direct g p dict v.rows)

#print axioms exact
#print axioms noHidden
#print axioms hiddenInsertion
#print axioms cannotDirect
#print axioms omitEmpty
#print axioms visible
#print axioms sameView
#print axioms noEffect
#print axioms packets
end Wvn.VisibleTree
