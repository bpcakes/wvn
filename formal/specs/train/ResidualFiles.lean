import ScopeMaterial
import LockTier
import ProseGuard
/- PS-MUT-LAND-01. Enumerate both sides of the actual residual. A
   list of edits or selected paths is insufficient to exclude a hidden
   addition, deletion, mode change or symlink replacement. -/
namespace Wvn.ResidualFiles
open WireCbor (Data)
open SequenceWire (Digest)
open RepositoryAccess (Path)
open EvidenceClosure (Reader)
open ReceiptBytes (Artifact)
open TreeSplice (Leaves)

structure Diff where
  prior : Leaves
  output : Leaves

def resolve (r : Reader) (nodes : List Digest) (before after : Digest) : Option Diff := do
  let sources ← nodes.mapM (ScopeMaterial.tree r)
  let (cat,ts) ← TreeSplice.run r.hash true sources
  let old ← cat.lookup before
  let new ← cat.lookup after
  guard (!old.conflicts && !new.conflicts)
  return ⟨← ts.lookup before,← ts.lookup after⟩

def same : Option Data → Option Data → Bool
  | none,none => true
  | some l,some r => RecordEquality.same 32 l r
  | _,_ => false

def changed (d : Diff) :=
  ((d.prior ++ d.output).map Prod.fst).filter (fun p =>
    !same (d.prior.lookup p) (d.output.lookup p))

def plain : Data → Option Artifact
  | .array [.nat 0,.array [b,r,.flag c,.flag false,.nat n]] =>
    return ⟨← Digest.read b,← Digest.read r,c,n⟩
  | _ => none

def regular (xs : Leaves) (p : Path) := (xs.lookup p).bind plain

def permits (d : Diff) (allow : Path → Artifact → Artifact → Bool) (p : Path) :=
  (regular d.prior p).any fun old => (regular d.output p).any fun file => allow p old file

def confined (d : Diff) (allow : Path → Artifact → Artifact → Bool) :=
  (changed d).all (permits d allow)

def stable (d : Diff) (p : Path) (file : Artifact) :=
  decide (regular d.prior p = some file ∧ regular d.output p = some file)

def manifest (d : Diff) (name version : String) (p : Path) (file : Artifact)
    (raw : ByteArray) : Option String := do
  let v ← LockWitness.decodeNode raw
  guard (v = .workspace name version (ScopeMaterial.path p) ∧ stable d p file = true)
  return LockEndpoint.identifier v

theorem compared (yes : same a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction | exact congrArg some (RecordEquality.equal yes)

theorem missing {xs : Leaves} (absent : p ∉ xs.map Prod.fst) : xs.lookup p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro x mem
  simp only [bne_iff_ne]
  exact fun eq => absent (List.mem_map.mpr ⟨x,mem,eq.symm⟩)

theorem complete (delta : d.prior.lookup p ≠ d.output.lookup p) : p ∈ changed d := by
  have names : p ∈ d.prior.map Prod.fst ∨ p ∈ d.output.map Prod.fst := by
    by_cases first : p ∈ d.prior.map Prod.fst
    · exact Or.inl first
    by_cases last : p ∈ d.output.map Prod.fst
    · exact Or.inr last
    exact False.elim (delta ((missing first).trans (missing last).symm))
  exact List.mem_filter.mpr ⟨by simpa using names,
    by simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun eq => delta (compared eq)⟩

theorem allFiles (admit : confined d allow = true)
    (delta : d.prior.lookup p ≠ d.output.lookup p) :
    ∃ a b, regular d.prior p = some a ∧ regular d.output p = some b ∧ allow p a b = true := by
  have step := List.all_eq_true.mp admit p (complete delta)
  simp only [permits,Option.any_eq_true] at step
  obtain ⟨a,prior,b,last,ok⟩ := step
  exact ⟨a,b,prior,last,ok⟩

theorem noDeletion (old : d.prior.lookup p = some x) (new : d.output.lookup p = none) :
    confined d allow = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,_,out,_⟩ := allFiles yes (p := p) (by simp [old,new])
  simp [regular,new] at out

theorem noAddition (old : d.prior.lookup p = none) (new : d.output.lookup p = some x) :
    confined d allow = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,_,pre,_⟩ := allFiles yes (p := p) (by simp [old,new])
  simp [regular,old] at pre

theorem unchanged {id : String} (valid : manifest d n v p file raw = some id) :
    id = LockEndpoint.identifier (.workspace n v (ScopeMaterial.path p)) ∧
    regular d.prior p = some file ∧ regular d.output p = some file := by
  simp [manifest,stable,guard,Option.bind_eq_some_iff] at valid
  obtain ⟨_,_,⟨rfl,m⟩,rfl⟩ := valid
  exact ⟨rfl,m⟩

theorem actual (ok : resolve r nodes a b = some d) :
    ∃ sources cat ts before after,
      nodes.mapM (ScopeMaterial.tree r) = some sources ∧
      TreeSplice.run r.hash true sources = some (cat,ts) ∧
      cat.lookup a = some before ∧ cat.lookup b = some after ∧
      before.conflicts = false ∧ after.conflicts = false ∧
      ts.lookup a = some d.prior ∧ ts.lookup b = some d.output := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,src,ct,ts,read,old,prior,now,post,⟨one,two⟩,_,first,_,last,rfl⟩ := ok
  exact ⟨_,_,_,_,_,src,read,prior,post,one,two,first,last⟩

#print axioms compared
#print axioms missing
#print axioms complete
#print axioms allFiles
#print axioms noDeletion
#print axioms noAddition
#print axioms unchanged
#print axioms actual

end Wvn.ResidualFiles
