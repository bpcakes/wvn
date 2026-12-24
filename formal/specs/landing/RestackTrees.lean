import MyersBudget
import ResidualFiles
/- PS-MUT-LAND-01. Compare the union of paths from four authenticated
   Trees. Unequal edits on both sides must be files, agree on mode and
   project to exactly the repeated ordered merge. Projection has no
   dependency on the provisional workspace or on a parser. -/
namespace Wvn.RestackTrees
open TextLines (Raw)
open TreeSplice (Leaves Trees)
open SequenceWire (Digest)
open RepositoryAccess (Path)
open EvidenceClosure (Reader closure checkedFile)
open WireCbor (Data)
open ResidualFiles (same)
open ReceiptBytes (Artifact)

def readable (r : Reader) (file : Artifact) : Option Raw := do
  let _ ← closure r file
  return (← checkedFile r file).data.toList

def content (r : Reader) : Option Data → Option (Bool × Raw)
  | some (.array [.nat 0,.array [b,t,.flag chunk,.flag mode,.nat n]]) => do
    guard (chunk = false ∧ n ≤ 262144)
    let a : Artifact := ⟨← Digest.read b,← Digest.read t,chunk,n⟩
    return (mode,← readable r a)
  | _ => none

theorem whole (ok : content r
    (some (.array [.nat 0,.array [b,t,.flag chunk,.flag mode,.nat n]])) = some pair) :
    chunk = false ∧ n ≤ 262144 := by
  simp [content,guard,Option.bind_eq_some_iff] at ok
  exact ok.1

def repeatMerge (r : Reader) (base approved onto projected : Option Data) :=
  (content r base).any fun b =>
  (content r approved).any fun a =>
  (content r onto).any fun t =>
  (content r projected).any fun p =>
    decide (b.1 = a.1 ∧ a.1 = t.1 ∧ t.1 = p.1 ∧
      MyersBudget.decision b.2 a.2 t.2 = some p.2)

def correct (r : Reader) (base approved onto projected : Option Data) :=
  if same onto base then same projected approved
  else if same approved base then same projected onto
  else if same approved onto then same projected approved
  else repeatMerge r base approved onto projected

structure Four where
  base : Leaves
  approved : Leaves
  onto : Leaves
  projected : Leaves

def atPath (r : Reader) (f : Four) (p : Path) :=
  correct r (f.base.lookup p) (f.approved.lookup p) (f.onto.lookup p) (f.projected.lookup p)

def paths (f : Four) :=
  f.base.map Prod.fst ++ f.approved.map Prod.fst ++ f.onto.map Prod.fst ++ f.projected.map Prod.fst

def all (r : Reader) (f : Four) := (paths f).all (atPath r f)

def root (ts : Trees) : Option Digest → Option Leaves
  | none => some []
  | some d => ts.lookup d

def project (r : Reader) (ts : Trees) (base : Option Digest) (approved : Digest)
    (onto : Option Digest) (projected : Digest) : Option Four := do
  let f : Four := ⟨← root ts base,← ts.lookup approved,← root ts onto,← ts.lookup projected⟩
  guard (all r f)
  return f

theorem material (ok : readable r a = some raw) : ∃ members bs,
    closure r a = some members ∧ checkedFile r a = some bs ∧ bs.data.toList = raw := by
  simp [readable,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨m,c⟩,b,file,e⟩ := ok
  exact ⟨m,b,c,file,e⟩

theorem live (ok : readable r a = some raw) :
    a.blob ∉ r.removed ∧ raw.length = a.size ∧
    r.hash a.blob.alg (PackLookup.buf raw) = some a.blob.bytes := by
  obtain ⟨_,bs,h,file,rfl⟩ := material ok
  obtain ⟨_,_,hit,_⟩ := EvidenceClosure.footprintComplete h
  obtain ⟨clear,_,b,read,length,hash⟩ := EvidenceClosure.shallow hit
  cases Option.some.inj (read.symm.trans file)
  cases bs
  exact ⟨clear,by simpa [ByteArray.size] using length,by simpa [PackLookup.buf] using hash⟩

theorem total (ok : all r f = true) (p : Path) : atPath r f p = true := by
  by_cases mem : p ∈ paths f
  · exact List.all_eq_true.mp ok _ mem
  simp only [paths,List.mem_append,not_or] at mem
  simp [atPath,ResidualFiles.missing mem.1.1.1,ResidualFiles.missing mem.1.1.2,
    ResidualFiles.missing mem.1.2,ResidualFiles.missing mem.2,correct,same]

theorem unchangedTarget (ok : correct r b a t p = true) (sameBase : same t b = true) : p = a := by
  simp only [correct,sameBase,ite_true] at ok
  exact ResidualFiles.compared ok

theorem untouched (ok : correct r b a t p = true) (sameBase : same a b = true) : p = t := by
  by_cases h : same t b = true
  · exact (unchangedTarget ok h).trans ((ResidualFiles.compared sameBase).trans
      (ResidualFiles.compared h).symm)
  simp [correct,h,sameBase] at ok
  exact ResidualFiles.compared ok

theorem both (ok : correct r b a t p = true) (cb : a ≠ b) (tb : t ≠ b) (different : a ≠ t) :
    ∃ mode x y z out, content r b = some (mode,x) ∧ content r a = some (mode,y) ∧
      content r t = some (mode,z) ∧ content r p = some (mode,out) ∧
      MyersBudget.decision x y z = some out ∧ LineMerge.merge x y z = some out := by
  have h₁ := mt (@ResidualFiles.compared a b) cb
  have h₂ := mt (@ResidualFiles.compared t b) tb
  have h₃ := mt (@ResidualFiles.compared a t) different
  simp only [correct,if_neg h₁,if_neg h₂,if_neg h₃,repeatMerge,Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨m,x⟩,h,⟨n,y⟩,j,⟨o,z⟩,k,⟨q,out⟩,l,E,F,G,res⟩ := ok
  dsimp only at E F G
  subst n o q
  exact ⟨_,_,_,_,_,h,j,k,l,res,(MyersBudget.refinesMerge res).1⟩

theorem bound (ok : project r ts b a t p = some f) :
    root ts b = some f.base ∧ ts.lookup a = some f.approved ∧
    root ts t = some f.onto ∧ ts.lookup p = some f.projected ∧ ∀ path, atPath r f path = true := by
  simp [project,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,h,y,i,z,j,o,k,yes,rfl⟩ := ok
  exact ⟨h,i,j,k,total yes⟩

#print axioms whole
#print axioms material
#print axioms live
#print axioms total
#print axioms unchangedTarget
#print axioms untouched
#print axioms both
#print axioms bound

end Wvn.RestackTrees
