import RestackTrees
import MarkdownGuard
import QualifiedLanding
import ResidualPlan
/- PS-MUT-LAND-01. The residual is the actual difference between the
   recomputed projected Tree and the candidate. A prose classification
   is derived from both authenticated files. Take the union of driver
   paths across the supplied policies, including non-selected Checks. -/
namespace Wvn.CarryAudit
open SequenceWire (Digest)
open RepositoryAccess (Path)
open EvidenceClosure (Reader opened)
open ResidualFiles (Diff)
open ReceiptBytes (Artifact)
open PolicyConfiguration (Check Config)
open ResidualPlan (Generator)
open WireCbor (Data)

def driver : Data × Data → Option Path
  | (.text path,_) => RepoPath.normalized path.toUTF8
  | _ => none

def paths (r : Reader) (key : Digest) : Option (List Path) := do
  let value ← RecordCbor.decode (← opened r key 11)
  let .array [_,_,_,_,_,_,_,.map rows,_,_,_] := value | none
  rows.mapM driver

def drivers (r : Reader) (cfg : Config) : Option (List Path) := do
  return (← cfg.checks.mapM fun check => paths r check.spec).flatten

def enabled (cfg : Config) (branch : String) : Bool :=
  (PolicyConfiguration.lookup cfg.branches branch).any
    (RegeneratedCut.onBranch "ast:markdown_docs_only")

def unchanged (d : Diff) :=
  (ResidualFiles.changed d).all fun p =>
    decide (p.getLast? ≠ some "Cargo.toml" ∧ p.getLast? ≠ some "package.json")

structure Permissions where
  prose : Bool
  protectedPaths : List Path
  effects : List TierThree.Fact
  generators : List Generator

def prose (r : Reader) (rules : Permissions) (p : Path) (before after : Artifact) :=
  rules.prose && ((RestackTrees.readable r before).any fun x =>
    (RestackTrees.readable r after).any fun y =>
      MarkdownGuard.allowed (decide (p ∈ rules.protectedPaths)) p x y)

def allowed (r : Reader) (rules : Permissions) (d : Diff) (p : Path) (a b : Artifact) :=
  decide (TierThree.decidePath rules.effects p = .eligible) && (prose r rules p a b ||
    (unchanged d && rules.generators.any (ResidualPlan.safe d p a b)))

def accept (r : Reader) (rules : Permissions) (d : Diff) :=
  TierThree.complete rules.effects && ResidualFiles.confined d (allowed r rules d)

-- A clean projection with no residual paths still requires an
-- identification for every potentially executed external operation.
theorem complete (ok : accept r rules d = true)
    (dispatch : TierThree.Fact.dispatch op origin ∈ rules.effects)
    (possible : TierThree.Fact.never origin ∉ rules.effects) :
    ∃ p, TierThree.Fact.state p (some op) ∈ rules.effects :=
  TierThree.linked (Bool.and_eq_true_iff.mp ok).1 dispatch possible

structure Roots where
  base : Option Digest
  approved : Digest
  onto : Option Digest
  projected : Digest
  candidate : Digest

def compare (r : Reader) (ts : TreeSplice.Trees) (x : Roots) : Option Diff := do
  let f ← RestackTrees.project r ts x.base x.approved x.onto x.projected
  return ⟨f.projected,← ts.lookup x.candidate⟩

def docs (r : Reader) (ids : List Digest) (x : Roots) (branch : String) (key : Digest)
    (protectedPaths : List Path) : Option Diff := do
  let trees ← SubmitCatalog.trees r ids
  let d ← compare r trees x
  let cfg ← QualifiedLanding.effective r trees branch x.candidate key
  let deny ← drivers r cfg
  guard (accept r ⟨enabled cfg branch,deny ++ protectedPaths,[],[]⟩ d)
  return d

theorem protectedDriver (ok : drivers r cfg = some ps) (entry : c ∈ cfg.checks) :
    ∃ qs, paths r c.spec = some qs ∧ ∀ p ∈ qs, p ∈ ps := by
  simp [drivers,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,read,rfl⟩ := ok
  obtain ⟨qs,mem,hit⟩ := EvidenceClosure.allInputs read entry
  exact ⟨qs,hit,fun _ present => List.mem_flatten.mpr ⟨qs,mem,present⟩⟩

theorem preserved (ok : prose r rules p a b = true) :
    rules.prose = true ∧ p ∉ rules.protectedPaths ∧ ProseGuard.permitted p = true ∧
    ∃ x y, RestackTrees.readable r a = some x ∧ RestackTrees.readable r b = some y ∧
      MarkdownGuard.blocks x = MarkdownGuard.blocks y := by
  simp only [prose,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨enabled',x,h,y,j,k⟩ := ok
  obtain ⟨no,path,eq⟩ := MarkdownGuard.unchanged k
  exact ⟨enabled',of_decide_eq_false no,path,x,y,h,j,eq⟩

theorem manifest (ok : unchanged d = true)
    (named : p.getLast? = some "Cargo.toml" ∨ p.getLast? = some "package.json") :
    d.prior.lookup p = d.output.lookup p := by
  apply Classical.byContradiction
  intro delta
  have guard := of_decide_eq_true (List.all_eq_true.mp ok _ (ResidualFiles.complete delta))
  exact named.elim guard.1 guard.2

theorem covered (ok : accept r rules d = true) (delta : d.prior.lookup p ≠ d.output.lookup p) :
    TierThree.decidePath rules.effects p = .eligible ∧ ∃ a b,
      ResidualFiles.regular d.prior p = some a ∧ ResidualFiles.regular d.output p = some b ∧
      (prose r rules p a b = true ∨ (unchanged d = true ∧
        ∃ g ∈ rules.generators, ResidualPlan.safe d p a b g = true)) := by
  obtain ⟨a,b,old,file,allowed'⟩ := ResidualFiles.allFiles (Bool.and_eq_true_iff.mp ok).2 delta
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true] at allowed'
  exact ⟨allowed'.1,a,b,old,file,allowed'.2⟩

theorem tied (ok : compare r ts x = some d) :
    ts.lookup x.candidate = some d.output ∧ ts.lookup x.projected = some d.prior ∧
    ∃ f, f.projected = d.prior ∧
      RestackTrees.project r ts x.base x.approved x.onto x.projected = some f := by
  simp [compare,Option.bind_eq_some_iff] at ok
  obtain ⟨f,h,out,l,rfl⟩ := ok
  exact ⟨l,(RestackTrees.bound h).2.2.2.1,f,rfl,h⟩

theorem verified (ok : docs r ids x branch key protectedPaths = some d)
    (delta : d.prior.lookup p ≠ d.output.lookup p) :
    ∃ trees cfg deny a b, SubmitCatalog.trees r ids = some trees ∧
      compare r trees x = some d ∧ QualifiedLanding.effective r trees branch x.candidate key = some cfg ∧
      drivers r cfg = some deny ∧ ResidualFiles.regular d.prior p = some a ∧
      ResidualFiles.regular d.output p = some b ∧
      prose r ⟨enabled cfg branch,deny ++ protectedPaths,[],[]⟩ p a b = true := by
  simp [docs,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ts,trees,_,cmp,cfg,read,deny,checked,accepted,rfl⟩ := ok
  obtain ⟨_,a,b,old,new,yes⟩ := covered accepted delta
  exact ⟨ts,cfg,deny,a,b,trees,cmp,read,checked,old,new,by simpa using yes⟩

#print axioms complete
#print axioms protectedDriver
#print axioms preserved
#print axioms manifest
#print axioms covered
#print axioms tied
#print axioms verified

end Wvn.CarryAudit
