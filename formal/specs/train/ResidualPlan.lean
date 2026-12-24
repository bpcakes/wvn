import RegeneratedCut
import TierThree

/- PS-MUT-LAND-01. The Check driver set, test paths, inline include
   targets and the bytes classified as prose are complete parser outputs.
   They remain distinct from the proof of path confinement. Cargo and
   Bun extraction must name the exact file pair being compared. -/
namespace Wvn.ResidualPlan
open RepositoryAccess (Path)
open ReceiptBytes (Artifact)
open RegeneratedCut (Rule allowed)
open ResidualFiles (Diff regular confined)
open SequenceWire (Digest)
open WireCbor (Data)

structure Workspace where
  node : ByteArray
  path : Path
  file : Artifact

def stable (d : Diff) (w : Workspace) : Option String := do
  let .workspace n v p ← LockWitness.decodeNode w.node | none
  guard (p = ScopeMaterial.path w.path ∧
    (w.path.getLast? = some "Cargo.toml" ∨ w.path.getLast? = some "package.json"))
  ResidualFiles.manifest d n v w.path w.file w.node

structure Lock where
  path : Path
  old : Artifact
  file : Artifact
  nodes : List Workspace
  graphs : List ByteArray

def formatIs (f : Nat) (bs : ByteArray) :=
  (LockWitness.read bs).any fun g => decide (g.format = f)

def proves (d : Diff) (f : Nat) (p : Path) (old file : Artifact) (w : Lock) :=
  decide (w.path = p ∧ w.old = old ∧ w.file = file) &&
    (w.nodes.all fun x => decide (x.path.getLast? = some (if f = 0 then "Cargo.toml" else "package.json"))) &&
    w.graphs.all (formatIs f) &&
    (w.nodes.mapM (stable d)).any fun names => LockWitness.check names w.graphs

structure Generator where
  policy : Rule
  outputs : List (String × Artifact)
  locks : List Lock
  isolation : Bool
  metadata : List Path

def safe (d : Diff) (p : Path) (a b : Artifact) (g : Generator) :=
  g.isolation && allowed g.policy g.outputs p b &&
    match g.policy.format with
    | none => decide (p ∈ g.metadata)
    | some f => g.locks.any (proves d f p a b)

structure Plan where
  enabled : Bool
  prose : List Path
  blocked : List Path
  irreversible : List Path
  jobs : List Generator

def prose (s : Plan) (p : Path) :=
  s.enabled && decide (p ∈ s.prose ∧ p ∉ s.blocked) && ProseGuard.permitted p

def permits (s : Plan) (d : Diff) (p : Path) (old file : Artifact) :=
  decide (p ∉ s.irreversible ∧ TierThree.fixed p = false) && (prose s p || s.jobs.any (safe d p old file))

def accepts (s : Plan) (d : Diff) := confined d (permits s d)

theorem manifest (hit : stable d w = some key) :
    ∃ n v, key = LockEndpoint.identifier (.workspace n v (ScopeMaterial.path w.path)) ∧
      regular d.prior w.path = some w.file ∧ regular d.output w.path = some w.file := by
  unfold stable at hit
  cases h : LockWitness.decodeNode w.node with
  | none => simp [h] at hit
  | some node =>
    cases node with
    | dependency n v u p => simp [h] at hit
    | workspace n v p =>
      simp [h,guard,Option.bind_eq_some_iff] at hit
      exact ⟨_,_,ResidualFiles.unchanged hit.2⟩

theorem protectedPath (ok : prose s p = true) :
    s.enabled = true ∧ p ∈ s.prose ∧ p ∉ s.blocked ∧
    (∀ x ∈ p, ProseGuard.restricted x = false) := by
  simp [prose,ProseGuard.permitted] at ok
  exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2,ok.2.2⟩

theorem signedOutputs (hit : safe d p a b g = true) :
    g.isolation = true ∧ RegeneratedCut.tier g.policy.format p = true ∧
    ScopeGlob.selected false g.policy.paths p = true ∧ (ScopeMaterial.path p,b) ∈ g.outputs := by
  have guard := (Bool.and_eq_true_iff.mp hit).1
  simpa [allowed,and_assoc] using guard

theorem tierTwo (hit : safe d p a b g = true) (format : g.policy.format = some f) :
    ∃ w ∈ g.locks, w.path = p ∧ w.old = a ∧ w.file = b ∧
      (∀ x ∈ w.nodes, x.path.getLast? = some (if f = 0 then "Cargo.toml" else "package.json")) ∧
      w.graphs.all (formatIs f) = true ∧ ∃ names,
        w.nodes.mapM (stable d) = some names ∧ LockWitness.check names w.graphs = true := by
  simpa only [format,List.any_eq_true,proves,Bool.and_eq_true,decide_eq_true_eq,
    Option.any_eq_true,and_assoc,List.all_eq_true] using (Bool.and_eq_true_iff.mp hit).2

theorem covered (hit : accepts s d = true) (delta : d.prior.lookup p ≠ d.output.lookup p) :
    p ∉ s.irreversible ∧ TierThree.fixed p = false ∧ ∃ a b, regular d.prior p = some a ∧ regular d.output p = some b ∧
    (prose s p = true ∨ ∃ g ∈ s.jobs, safe d p a b g = true) := by
  obtain ⟨a,b,old,file,pass⟩ := ResidualFiles.allFiles hit delta
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true] at pass
  exact ⟨pass.1.1,pass.1.2,a,b,old,file,pass.2⟩

theorem forbidden (hit : accepts s d = true) (irreversible : p ∈ s.irreversible) :
    d.prior.lookup p = d.output.lookup p :=
  Classical.byContradiction fun delta => (covered hit delta).1 irreversible

#print axioms manifest
#print axioms protectedPath
#print axioms signedOutputs
#print axioms tierTwo
#print axioms covered
#print axioms forbidden

end Wvn.ResidualPlan
