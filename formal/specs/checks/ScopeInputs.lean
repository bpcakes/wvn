import Evidence
/- §6.1–2. Structured preimages, before a staging codec or digest is
   applied. Names are canonical path IDs. Directory listings affect
   identity without forcing a sibling file into the staged projection. -/
namespace Wvn.ScopeInputs
open Evidence
inductive Entry where
  | file (bytes : List UInt8) (executable : Bool)
  | link (target : List UInt8)
  | directory
  | submodule (gitObject : Nat)

abbrev Paths := Nat → Option Entry
structure Tree where
  entries : Paths
  members : Nat → List Nat

structure Selection where
  files : Nat → Bool
  directories : Nat → Bool

def restrict (source : Paths) (keep : Nat → Bool) : Paths :=
  fun i => if keep i then source i else none

def preimage (t : Tree) (scope : Selection) :=
  (restrict t.entries scope.files,
   fun i => if scope.directories i then some (t.members i) else none)

variable {a b : Tree} {scope : Selection} {p : Nat}

theorem changedEntry (inScope : scope.files p = true) (different : a.entries p ≠ b.entries p) :
    preimage a scope ≠ preimage b scope := by
  intro eq
  have item := congrArg (fun x => x.1 p) eq
  exact different (by simpa [preimage,restrict,inScope] using item)

theorem newMember (listed : scope.directories p = true) (different : a.members p ≠ b.members p) :
    preimage a scope ≠ preimage b scope := by
  intro eq
  have item := congrArg (fun x => x.2 p) eq
  exact different (by simpa [preimage,listed] using item)

theorem rawBytes {x y : List UInt8} {mode : Bool} (changed : x ≠ y) :
    Entry.file x mode ≠ Entry.file y mode ∧ Entry.link x ≠ Entry.link y ∧
    Entry.file x true ≠ Entry.file x false := by simp [changed]

inductive Region where
  | work | base | driver | gitCandidate | gitBase

structure Spec where
  scope : Selection
  diffRelative : Bool
  gitBundle : Bool
  drivers : Nat → Bool

def staging (spec : Spec) (candidate base policy : Tree) : Region → Paths
  | .work => restrict candidate.entries spec.scope.files
  | .base => if spec.diffRelative then restrict base.entries spec.scope.files else fun _ => none
  | .driver => restrict policy.entries spec.drivers
  | .gitCandidate => if spec.gitBundle && spec.diffRelative then
      restrict candidate.entries spec.scope.files else fun _ => none
  | .gitBase => if spec.gitBundle && spec.diffRelative then
      restrict base.entries spec.scope.files else fun _ => none

variable {spec : Spec} {policy : Tree}

theorem projectedOnly (outside : spec.scope.files p = false) :
    staging spec a b policy .work p = none ∧ staging spec a b policy .base p = none ∧
    staging spec a b policy .gitCandidate p = none ∧ staging spec a b policy .gitBase p = none := by
  simp [staging]
  split <;> split <;> simp [restrict,outside]

theorem sameBundle (git : spec.gitBundle = true) (rel : spec.diffRelative = true) :
    staging spec a b policy .gitCandidate = staging spec a b policy .work ∧
    staging spec a b policy .gitBase = staging spec a b policy .base := by simp [staging,git,rel]

theorem driverBound (pinned : spec.drivers p = true) (policy : Tree) :
    staging spec a b policy .driver p = policy.entries p := by simp [staging,restrict,pinned]

theorem noninterference {candidate base policy' : Tree}
    (work : preimage a spec.scope = preimage candidate spec.scope)
    (prior : preimage b spec.scope = preimage base spec.scope)
    (scripts : restrict policy.entries spec.drivers = restrict policy'.entries spec.drivers) :
    staging spec a b policy = staging spec candidate base policy' := by
  have wx := congrArg Prod.fst work
  have bx := congrArg Prod.fst prior
  simp only [preimage] at wx bx
  funext region
  cases region <;> simp [staging,wx,bx,scripts]

#print axioms changedEntry
#print axioms newMember
#print axioms rawBytes
#print axioms projectedOnly
#print axioms sameBundle
#print axioms driverBound
#print axioms noninterference

end Wvn.ScopeInputs
