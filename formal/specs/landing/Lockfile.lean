import Approval
/- §7.1. A conservative Tier 2 interpretation over decoded file and graph
   facts. Each identity includes full package or edge data. Require a
   regular non-executable lockfile on both sides of any changed path.
   A malformed, ambiguous or incomplete parse cannot justify this witness. -/
namespace Wvn.Lockfile
open Approval Graph

inductive File where
  | regular (bytes : List UInt8) (executable : Bool)
  | link (target : List UInt8)
  | other
  deriving DecidableEq

inductive Node where
  | localPackage (name version manifestPath : Nat)
  | registry (name version uri : Nat) (checksum : List UInt8)
  | git (name version uri : Nat) (oid : Option Nat)
  | edge (parent child : Nat)

def pinned : Node → Prop
  | .registry _ _ _ sum => sum ≠ []
  | .git _ _ _ oid => oid ≠ none
  | .edge _ _ => True
  | .localPackage _ _ _ => False

structure Cut where
  old : Nat → Option File
  next : Nat → Option File
  declared : Nat → Prop
  node : Nat → Node
  currentBase : Nat → Prop
  approved : Nat → Prop
  approvedBase : Nat → Prop
  result : Nat → Prop
  manifest : Nat → Nat → Nat → Prop
  baseRoots : Nat → Prop
  depends : Nat → Nat → Prop

def regular (f : Option File) := ∃ bytes, f = some (.regular bytes false)

def locks (v : Cut) : Locks where
  changed path := v.old path ≠ v.next path
  declaredNonExecutableFile p := v.declared p ∧ regular (v.old p) ∧ regular (v.next p)
  localPackage i := v.result i ∧ ∃ n version p, v.node i = .localPackage n version p
  unmodifiedManifest i := ∀ n version p, v.node i = .localPackage n version p →
    v.manifest p n version ∧ v.old p = v.next p ∧ v.old p ≠ none
  externalOrEdge i := v.result i ∧ ¬∃ n version p, v.node i = .localPackage n version p
  pinnedOrEdge i := pinned (v.node i)
  base := v.currentBase
  approved := v.approved
  approvedBase := v.approvedBase
  requiredByBase := From v.depends v.baseRoots
  output := v.result

variable {v : Cut} {p i name version : Nat}

theorem confined (h : TierTwo (locks v)) (outside : ¬v.declared p) : v.old p = v.next p := by
  apply Classical.byContradiction
  intro changed
  exact outside (h.confinement _ changed).1

theorem modeChange (old : v.old p = some (.regular a false))
    (now : v.next p = some (.regular b true)) : ¬TierTwo (locks v) := by
  intro ok
  have diff : v.old p ≠ v.next p := by rw [old,now]; simp
  obtain ⟨_,bad⟩ := (ok.confinement _ diff).2.2
  simp [now] at bad

theorem localNode (h : TierTwo (locks v)) (item : v.result i)
    (node : v.node i = .localPackage name version p) :
    v.manifest p name version ∧ v.old p = v.next p ∧ v.old p ≠ none :=
  (h.packages i ⟨item,name,version,p,node⟩).1 name version p node

theorem localOrigin (h : TierTwo (locks v)) (item : v.result i)
    (node : v.node i = .localPackage name version p) :
    v.currentBase i ∨ v.approved i := (h.packages i ⟨item,name,version,p,node⟩).2

theorem sourcePinned (h : TierTwo (locks v)) (item : v.result i)
    (external : ¬∃ n version path, v.node i = .localPackage n version path) :
    pinned (v.node i) ∧ (v.currentBase i ∨ v.approved i) :=
  h.origin i ⟨item,external⟩

theorem unknownEdge {a b : Nat} (node : v.node i = .edge a b)
    (present : v.result i) (notBase : ¬v.currentBase i) (notApproved : ¬v.approved i) :
    ¬TierTwo (locks v) := by
  intro ok
  exact (sourcePinned ok present (by simp [node])).2.elim notBase notApproved

theorem requiredRemoval (h : TierTwo (locks v)) (was : v.approvedBase i)
    (removed : ¬v.approved i) (restored : v.result i) : From v.depends v.baseRoots i :=
  Classical.byContradiction (fun notNeeded => h.removals _ was removed notNeeded restored)

theorem droppedUpgrade (upgrade : v.approved i) (new : ¬v.approvedBase i)
    (missing : ¬v.result i) : ¬TierTwo (locks v) :=
  fun ok => missing (ok.additions i upgrade new)

-- A nonempty changed lockfile and any number of unchanged local packages.
def localCut (count : Nat) : Cut where
  old path := if path = 0 then some (.regular [1] false) else some (.regular [2] false)
  next _ := some (.regular [2] false)
  declared p := p = 0
  node i := .localPackage i 1 (i+1)
  currentBase _ := False
  approved i := i < count
  approvedBase _ := False
  result i := i < count
  manifest path n version := path = n + 1 ∧ version = 1
  baseRoots _ := False
  depends _ _ := False

theorem locals (count : Nat) : TierTwo (locks (localCut count)) ∧
    (locks (localCut count)).changed 0 := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,by simp [locks,localCut]⟩
  · intro p changed
    by_cases zero : p = 0
    · simp [locks,localCut,regular,zero]
    · simp [locks,localCut,zero] at changed
  · intro i hit
    refine ⟨?_,Or.inr hit.1⟩
    intro n version path found
    simp [localCut] at found
    obtain ⟨rfl,rfl,rfl⟩ := found
    simp [localCut]
  · intro i h
    exact False.elim (h.2 ⟨i,1,i+1,rfl⟩)
  · exact fun _ a _ => a
  · exact fun _ was => False.elim was

#print axioms confined
#print axioms modeChange
#print axioms localNode
#print axioms localOrigin
#print axioms sourcePinned
#print axioms unknownEdge
#print axioms requiredRemoval
#print axioms droppedUpgrade
#print axioms locals

end Wvn.Lockfile
