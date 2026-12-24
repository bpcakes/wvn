import StorageSafety
/- §3.2. Logical references after canonical decoding. The decoder must
   validate kinds, unique names, bounds and a decreasing dependency rank.
   A submodule refers to an external Git object. Symlinks are data and are
   not traversed. A Conflict preserves its optional base and all sides. -/
namespace Wvn.Merkle
open Graph Store

inductive Target where
  | file (blob : Nat) (executable : Bool) (size : Nat)
  | dir (tree : Nat)
  | symlink (bytes : List UInt8)
  | submodule (gitObject : Nat)

inductive Entry where
  | resolved (value : Target)
  | conflict (base : Option Target) (sides : List Target)

def targets : Entry → List Target
  | .resolved x => [x]
  | .conflict base sides => base.toList ++ sides

def reference : Target → Option Nat
  | .file id _ _ | .dir id => some id
  | .symlink _ | .submodule _ => none

inductive Node where
  | tree (entries : List (Nat × Entry))
  | large (manifest : Nat)
  | manifest (chunks : List Nat)
  | frame (dictionary : Option Nat)

def children : Node → List Nat
  | .tree xs => xs.flatMap (fun x => (targets x.2).filterMap reference)
  | .large m => [m]
  | .manifest cs => cs
  | .frame d => d.toList

def Edge (catalog : Nat → Node) (a b : Nat) := b ∈ children (catalog a)

variable {cat : Nat → Node} {r b : Nat}

theorem conflictMember {name : Nat} {xs : List (Nat × Entry)} {base : Option Target}
    {sides : List Target} {value : Target} (tree : cat r = .tree xs)
    (entry : (name, .conflict base sides) ∈ xs)
    (present : base = some value ∨ value ∈ sides) (ref : reference value = some b) :
    Edge cat r b := by
  unfold Edge
  rw [tree]
  refine List.mem_flatMap.mpr ⟨_,entry,List.mem_filterMap.mpr ⟨value,?_,ref⟩⟩
  apply List.mem_append.mpr
  rcases present with eq | side
  · subst base
    exact .inl (.head _)
  · exact .inr side

theorem dataChain {manifest chunk dictionary : Nat} {chunks : List Nat}
    (reached : Reach (Edge cat) r b) (blob : cat b = .large manifest)
    (index : cat manifest = .manifest chunks) (has : chunk ∈ chunks)
    (frame : cat chunk = .frame (some dictionary)) : Reach (Edge cat) r dictionary := by
  have a : Edge cat b manifest := by simp [Edge,blob,children]
  have c : Edge cat manifest chunk := by simpa [Edge,index,children] using has
  have d : Edge cat chunk dictionary := by simp [Edge,frame,children]
  exact .edge (.edge (.edge reached a) c) d

-- A single propagation theorem applies independently to has_conflicts and
-- has_submodules. The local predicate describes the current entry kind.
def Rolled (child : Nat → Nat → Prop) (localFlag flag : Nat → Prop) :=
  ∀ x, flag x ↔ localFlag x ∨ ∃ y, child x y ∧ flag y

theorem exactFlag {child : Nat → Nat → Prop} {localFlag flag : Nat → Prop}
    (rank : Nat → Nat) (smaller : ∀ a b, child a b → rank b < rank a)
    (rule : Rolled child localFlag flag) (root : Nat) :
    flag root ↔ ∃ x, Reach child root x ∧ localFlag x := by
  constructor
  · have forward : ∀ n r, rank r = n → flag r → ∃ x, Reach child r x ∧ localFlag x := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro r size set
        rcases (rule r).mp set with direct | ⟨a,step,more⟩
        · exact ⟨r,.root,direct⟩
        · obtain ⟨x,path,localHit⟩ := ih (rank a) (size ▸ smaller r a step) a rfl more
          exact ⟨x,Graph.trans (.edge .root step) path,localHit⟩
    exact forward _ root rfl
  · rintro ⟨x,path,direct⟩
    have up : ∀ y, Reach child root y → flag y → flag root := by
      intro y p
      induction p with
      | root => exact id
      | edge _ step ih => exact fun flagged => ih ((rule _).mpr (.inr ⟨_,step,flagged⟩))
    exact up x path ((rule x).mpr (.inl direct))

theorem readableDictionary {P : Type} {inside : P → Nat → Prop}
    {s : World Nat P} (run : History (Edge cat) inside s)
    (published : s.idx.roots r) {manifest chunk dictionary : Nat} {chunks : List Nat}
    (reached : Reach (Edge cat) r b) (blob : cat b = .large manifest)
    (index : cat manifest = .manifest chunks) (has : chunk ∈ chunks)
    (frame : cat chunk = .frame (some dictionary)) : ReadableAt inside s dictionary :=
  readable run (.inl ⟨r,published,dataChain reached blob index has frame⟩)

#print axioms conflictMember
#print axioms dataChain
#print axioms exactFlag
#print axioms readableDictionary
end Wvn.Merkle
