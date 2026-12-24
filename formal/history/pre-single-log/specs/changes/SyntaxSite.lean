import MergeSearch
/- sharded MUT-DER-01. Executable predicate on three parsed binding tables.
   Keys are resolved names (local names for imports). Values identify
   complete units with attached attributes, modifiers and comments.
   The parser must supply the category and context facts. -/
namespace Wvn.SyntaxSite
open MergeSearch

abbrev Bindings := List (Nat × Nat)

structure Input where
  category : Construct
  parsed : Bool
  sameContainer : Bool
  existing : Bool
  modifiers : Bool
  outsideMacro : Bool
  noGlob : Bool
  before : List Nat
  leftOrder : List Nat
  rightOrder : List Nat
  base : Bindings
  left : Bindings
  right : Bindings

def keys (xs : Bindings) := xs.map Prod.fst

def names (s : Input) := keys s.base ++ keys s.left ++ keys s.right

def clean (s : Input) :=
  decide ((keys s.base).Nodup ∧ (keys s.left).Nodup ∧ (keys s.right).Nodup)

def site (s : Input) : Site :=
  ⟨s.category,s.sameContainer,s.existing,clean s,s.modifiers,s.outsideMacro,s.noGlob⟩

def admissible (s : Input) := clean s && match s.category with
  | .json | .toml => s.sameContainer
  | .rustItem => s.outsideMacro && s.modifiers
  | .rustUse => s.noGlob
  | .importSpecifier => s.existing && s.sameContainer && s.modifiers
  | _ => false

theorem grammar (s : Input) : admissible s = true ↔ eligible (site s) := by
  cases h : s.category <;> simp [admissible,eligible,site,h] <;> grind

def changed (a b : Bindings) (k : Nat) := a.lookup k ≠ b.lookup k

theorem occurs (h : changed a b k) : k ∈ keys a ∨ k ∈ keys b := by
  have empty (xs : Bindings) (absent : k ∉ keys xs) : xs.lookup k = none := by
    induction xs with
    | nil => rfl
    | cons hd tail ih =>
      obtain ⟨n,x⟩ := hd
      simp [keys] at absent
      have ne : (k == n) = false := by simp [absent.1]
      simp [List.lookup,ne,ih (by simpa [keys] using absent.2)]
  by_cases left : k ∈ keys a
  · exact .inl left
  by_cases right : k ∈ keys b
  · exact .inr right
  exact False.elim (h ((empty _ left).trans (empty _ right).symm))

def disjoint (s : Input) := (names s).all fun k =>
  decide (s.base.lookup k = s.left.lookup k ∨ s.base.lookup k = s.right.lookup k)

theorem separate (s : Input) :
    disjoint s = true ↔ ∀ k, changed s.base s.left k → ¬changed s.base s.right k := by
  simp only [disjoint,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test k same other
    have mem : k ∈ names s := by
      have := occurs same
      exact List.mem_append_left _ (List.mem_append.mpr this)
    exact other ((test k mem).resolve_left same)
  · intro ok k _
    by_cases left : s.base.lookup k = s.left.lookup k
    · exact .inl left
    · exact .inr (Classical.byContradiction (ok k left))

def stable (s : Input) :=
  s.parsed && decide (s.before = s.leftOrder ∧ s.before = s.rightOrder)

def allow (s : Input) := stable s && admissible s && disjoint s

def original (s : Input) : Snapshot := ⟨s.base.lookup, s.before⟩

noncomputable def combine (s : Input) :=
  if stable s then merge (site s) (original s) s.left.lookup s.right.lookup
    (changed s.base s.left) (changed s.base s.right) else none

theorem exact (s : Input) : allow s = true ↔ (combine s).isSome = true := by
  simp only [allow,Bool.and_eq_true,grammar,separate]
  unfold combine merge
  split
  · split <;> simp_all <;> grind
  · simp_all

theorem sameKeyRejected (left : changed s.base s.left k) (right : changed s.base s.right k) :
    allow s = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact (separate s).mp (Bool.and_eq_true_iff.mp allowed).2 k left right

theorem preserved (ok : combine s = some out) :
    s.parsed = true ∧ (keys s.base).Nodup ∧ (keys s.left).Nodup ∧ (keys s.right).Nodup ∧
    out.ordered = s.before ∧ s.before = s.leftOrder ∧ s.before = s.rightOrder ∧
    ∀ k, (changed s.base s.left k → out.bindings k = s.left.lookup k) ∧
      (changed s.base s.right k → out.bindings k = s.right.lookup k) ∧
      (¬changed s.base s.left k → ¬changed s.base s.right k → out.bindings k = s.base.lookup k) := by
  have accepted := (exact s).mpr (by simp [ok])
  have noDuplicates := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp accepted).1).2).1
  simp only [clean,decide_eq_true_eq] at noDuplicates
  unfold combine at ok
  split at ok
  · rename_i good
    obtain ⟨_,order,_,each⟩ := orderSafe ok
    simp [stable] at good
    exact ⟨good.1,noDuplicates.1,noDuplicates.2.1,noDuplicates.2.2,order,good.2.1,good.2.2,each⟩
  · contradiction

#print axioms grammar
#print axioms occurs
#print axioms separate
#print axioms exact
#print axioms sameKeyRejected
#print axioms preserved
end Wvn.SyntaxSite
