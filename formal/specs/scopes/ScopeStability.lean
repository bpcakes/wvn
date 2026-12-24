import ScopeInputs
import ScopeGlob

/- PS-MUT-QUE-01. Directory membership is a read dependency even
   when a sibling's payload is outside the selected scope. Two checks
   may read the same listing. Adding or removing a name writes it. -/
namespace Wvn.ScopeStability
open ScopeInputs

structure WriteSet where
  contents : Nat → Bool
  listings : Nat → Bool

def tracks (w : WriteSet) (a b : Tree) :=
  (∀ p, a.entries p ≠ b.entries p → w.contents p = true) ∧
  (∀ p, a.members p ≠ b.members p → w.listings p = true)

def preserves (s : Selection) (w : WriteSet) :=
  (∀ p, s.files p = true → w.contents p = false) ∧
  (∀ p, s.directories p = true → w.listings p = false)

theorem stable (edits : tracks w a b) (safe : preserves s w) :
    preimage a s = preimage b s := by
  apply Prod.ext
  · funext p
    by_cases pick : s.files p = true
    · have h : a.entries p = b.entries p := by
        apply Classical.byContradiction
        intro changed
        exact Bool.false_ne_true ((safe.1 p pick).symm.trans (edits.1 p changed))
      simp [preimage,restrict,pick,h]
    · simp [preimage,restrict,pick]
  · funext p
    by_cases pick : s.directories p = true
    · have h : a.members p = b.members p := by
        apply Classical.byContradiction
        intro changed
        exact Bool.false_ne_true ((safe.2 p pick).symm.trans (edits.2 p changed))
      simp [preimage,pick,h]
    · simp [preimage,pick]

def scopeA : Selection := ⟨(· == 1), (· == 0)⟩
def scopeB : Selection := ⟨(· == 2), (· == 0)⟩
def addSibling : WriteSet := ⟨(· == 2), (· == 0)⟩
def changeSibling : WriteSet := ⟨(· == 2), fun _ => false⟩
def tree (hasB : Bool) : Tree :=
  ⟨fun i => if i = 1 then some (.file [0] false)
            else if i = 2 ∧ hasB then some (.file [1] false) else none,
   fun i => if i = 0 then if hasB then [1,2] else [1] else []⟩

theorem leafDisjoint : ∀ i, scopeA.files i = true → scopeB.files i = false := by
  simp [scopeA,scopeB]

theorem listingSensitive : tracks addSibling (tree false) (tree true) ∧
    ¬ preserves scopeA addSibling ∧
    preimage (tree false) scopeA ≠ preimage (tree true) scopeA := by
  refine ⟨⟨?_,?_⟩,fun h => Bool.false_ne_true (h.2 0 rfl).symm,?_⟩
  · intro p h
    by_cases k : p = 2
    · simp [addSibling,k]
    · exact False.elim (h (by simp [tree,k]))
  · intro p h
    by_cases k : p = 0
    · simp [addSibling,k]
    · exact False.elim (h (by simp [tree,k]))
  · exact newMember (p := 0) rfl (by decide)

theorem dataOnly : preserves scopeA changeSibling := by
  simp [preserves,scopeA,changeSibling]

theorem bothReadRoot {s t : Selection} (a : s.directories 0 = true) (b : t.directories 0 = true) :
    ¬ (∀ i, s.directories i = true → t.directories i = false) := by
  intro disjoint
  exact Bool.false_ne_true ((disjoint 0 a).symm.trans b)

#print axioms stable
#print axioms leafDisjoint
#print axioms listingSensitive
#print axioms dataOnly
#print axioms bothReadRoot

end Wvn.ScopeStability
