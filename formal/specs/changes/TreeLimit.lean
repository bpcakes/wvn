import TreeCatalog

/- PS-WIRE-TREE-01. Three stored Trees, 256 children at each of
   two levels and sixteen 48-byte symlinks in the shared innermost
   directory. The charge includes every occurrence of each full name.
   The charge includes 32 bytes for every directory. -/
namespace Wvn.TreeLimit
open TreeExpansion

def times (n : Nat) (x : Size) : Size :=
  ⟨n*x.files,n*x.dirs,if n = 0 then 0 else x.span,n*x.charged⟩

theorem repeated (x s : Size) (n : Nat) :
    (List.replicate n x).foldl add s = add s (times n x) := by
  induction n generalizing s with
  | zero => simp [times,add]
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp only [add,times,Nat.succ_mul, Nat.succ_ne_zero,if_false]
    split <;> simp only [Size.mk.injEq] <;> omega

def inner := add root (times 16 (leaf 3 80))
def middle (n : Nat) := add root (times 256 (under n inner))
def summary (n : Nat) := add root (times 256 (under 2 (middle n)))

theorem dimensions : (summary 147).files = 1048576 ∧
    (summary 147).dirs = 65793 ∧ (summary 147).span = 154 ∧
    (summary 147).charged = 1024 + 65536*(18*147+1443) + 32*65793 := by decide

theorem admits : fold root (List.replicate 256 (under 2 (middle 145))) = some (summary 145) := by
  exact (counted _ _).mpr ⟨repeated _ _ _,by decide⟩

theorem charged : (summary 145).charged = 267723808 ∧
    (summary 146).charged = 268903456 ∧
    (summary 147).charged = 270083104 ∧
    (summary 145).charged ≤ 268435456 ∧
    268435456 < (summary 146).charged := by decide

theorem over : ¬ fits (summary 146) ∧ ¬ fits (summary 147) := by decide

-- The two sides of the limit are reachable by changing only the length
-- of a directory name in a repeated subtree. Every directory is charged
-- once per occurrence, including the root.
theorem directories :
    (summary n).charged = 1024 + 65536*(18*n+1443) + 32*(summary n).dirs := by
  simp only [summary,middle,inner,add,times,under,root,leaf,prefixCost]
  rw [Nat.mul_comm (n+1)]
  omega

#print axioms repeated
#print axioms dimensions
#print axioms admits
#print axioms charged
#print axioms over
#print axioms directories

end Wvn.TreeLimit
