import ScopePaging
/- PS-WIRE-TREE-01. A directory contributes one directory and zero leaves.
   Each incoming edge contributes the child's entire summary once, even
   if its TreeId was resolved earlier. The bound is on occurrences. The
   count of unique Tree objects is irrelevant to the page payload limit. -/
namespace Wvn.TreeExpansion

structure Size where
  files : Nat
  dirs : Nat
  span : Nat
  charged : Nat
  deriving DecidableEq

def zero : Size := ⟨0,0,0,0⟩
def root : Size := ⟨0,1,0,32⟩
def leaf (n overhead : Nat) : Size := ⟨1,0,n,2*n+overhead⟩
-- Each directory pays 32 bytes at its own root. Placing
-- a folder under name n adds n bytes for the child row, n for its new
-- root path, and n+1 to each proper descendant's path.
def prefixCost (n : Nat) (child : Size) :=
  n + n + (n+1)*(child.files + child.dirs - 1)

def under (n : Nat) (child : Size) : Size :=
  ⟨child.files,child.dirs,n + (if child.span = 0 then 0 else 1 + child.span),
    child.charged + prefixCost n child⟩

def add (a b : Size) : Size := ⟨a.files+b.files,a.dirs+b.dirs,max a.span b.span,a.charged+b.charged⟩
def fits (s : Size) : Prop := s.files ≤ 1048576 ∧ s.dirs ≤ 1048576 ∧ s.span ≤ 4096 ∧
  s.charged ≤ 268435456
instance (s : Size) : Decidable (fits s) := by unfold fits; infer_instance

-- Check available room before addition. Paths count UTF-8 bytes.
def room (a b : Size) :=
  decide (a.files ≤ 1048576 ∧ b.files ≤ 1048576-a.files ∧
          a.dirs ≤ 1048576 ∧ b.dirs ≤ 1048576-a.dirs ∧ a.span ≤ 4096 ∧ b.span ≤ 4096 ∧
          a.charged ≤ 268435456 ∧ b.charged ≤ 268435456-a.charged)

theorem exactRoom : room a b = true ↔ fits (add a b) := by
  simp only [room,decide_eq_true_eq,fits,add]
  omega

theorem repeated (x : Size) :
    (add x x).files = 2*x.files ∧ (add x x).dirs = 2*x.dirs ∧ (add x x).charged = 2*x.charged := by
  simp [add,Nat.two_mul]

def sum (xs : List Size) := xs.foldl add root

def fold (s : Size) : List Size → Option Size
  | [] => if fits s then some s else none
  | x::xs => if room s x then fold (add s x) xs else none

theorem grows (xs : List Size) (s : Size) :
    s.files ≤ (xs.foldl add s).files ∧ s.dirs ≤ (xs.foldl add s).dirs ∧
    s.span ≤ (xs.foldl add s).span ∧ s.charged ≤ (xs.foldl add s).charged := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    have h := ih (add s a)
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h.1,
      Nat.le_trans (Nat.le_add_right _ _) h.2.1, Nat.le_trans (Nat.le_max_left _ _) h.2.2.1,
      Nat.le_trans (Nat.le_add_right _ _) h.2.2.2⟩

theorem counted (s : Size) (xs : List Size) :
    fold s xs = some result ↔ xs.foldl add s = result ∧ fits result := by
  induction xs generalizing s with
  | nil =>
    simp only [fold,List.foldl_nil]
    split <;> simp_all <;> rintro rfl <;> assumption
  | cons x xs ih =>
    rw [fold,List.foldl_cons]
    split
    · exact ih _
    · rename_i deny
      refine ⟨by intro h; contradiction,?_⟩
      rintro ⟨rfl,ok⟩
      apply False.elim
      apply deny
      rw [exactRoom]
      have h := grows xs (add s x)
      exact ⟨Nat.le_trans h.1 ok.1,Nat.le_trans h.2.1 ok.2.1,
        Nat.le_trans h.2.2.1 ok.2.2.1,Nat.le_trans h.2.2.2 ok.2.2.2⟩

theorem columns (xs : List Size) (s : Size) :
    (xs.foldl add s).files = s.files + (xs.map Size.files).sum ∧
    (xs.foldl add s).dirs = s.dirs + (xs.map Size.dirs).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    rw [(ih (add s x)).1, (ih (add s x)).2]
    simp [add,Nat.add_assoc]

theorem exactSummary (ok : fold root xs = some result) :
    result.files = (xs.map Size.files).sum ∧ result.dirs = 1 + (xs.map Size.dirs).sum ∧
    result.span ≤ 4096 ∧ 1 ≤ ScopePaging.pageCount result.files result.dirs ∧
    ScopePaging.pageCount result.files result.dirs ≤ 16 := by
  obtain ⟨eq,ok⟩ := (counted _ _).mp ok
  have counts := columns xs root
  rw [eq] at counts
  exact ⟨by simpa [root] using counts.1, counts.2,ok.2.2.1,
    ScopePaging.fits.mp (decide_eq_true (show result.files ≤ ScopePaging.size ∧
      result.dirs ≤ ScopePaging.size from ⟨ok.1,ok.2.1⟩))⟩

theorem parentBytes (path : child.span > 0) :
    (under n child).span = n+1+child.span := by
  simp [under,Nat.ne_of_gt path,Nat.add_assoc]

theorem charged (s : Size) (xs : List Size) :
    (xs.foldl add s).charged = s.charged + (xs.map Size.charged).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,add,Nat.add_assoc]

theorem bytesBound (ok : fold root xs = some result) :
    result.charged = 32 + (xs.map Size.charged).sum ∧ result.charged ≤ 268435456 := by
  obtain ⟨h,_,_,_,ok⟩ := (counted _ _).mp ok
  exact ⟨by have eq := charged root xs; rw [h] at eq; simpa [root] using eq,ok⟩

theorem boundary : fits ⟨1048576,1048576,4096,268435456⟩ ∧
    ¬fits ⟨1048577,0,1,0⟩ ∧ ¬fits ⟨0,1048577,1,0⟩ ∧
    ¬fits ⟨1,1,4097,0⟩ ∧ ¬fits ⟨1,1,1,268435457⟩ := by decide

#print axioms exactRoom
#print axioms repeated
#print axioms grows
#print axioms counted
#print axioms columns
#print axioms exactSummary
#print axioms parentBytes
#print axioms charged
#print axioms bytesBound
#print axioms boundary

end Wvn.TreeExpansion
