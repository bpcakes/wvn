import OccurrenceCharge
/- PS-WIRE-CHK-02. Every pruning of the admitted occurrence tree
   has a unique greedy partition, in any semantic order. Sorting the
   selected columns cannot change their sizes or their total charge. -/
namespace Wvn.ChargedPages
open OccurrenceCharge
open TreeExpansion (Size sum leaf under root)
open ScopeCharge (Leaf File Dir Selected fileBill dirBill fileCost dirCost)
open PageAdmission (admit entries dirs greedy)

inductive Pruning : List Size → Rows → Prop where
  | start : Pruning [] {}
  | drop : Pruning xs r → Pruning (xs ++ [a]) r
  | file (l : Leaf) : Pruning xs r → 1 ≤ n ∧ n ≤ 255 → l.valid →
      Pruning (xs ++ [leaf n l.charge]) (pick r n l)
  | folder : Pruning xs r → Pruning ys t → 1 ≤ n ∧ n ≤ 255 → ys.length ≤ 65536 →
      Pruning (xs ++ [under n (sum ys)]) (descend r n t)

theorem measured (p : Pruning xs r) : Bound (sum xs) r ∧ r.names.length ≤ xs.length := by
  induction p with
  | start => exact ⟨initial,by simp⟩
  | drop _ ih =>
    refine ⟨?_,by simpa using Nat.le_succ_of_le ih.2⟩
    simpa [sum] using skip ih.1 _
  | file l _ small valid ih =>
    refine ⟨?_,by simpa [pick] using ih.2⟩
    simpa [sum] using includeFile ih.1 small valid
  | folder _ _ small degree head sub =>
    refine ⟨?_,by simpa [descend] using head.2⟩
    simpa [sum] using includeDir head.1 sub.1 small (Nat.le_trans sub.2 degree)

theorem total {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ left right => exact left.trans right

theorem reorder (a : Selected fs ds) (u : fs.Perm gs) (v : ds.Perm es) : Selected gs es := by
  refine ⟨by rw [← u.length_eq]; exact a.files, by rw [← v.length_eq]; exact a.dirs,?_,
    fun _ m => a.leaves _ (u.mem_iff.mpr m),fun _ m => a.lists _ (v.mem_iff.mpr m),?_,?_⟩
  · have nz := List.length_pos_iff.mpr a.root
    exact List.length_pos_iff.mp (by rwa [← v.length_eq])
  · rw [← u.length_eq,← v.length_eq,← total (v.map (fun d => d.2.length))]
    exact a.names
  · rw [← total (u.map fileBill),← total (v.map dirBill)]
    exact a.paid

theorem selected (p : Pruning xs r) (degree : xs.length ≤ 65536)
    (ok : TreeExpansion.fold root xs = some s)
    (files : r.files.Perm fs) (names : (listings r).Perm ds) : Selected fs ds := by
  obtain ⟨eq,limits⟩ := (TreeExpansion.counted _ _).mp ok
  have fit : TreeExpansion.fits (sum xs) := by unfold sum; rwa [eq]
  obtain ⟨bound,count⟩ := measured p
  exact reorder (selection bound fit (Nat.le_trans count degree)) files names

theorem admission (p : Pruning xs r) (degree : xs.length ≤ 65536)
    (ok : TreeExpansion.fold root xs = some s)
    (files : r.files.Perm fs) (names : (listings r).Perm ds) :
    ∃ ps, entries ps = fs.map fileCost ∧ dirs ps = ds.map dirCost ∧
      admit fs.length ds.length ps = true ∧
      ∀ qs, entries qs = fs.map fileCost → dirs qs = ds.map dirCost →
        greedy 0 qs = true → ps = qs :=
  ScopeCharge.pagesFit (selected p degree ok files names)

theorem reused (sub : Pruning xs r) (degree : xs.length ≤ 65536)
    (a : 1 ≤ n ∧ n ≤ 255) (b : 1 ≤ m ∧ m ≤ 255) :
    Pruning [under n (sum xs),under m (sum xs)] (descend (descend {} n r) m r) := by
  have first := Pruning.folder .start sub a degree
  exact Pruning.folder first sub b degree

#print axioms measured
#print axioms total
#print axioms reorder
#print axioms selected
#print axioms admission
#print axioms reused

end Wvn.ChargedPages
