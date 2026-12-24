import PatienceAlignment

/- Each failed search level costs its full width even if the successful
   level returns on its first diagonal. Count just those failed visits. -/
namespace Wvn.MyersCost
open MatchingBlock

def Apart (a b : File) :=
  ∀ i j, i < a.size → j < b.size → a[i]? ≠ b[j]?

def visits (a b : File) : Nat → List Cursor → Nat
  | 0,_ => 0
  | k+1,prev =>
    let level := wave a b prev
    if level.find? (done a b) = none then
      level.length + visits a b k level
    else 0

theorem noPairs (apart : Apart a b) (p : Path a b d c) : c.pairs = [] := by
  cases h : c.pairs with
  | nil => rfl
  | cons pair _ =>
    have ⟨i,j,hit⟩ := onLine (i := pair.1) (j := pair.2) p (by simp [h])
    exact (apart _ _ i j hit).elim

theorem lower (apart : Apart a b) (prior : Prior a b prev)
    (lt : prev.length < a.size+b.size) :
    (wave a b prev).find? (done a b) = none := by
  apply List.find?_eq_none.mpr
  intro c hc
  have p := (next a b prior).2 c hc
  have h := distance p
  rw [noPairs apart p,List.length_nil] at h
  simp [done]; omega

theorem total (apart : Apart a b) (prior : Prior a b prev)
    (len : prev.length+k = a.size+b.size) :
    k * (k+1) + 2 * (prev.length*k) ≤ 2 * visits a b (k+1) prev := by
  induction k generalizing prev with
  | zero => simp
  | succ k ih =>
    rw [visits,if_pos (lower apart prior (by omega))]
    have ⟨width,cover⟩ := next a b prior
    have nd : Prior a b (wave a b prev) := by
      unfold Prior; rw [width,Nat.add_sub_cancel]; exact cover
    have bound := ih nd (by omega)
    rw [width,Nat.succ_mul prev.length k] at bound
    rw [width,Nat.succ_mul,Nat.mul_succ k (k+1),Nat.mul_succ prev.length k]
    omega

theorem quadratic (apart : Apart a b) (size : n = a.size+b.size) :
    n * (n+1) ≤ 2 * visits a b (n+1) [] := by
  simpa using total (prev := []) (k := n) apart (by simp [Prior]) (by simp [size])

theorem squares (k : Nat) (big : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction big with
  | refl => decide
  | @step k h ih =>
    have four := Nat.mul_le_mul_right k h
    have big : 4 ≤ k := h
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

/-- For every proposed integer constant, all sufficiently large dyadic
    input lengths with no equal lines exceed C ⋅ n ⋅ log₂ n visits. -/
theorem beyond (apart : Apart a b) (size : 2^k = a.size+b.size)
    (large : 4 ≤ k) (scale : 2*C ≤ k) :
    2^k * (C*k) < visits a b (2^k+1) [] := by
  have work := quadratic apart size
  have base := Nat.le_trans (Nat.mul_le_mul_right k scale) (squares k large)
  rw [Nat.mul_assoc] at base
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le base) (Nat.pow_pos (by decide : 0 < 2) (n:=k))
  rw [Nat.mul_left_comm, Nat.succ_eq_add_one] at h
  omega

open PatienceAlignment (positions Positions anchors common unique align)
open TextLines (Raw)

def repeated (n : Nat) (x : Raw) : File := Array.replicate n x

theorem absent (different : x ≠ y) (n : Nat) :
    (positions (repeated n x))[y]? = none := by
  let visit := fun (m : Positions) (p : Raw × Nat) =>
    m.alter p.1 (fun found => some (if found.isSome then none else some p.2))
  have absentAt (k i : Nat) (m : Positions) (off : m[y]? = none) :
      ((List.replicate k x).zipIdx i |>.foldl visit m)[y]? = none := by
    induction k generalizing i m with
    | zero => exact off
    | succ k ih =>
      rw [List.replicate_succ,List.zipIdx_cons,List.foldl_cons]
      apply ih
      unfold visit
      rw [Std.HashMap.getElem?_alter]
      simp only [beq_iff_eq,if_neg different,off]
  unfold positions
  rw [← Array.foldl_toList,Array.toList_zipIdx,repeated,Array.toList_replicate]
  exact absentAt n 0 {} (by simp)

theorem noAnchors {x y : Raw} (different : x ≠ y) (n : Nat) :
    anchors (repeated n x) (repeated n y) = [] := by
  have noneAt := absent different.symm n
  have noLines : unique (repeated n x) (repeated n y) = [] := by
    unfold unique
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨s,j⟩ h
    rw [Array.toList_zipIdx,repeated,Array.toList_replicate] at h
    have same := List.mem_zipIdx_iff_getElem?.mp h
    have eq : x = s := by
      simp only [List.getElem?_replicate] at same
      split at same <;> simp_all
    subst s
    simp only [Std.HashMap.get?_eq_getElem?,noneAt]
    simp [guard]
  unfold anchors
  split
  · rw [noLines]
    rfl
  · rfl

theorem stripped {x y : Raw} (different : x ≠ y) (n : Nat) :
    common (repeated n x) (repeated n y) = 0 := by
  cases n with
  | zero => simp [common,repeated]
  | succ k => simp [common,repeated,List.replicate_succ,different]

theorem fallback {x y : Raw} (different : x ≠ y) (n : Nat) :
    align (fuel+1) (repeated n x) (repeated n y) = myers (repeated n x) (repeated n y) := by
  have rev (a : Raw) : (repeated n a).reverse = repeated n a := Array.reverse_replicate
  rw [align]
  split
  · case isTrue h => rw [myers,if_pos h]
  · simp only [stripped different,Array.extract_size,rev,Nat.sub_zero,noAnchors different]
    simp_all [PatienceAlignment.move,PatienceAlignment.run]

theorem disjoint {x y : Raw} (different : x ≠ y) (n : Nat) :
    Apart (repeated n x) (repeated n y) := by
  intro i j hi hj
  simp [repeated] at *
  simp [hi,hj,different]

-- A concrete no-anchor family of LF-terminated inputs, independent
-- of optimization of the common prefix and suffix or of the LIS.
theorem repeatedBound (n k C : Nat) (eq : 2^k = n+n)
    (large : 4 ≤ k) (scale : 2*C ≤ k) :
    let a := repeated n [65,10]
    let b := repeated n [66,10]
    common a b = 0 ∧ common a.reverse b.reverse = 0 ∧ anchors a b = [] ∧
    align (n+1) a b = myers a b ∧ 2^k * (C*k) < visits a b (2^k+1) [] := by
  let h : ([65,10] : Raw) ≠ [66,10] := by decide
  refine ⟨stripped h _,?_,noAnchors h _,fallback h _,beyond (disjoint h _) ?_ large scale⟩
  · simpa only [repeated,Array.reverse_replicate] using stripped h n
  · simpa [repeated] using eq

#print axioms noPairs
#print axioms lower
#print axioms total
#print axioms quadratic
#print axioms squares
#print axioms beyond
#print axioms absent
#print axioms noAnchors
#print axioms stripped
#print axioms fallback
#print axioms disjoint
#print axioms repeatedBound

end Wvn.MyersCost
