import ProjectionBudget
/- PS-WIRE-REL-01. Size all three columns independently, including
   the digest and the physical key inside each RetiredPackRef. -/
namespace Wvn.MetaBudget
open WireCapacity (reference fits32)
open OracleCbor (lead)
open PageAdmission (monotoneHeader sumAppend)
open ScopePaging (width)
open GreedyBound (header)

structure Costs where
  packs : List Nat
  erased : List Nat
  refs : List Nat

def column (xs : List Nat) := (lead 4 xs.length).size + PageAdmission.total xs
def page (i : Nat) (x : Costs) := (lead 4 5).size + (lead 0 1).size + (lead 0 i).size +
  column x.packs + column x.erased + column x.refs

def counts (x : Costs) := x.packs.length ≤ width ∧ x.erased.length ≤ width ∧ x.refs.length ≤ width
def fits (i : Nat) (x : Costs) := counts x ∧ page i x ≤ 16777216

theorem subset (h : xs.Sublist (ys : List Nat)) : column xs ≤ column ys := by
  have mass : xs.sum ≤ ys.sum := by
    induction h with
    | slnil => simp
    | cons a _ ih => rw [List.sum_cons]; omega
    | cons₂ a _ ih => rw [List.sum_cons,List.sum_cons]; omega
  simp only [column,PageAdmission.totalEq]
  exact Nat.add_le_add (monotoneHeader h.length_le) mass

-- Sublist is occurrence based. Equal-length records can be attributed
-- to different Repositories. This applies when preserving page cuts.
-- Repacking all three columns from scratch can move a different row in.
theorem projected (ok : fits i x) (le : j ≤ i) (p : y.packs.Sublist x.packs)
    (e : y.erased.Sublist x.erased) (s : y.refs.Sublist x.refs) : fits j y := by
  obtain ⟨⟨a,b,c⟩,lim⟩ := ok
  refine ⟨⟨Nat.le_trans p.length_le a,Nat.le_trans e.length_le b,Nat.le_trans s.length_le c⟩,?_⟩
  have n := monotoneHeader (t:=0) le
  have pc := subset p
  have ec := subset e
  have sc := subset s
  unfold page at lim ⊢
  omega

theorem columnMax (bound : xs.length ≤ w) (limit : ∀ n ∈ (xs : List Nat), n ≤ k) :
    column xs ≤ 9 + w*k := by
  have size : xs.sum ≤ xs.length*k := by
    clear bound
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      have := limit a (by simp)
      have := ih (fun n mem => limit n (by simp [mem]))
      omega
  simp only [column,PageAdmission.totalEq]
  exact Nat.add_le_add (header _ _) (Nat.le_trans size (Nat.mul_le_mul_right _ bound))

theorem bounded (c : counts x) (kp : ∀ n ∈ x.packs, n ≤ 512)
    (ke : ∀ n ∈ x.erased, n ≤ 256) (ks : ∀ n ∈ x.refs, n ≤ 442) :
    page i x < 2^32 := by
  have a := columnMax c.1 kp
  have b := columnMax c.2.1 ke
  have d := columnMax c.2.2 ks
  have l := header 4 5
  have m := header 0 1
  have n := header 0 i
  simp only [page,width] at *
  omega

theorem oneColumn : 65536 * reference 128 64 false = 28901376 ∧
    20 * 1048576 < 65536 * reference 128 64 false ∧
    65536 * reference 128 64 false < 2^32 := by decide

theorem oversize (n : 65536 * reference 128 64 false ≤ x.refs.sum) :
    20 * 1048576 < page i x := by
  have large := Nat.lt_of_lt_of_le oneColumn.2.1 n
  simp only [page,column,PageAdmission.totalEq]
  omega

#print axioms subset
#print axioms projected
#print axioms columnMax
#print axioms bounded
#print axioms oneColumn
#print axioms oversize

end Wvn.MetaBudget
