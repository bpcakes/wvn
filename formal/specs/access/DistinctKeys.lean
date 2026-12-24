import Std

/- A shared collection lemma for live keys, physical catalogs and
   the authenticated artifact membership set. -/
namespace Wvn.DistinctKeys

theorem idem {α : Type} [BEq α] [LawfulBEq α] {k : α} {xs : List α} : k ∈ xs.eraseDups ↔ k ∈ xs := by
  cases xs with
  | nil => simp
  | cons h t =>
    let ys := t.filter (fun b => !(b == h))
    have less : ys.length < (h::t).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    have recursor := idem (k:=k) (xs:=ys)
    rw [List.eraseDups_cons,List.mem_cons,recursor]
    simp [ys]
    grind
termination_by xs.length

#print axioms idem

end Wvn.DistinctKeys
