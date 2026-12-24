import ChargedPages

/- PS-WIRE-TREE-01 and PS-WIRE-CHK-02. Bound the exact entry-first
   greedy schedule for any admitted projection, including the final
   pages where one column is empty. The stronger bound follows by
   charging the count limit to the column still live on the last page. -/
namespace Wvn.ScopeLimit
open PageAdmission
open GreedyBound (cost firstCost threshold small rowsBound within)
open ScopePaging (width)

-- While any entry remains, either 65,536 entries fit, or the next
-- entry (at most 9,000 bytes) cannot fit even without directories.
theorem entryStop (ok : valid p e d xs = true)
    (openE : entries xs ≠ []) (eb : rowsBound 9000 (entries xs))
    (short : e.length < width) : threshold ≤ e.sum := by
  obtain ⟨h,t,ht⟩ := List.exists_cons_of_ne_nil openE
  have reject := (full ok).2.1 h t ht
  have hs : h ≤ 9000 := eb h (by rw [ht]; simp)
  have bound : budget < (e ++ [h]).sum + ([] : List Nat).sum + 45 := by
    apply Nat.lt_of_not_ge
    intro le
    rw [small (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      (by decide) le] at reject
    contradiction
  simp only [budget,threshold,PageAdmission.sumAppend,List.sum_cons,List.sum_nil] at *
  omega

theorem dirStop (ok : valid p e d xs = true)
    (head : dirs xs = h::more) (short : d.length < width) :
    budget < cost e d + h + 45 := by
  obtain ⟨fit,_,stop⟩ := full ok
  have reject := stop h more head
  have cap := (of_decide_eq_true fit)
  apply Nat.lt_of_not_ge
  intro le
  have mass : e.sum + (d ++ [h]).sum + 45 ≤ budget := by
    simp only [cost,PageAdmission.sumAppend,List.sum_cons,List.sum_nil] at *
    omega
  rw [small cap.1 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    mass] at reject
  contradiction

def credit (xs : List Slice) := if entries xs = [] then firstCost xs else 0

-- Directory overflow can charge the first row of the next page only
-- after entries run out. With both columns live and the entry limit
-- reached, a blocked listing of at most 17,000,000 bytes implies the
-- current page already used more than 8,000,000 bytes.
theorem transfer (ok : valid p e d ((a,b)::tail) = true)
    (next : greedy (p+1) ((a,b)::tail) = true)
    (openD : dirs ((a,b)::tail) ≠ [])
    (eb : rowsBound 9000 (entries ((a,b)::tail)))
    (db : rowsBound 17000000 (dirs ((a,b)::tail))) :
    threshold + credit ((e,d)::(a,b)::tail) ≤
    136*e.length + 384*d.length + 2*cost e d + credit ((a,b)::tail) := by
  have this : credit ((e,d)::(a,b)::tail) ≤ cost e d := by
    unfold credit
    split <;> simp [firstCost]
  by_cases dmax : width ≤ d.length
  · unfold width at dmax; unfold threshold; omega
  by_cases done : entries ((a,b)::tail) = []
  · have ne := noEmpty (p := p+1) (e := a) (d := b) (tail := tail)
      (Bool.and_eq_true_iff.mp next).1
    have empty : a = [] := (List.append_eq_nil_iff.mp (show a ++ entries tail = [] from done)).1
    have bn := ne.resolve_left (by simp [empty])
    cases b with
    | nil => contradiction
    | cons h t =>
      have bound := dirStop ok (h:=h) (more:=t ++ dirs tail) rfl (by omega)
      have x : credit ((a,h::t)::tail) = cost a (h::t) := by simp [credit,done,firstCost]
      rw [x]
      simp only [cost,threshold,budget,List.sum_cons] at *
      omega
  · have no : entries ((e,d)::(a,b)::tail) ≠ [] :=
      fun h => done (List.append_eq_nil_iff.mp (show e ++ entries ((a,b)::tail) = [] from h)).2
    rw [credit,if_neg no]
    by_cases cut : e.length < width
    · have h := entryStop ok done eb cut
      unfold cost
      omega
    · obtain ⟨h,t,eq⟩ := List.exists_cons_of_ne_nil openD
      have bound := dirStop ok eq (by omega)
      have cap := db h (by rw [eq]; simp)
      unfold budget at bound
      unfold width at cut
      unfold threshold
      omega

def meters (xs : List Slice) :=
  (entries xs ≠ [] ∧ (xs.length-1)*threshold ≤ 384*(entries xs).length + (entries xs).sum) ∨
  (dirs xs ≠ [] ∧ (xs.length-1)*threshold + credit xs ≤
    136*(entries xs).length + 384*(dirs xs).length + 2*cost (entries xs) (dirs xs))

theorem potential (good : greedy p xs = true) (has : xs ≠ [])
    (eb : rowsBound 9000 (entries xs)) (db : rowsBound 17000000 (dirs xs)) :
    meters xs := by
  induction xs generalizing p with
  | nil => contradiction
  | cons h xs ih =>
    rcases h with ⟨e,d⟩
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp good
    have files : rowsBound 9000 (entries xs) := fun x m => eb x (List.mem_append_right e m)
    have lists : rowsBound 17000000 (dirs xs) := fun x m => db x (List.mem_append_right d m)
    cases xs with
    | nil =>
      rcases noEmpty ok with ne | ne
      · exact Or.inl ⟨by simpa [entries], by simp⟩
      · refine Or.inr ⟨by simpa [dirs],?_⟩
        unfold credit
        split <;> simp [firstCost,cost,entries,dirs] <;> omega
    | cons hd more =>
      rcases hd with ⟨a,b⟩
      rcases ih tail (List.cons_ne_nil _ _) files lists with ⟨hasE,fee⟩ | ⟨hasD,fee⟩
      · have pay : threshold ≤ 384*e.length + e.sum := by
          by_cases cut : e.length < width
          · exact Nat.le_add_left_of_le (entryStop ok hasE files cut)
          · unfold width at cut; unfold threshold; omega
        refine Or.inl ⟨fun h => hasE (List.append_eq_nil_iff.mp
          (show e ++ entries ((a,b)::more) = [] from h)).2,?_⟩
        change (_ - 1)*threshold ≤ 384*(e ++ entries ((a,b)::more)).length +
          (e ++ entries ((a,b)::more)).sum
        simp only [List.length_cons,List.length_append,threshold,PageAdmission.sumAppend] at fee pay ⊢
        omega
      · have pay := transfer ok tail hasD files lists
        refine Or.inr ⟨fun h => hasD (List.append_eq_nil_iff.mp
          (show d ++ dirs ((a,b)::more) = [] from h)).2,?_⟩
        change (_ - 1)*threshold + credit ((e,d)::(a,b)::more) ≤
          136*(e ++ entries ((a,b)::more)).length + 384*(d ++ dirs ((a,b)::more)).length +
          2*cost (e ++ entries ((a,b)::more)) (d ++ dirs ((a,b)::more))
        simp only [List.length_cons,List.length_append,threshold,cost,PageAdmission.sumAppend] at fee pay ⊢
        omega

theorem fortyEight (ok : greedy p xs = true) (limit : within (entries xs) (dirs xs)) :
    xs.length ≤ 48 := by
  obtain ⟨e,d,ne,eb,db,total⟩ := limit
  have bound := potential ok (fun h => ne (by simp [h,dirs])) eb db
  simp only [meters,cost,threshold] at bound total
  omega

theorem covers (p : ChargedPages.Pruning xs r) (degree : xs.length ≤ 65536)
    (ok : TreeExpansion.fold TreeExpansion.root xs = some s)
    (files : r.files.Perm fs) (names : (OccurrenceCharge.listings r).Perm ds) :
    ∃ ps, entries ps = fs.map ScopeCharge.fileCost ∧ dirs ps = ds.map ScopeCharge.dirCost ∧
      admit fs.length ds.length ps = true ∧ ps.length ≤ 48 ∧
      ∀ qs, entries qs = fs.map ScopeCharge.fileCost → dirs qs = ds.map ScopeCharge.dirCost →
        greedy 0 qs = true → ps = qs := by
  obtain ⟨ps,u,v,z,eq⟩ := ChargedPages.admission p degree ok files names
  have cap := ScopeCharge.within (ChargedPages.selected p degree ok files names)
  rw [←u,←v] at cap
  exact ⟨_,u,v,z,fortyEight (PageAdmission.exact z).2.2.2.2 cap,eq⟩

#print axioms entryStop
#print axioms dirStop
#print axioms transfer
#print axioms potential
#print axioms fortyEight
#print axioms covers

end Wvn.ScopeLimit
