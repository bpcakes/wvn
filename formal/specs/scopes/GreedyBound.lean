import PageAdmission
/- PS-WIRE-CHK-02. Existence and upper bound independent of any generator.
   The E column goes first. A full non-final page either exhausts a count
   or cannot take the next row. If that row is a large directory listing
   its cost is charged once against each of two neighbouring pages. -/
namespace Wvn.GreedyBound
open PageAdmission
open ScopePaging (width)

theorem header (t n : Nat) : (OracleCbor.lead t n).size ≤ 9 := by
  have short (n m : Nat) : (OracleCbor.bigEndian n m).size = n := by
    simp [OracleCbor.bigEndian,dataSize]
  by_cases a : n < 24
  · simp [OracleCbor.lead,a,dataSize]
  by_cases b : n < 256
  · simp [OracleCbor.lead,a,b,dataSize,append,short]
  by_cases c : n < 65536
  · simp [OracleCbor.lead,a,b,c,dataSize,append,short]
  by_cases d : n < 4294967296 <;> simp [OracleCbor.lead,a,b,c,d,dataSize,append,short]

theorem small (ne : e.length ≤ width) (nd : d.length ≤ width)
    (under : (e : List Nat).sum + (d : List Nat).sum + 45 ≤ budget) : fits p e d = true := by
  simp only [fits,bytes,totalEq,decide_eq_true_eq]
  have c := header 4 4
  have v := header 0 1
  have n := header 0 p
  have a := header 5 e.length
  have b := header 4 d.length
  omega

theorem takeRows (test : List Nat → Bool) (start rest : List Nat) (ok : test start = true) :
    ∃ a b, rest = a ++ b ∧ test (start ++ a) = true ∧ blocked test (start ++ a) b = true := by
  induction rest generalizing start with
  | nil => exact ⟨[],[],rfl,by simpa,rfl⟩
  | cons x rest ih =>
    by_cases next : test (start ++ [x]) = true
    · obtain ⟨a,b,rfl,good,stop⟩ := ih (start ++ [x]) next
      exact ⟨x::a,b,rfl,by simpa using good,by simpa using stop⟩
    · exact ⟨[],x::rest,rfl,by simpa,by simp [blocked,next]⟩

def rowsBound (n : Nat) (xs : List Nat) := ∀ x ∈ xs, x ≤ n

theorem splitPage (p : Nat) (e d : List Nat)
    (eb : rowsBound 9000 e) (db : rowsBound 17000000 d) (live : e ≠ [] ∨ d ≠ []) :
    ∃ a b r s, e = a ++ r ∧ d = b ++ s ∧ (a ≠ [] ∨ b ≠ []) ∧ fits p a b = true ∧
      blocked (fun more => fits p more []) a r = true ∧ blocked (fits p a) b s = true := by
  obtain ⟨a,r,rfl,fe,be⟩ := takeRows (fun xs => fits p xs []) [] e (small (by decide) (by decide) (by decide))
  obtain ⟨b,s,rfl,fd,bd⟩ := takeRows (fits p a) [] d fe
  refine ⟨a,b,r,s,rfl,rfl,?_,fd,be,bd⟩
  by_cases ha : a = []
  · subst a
    by_cases hb : b = []
    · subst b
      cases r with
      | cons x xs =>
        have bound : x ≤ 9000 := eb x (by simp)
        have y : fits p [x] [] = true := small (by simp [width]) (by decide)
          (by simp [budget]; omega)
        simp [blocked,y] at be
      | nil =>
        cases s with
        | nil => simp at live
        | cons x xs =>
          have bound : x ≤ 17000000 := db x (by simp)
          have y : fits p [] [x] = true := small (by decide) (by simp [width])
            (by simp [budget]; omega)
          simp [blocked,y] at bd
    · exact Or.inr hb
  · exact Or.inl ha

theorem existsLayout (p : Nat) (e d : List Nat) (eb : rowsBound 9000 e) (db : rowsBound 17000000 d) :
    ∃ xs, entries xs = e ∧ dirs xs = d ∧ greedy p xs = true := by
  by_cases live : e ≠ [] ∨ d ≠ []
  · obtain ⟨a,b,r,s,rfl,rfl,progress,fit,be,bd⟩ := splitPage p e d eb db live
    have smaller : r.length + s.length < (a++r).length + (b++s).length := by
      simp only [List.length_append]
      rcases progress with h|h <;> rw [← List.length_pos_iff] at h <;> omega
    obtain ⟨xs,he,hd,good⟩ := existsLayout (p+1) r s
      (fun x m => eb x (List.mem_append_right _ m))
      (fun x m => db x (List.mem_append_right _ m))
    refine ⟨(a,b)::xs,congrArg (a ++ ·) he,congrArg (b ++ ·) hd,?_⟩
    rw [greedy,valid,he,hd,fit,be,bd,good]
    simpa using progress
  · simp only [not_or,ne_eq,Decidable.not_not] at live
    exact ⟨[],live.1.symm,live.2.symm,rfl⟩
termination_by e.length + d.length

def cost (e d : List Nat) := e.sum + d.sum
def firstCost : List Slice → Nat
  | [] => 0
  | (a,b)::_ => cost a b

def threshold := 25156000

theorem paid (ok : valid p e d ((a,b)::tail) = true)
    (good : greedy (p+1) ((a,b)::tail) = true)
    (eb : rowsBound 9000 (entries ((a,b)::tail))) :
    threshold ≤ 384*(e.length + d.length) + cost e d + cost a b := by
  obtain ⟨fit,x,y⟩ := full ok
  have cap := (of_decide_eq_true fit)
  by_cases emax : width ≤ e.length
  · unfold width at emax; unfold threshold; omega
  by_cases dmax : width ≤ d.length
  · unfold width at dmax; unfold threshold; omega
  let rest := (a,b)::tail
  by_cases used : entries rest = []
  · have ne := noEmpty (p := p+1) (e := a) (d := b) (tail := tail) (Bool.and_eq_true_iff.mp good).1
    change a ++ entries tail = [] at used
    have az := (List.append_eq_nil_iff.mp used).1
    have bn := ne.resolve_left (by simp [az])
    cases b with
    | nil => contradiction
    | cons h t =>
      have reject := y h (t ++ dirs tail) rfl
      have bound : budget < e.sum + (d ++ [h]).sum + 45 := by
        apply Nat.lt_of_not_ge
        intro le
        rw [small cap.1 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) le] at reject
        contradiction
      simp only [cost,budget,threshold,PageAdmission.sumAppend,List.sum_cons,List.sum_nil] at *
      omega
  · obtain ⟨h,t,ht⟩ := List.exists_cons_of_ne_nil used
    have reject := x h t ht
    have hs : h ≤ 9000 := eb h (by change h ∈ entries rest; rw [ht]; simp)
    have bound : budget < (e ++ [h]).sum + ([] : List Nat).sum + 45 := by
      apply Nat.lt_of_not_ge
      intro le
      rw [small (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by decide) le] at reject
      contradiction
    simp only [cost,budget,threshold,PageAdmission.sumAppend,List.sum_cons,List.sum_nil] at *
    omega
theorem potential (good : greedy p xs = true) (eb : rowsBound 9000 (entries xs)) :
    (xs.length-1) * threshold + firstCost xs ≤
      384*((entries xs).length + (dirs xs).length) + 2 * cost (entries xs) (dirs xs) := by
  induction xs generalizing p with
  | nil => simp [firstCost]
  | cons h xs ih =>
    rcases h with ⟨e,d⟩
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp good
    have small : rowsBound 9000 (entries xs) := fun x m =>
      eb x (List.mem_append_right e m)
    have rest := ih tail small
    cases xs with
    | nil => simp [entries,dirs,firstCost,cost]; omega
    | cons hd more =>
      rcases hd with ⟨a,b⟩
      have pay := paid ok tail small
      change (((e,d)::(a,b)::more).length - 1)*threshold + cost e d ≤
        384*((e ++ entries ((a,b)::more)).length + (d ++ dirs ((a,b)::more)).length) +
          2*cost (e ++ entries ((a,b)::more)) (d ++ dirs ((a,b)::more))
      simp only [firstCost,List.length_cons,List.length_append,cost,PageAdmission.sumAppend,
        threshold] at pay rest ⊢
      omega

-- Allow 28 extra bytes of structural overhead per occurrence above
-- the path, name, and inline byte charge. This includes root null,
-- text headers and changes in array length fields.
def within (e d : List Nat) :=
  e.length ≤ 1048576 ∧ d.length ≤ 1048576 ∧ d ≠ [] ∧
  rowsBound 9000 e ∧ rowsBound 17000000 d ∧
  cost e d ≤ 268435456 + 28*(e.length+d.length)

theorem atMost (ok : greedy p xs = true) (limits : within (entries xs) (dirs xs)) :
    1 ≤ xs.length ∧ xs.length ≤ 64 := by
  obtain ⟨ef,dd,ne,eb,_,total⟩ := limits
  have bound := potential ok eb
  unfold threshold at bound
  have pos : 0 < xs.length := List.length_pos_iff.mpr (fun z => ne (by simp [z,dirs]))
  omega

theorem sufficient (limits : within e d) :
    ∃ xs, entries xs = e ∧ dirs xs = d ∧ admit e.length d.length xs = true ∧
      ∀ ys, entries ys = e → dirs ys = d → greedy 0 ys = true → xs = ys := by
  obtain ⟨xs,a,b,c⟩ := existsLayout 0 e d limits.2.2.2.1 limits.2.2.2.2.1
  have bound := atMost c (by rwa [a,b])
  refine ⟨xs,a,b,?_,fun ys f g h => determined c h (a.trans f.symm) (b.trans g.symm)⟩
  have nonempty := List.length_pos_iff.mpr limits.2.2.1
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq,a,b,ScopePaging.enough,ScopePaging.size,
    ScopePaging.width,ScopePaging.maximum,pages]
  exact ⟨⟨⟨limits.1,limits.2.1⟩,nonempty,bound.1,bound.2,trivial,trivial⟩,c⟩

#print axioms header
#print axioms small
#print axioms takeRows
#print axioms splitPage
#print axioms existsLayout
#print axioms paid
#print axioms potential
#print axioms atMost
#print axioms sufficient

end Wvn.GreedyBound
