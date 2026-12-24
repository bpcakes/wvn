import PackFormat
/- Structural uniqueness without assuming a collision-free digest, a
   compressor, or any flag semantics. A one-row witness exercises the relation. -/
namespace Wvn.PackUnique
open PackBytes PackDirectory PackFormat IndexBounds

theorem fixed {A : Type} {xs ys : List A} (f : A → Bytes) (w : Nat)
    (len : ∀ a, (f a).length = w)
    (uniqueAt : ∀ a, a ∈ xs → ∀ b, b ∈ ys → f a = f b → a = b)
    (count : xs.length = ys.length)
    (eq : (xs.map f).flatten = (ys.map f).flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      simp only [List.map_cons,List.flatten_cons] at eq
      obtain ⟨one,rest⟩ := List.append_inj eq ((len _).trans (len _).symm)
      rw [uniqueAt a (.head _) b (.head _) one]
      exact congrArg (b :: ·) (ih (fun x hx y hy => uniqueAt x (.tail _ hx) y (.tail _ hy))
        (Nat.succ.inj count) rest)

theorem indexUnique {d : Bytes → Block 32} {p q : Body}
    (v : Valid d p) (u : Valid d q) (count : p.ids.length = q.ids.length)
    (eq : directoryBytes p = directoryBytes q) :
    p.ids = q.ids ∧ p.rows = q.rows := by
  unfold directoryBytes index at eq
  have n : (p.ids.map Subtype.val).flatten.length = (q.ids.map Subtype.val).flatten.length := by
    rw [dense _ _ 32 (fun a => a.property),dense _ _ 32 (fun a => a.property),count]
  have fan := (fanoutSize p.ids).trans (fanoutSize q.ids).symm
  obtain ⟨front,rows⟩ := List.append_inj eq (by rw [List.length_append,List.length_append,fan,n])
  refine ⟨fixed Subtype.val 32 (fun a => a.property) (fun _ _ _ _ => Subtype.ext)
    count (List.append_inj_right front fan),?_⟩
  apply fixed (fun r => (row r).flatten) 17 (by intro r; simp [row,putLength]) _
    (by rw [v.parallel,u.parallel,count]) rows
  intro a ha b hb same
  obtain ⟨_,s,read⟩ := rowRead (limits v.shape).2.2 (v.records a ha)
  obtain ⟨_,t,read'⟩ := rowRead (limits u.shape).2.2 (u.records b hb)
  simp only at same
  rw [same,t] at s
  rw [← Option.some.inj s,read'] at read
  cases a; cases b
  simp at read
  exact by rw [read.1,read.2.1,read.2.2.1,read.2.2.2]

theorem unambiguous {d : Bytes → Block 32} {p q : Body}
    (v : Valid d p) (u : Valid d q) (eq : bytes p = bytes q) : p = q := by
  have f := (inspect v).1
  rw [eq] at f
  have same := uniqueFooter f (inspect u).1
  have read := (inspect v).2.1
  rw [eq,same,(inspect u).2.1] at read
  obtain ⟨ids,rows⟩ := indexUnique v u (by rw [← v.count,← u.count,same]) read.symm
  have data := List.append_inj_left (by simpa only [bytes,List.append_assoc] using eq :
      p.data ++ (directoryBytes p ++ footerBytes p) =
      q.data ++ (directoryBytes q ++ footerBytes q)) (by rw [← v.atIndex,← u.atIndex,same])
  cases p; cases q
  simp only at data ids rows same
  rw [data,ids,rows,same]

def sample (d : Bytes → Block 32) : Body :=
  let ids : List Id := [⟨List.replicate 32 0,by simp⟩]
  let rows : List IndexBounds.Record := [⟨0,4,1,3⟩]
  ⟨[1,0,3,42],ids,rows,⟨.data,⟨[1,0,0],rfl⟩,1,4,1073,d ([1,0,3,42] ++ index ids rows)⟩⟩

theorem inhabitedFormat (d : Bytes → Block 32) : Valid d (sample d) := by
  refine ⟨?_,rfl,rfl,rfl,?_,?_,?_,?_,rfl⟩
  · have same : (sample d).rows.length = (sample d).ids.length := rfl
    have foot : (footerBytes (sample d)).length = 64 :=
      footerSize ((parsesIff _ _).mpr rfl)
    rw [bytes,List.length_append,List.length_append,directoryBytes,indexSize same,foot]
    exact ⟨(by decide : 4 ≤ Windows.limit),rfl,rfl,rfl,by change 1 ≤ 1; decide,by change 1 ≤ 262144; decide⟩
  · exact .cons (by simp) .nil
  · intro r hr
    change r ∈ [⟨0,4,1,3⟩] at hr
    have := List.mem_singleton.mp hr
    subst r
    change 0 < 4 ∧ 4 < 2^32 ∧ 1 < 2^32 ∧ 3 < 2^8 ∧ 0 ≤ 4 ∧ 4 ≤ 4 - 0
    decide
  · change ∀ r ∈ [⟨0,4,1,3⟩], compatible .data r
    simp [compatible,limit]
  · exact .cons (by simp) .nil

#print axioms fixed
#print axioms indexUnique
#print axioms unambiguous
#print axioms inhabitedFormat
end Wvn.PackUnique
