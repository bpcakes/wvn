import QueuePeriod

/- PS-WIRE-LOG-05, PS-MUT-QUE-01. Pointers name Changes, never
   admission numbers. Recompute the walk on the actual queue. A gap
   above an existing parent ends the walk, but cannot qualify as the
   immediate parent of a new edge. No fan-out bound is needed. -/
namespace Wvn.QueueDependencies

abbrev Parent := String → Option String

def walk (next : Parent) : Nat → Option String → Option (List String)
  | _, none => some []
  | 0, some _ => none
  | fuel+1, some c => return c :: (← walk next fuel (next c))

def ok (next : Parent) (present : String → Bool) (child : String)
    (parent : Option String) : Bool :=
  (parent.all present) && (walk next 64 parent).any fun path =>
    decide (child ∉ path ∧ path.Nodup)

inductive Chain (next : Parent) : Option String → List String → Prop where
  | stop : Chain next none []
  | link : Chain next (next p) path → Chain next (some p) (p::path)

theorem exact : walk f fuel parent = some path ↔
    Chain f parent path ∧ path.length ≤ fuel := by
  induction fuel generalizing parent path with
  | zero =>
    cases parent <;> constructor
    · simp [walk]; rintro rfl; exact ⟨.stop,by simp⟩
    · rintro ⟨h,_⟩; cases h; rfl
    · simp [walk]
    · rintro ⟨h,n⟩; cases h; simp at n
  | succ k ih =>
    cases parent with
    | none =>
      constructor
      · simp [walk]; rintro rfl; exact ⟨.stop,by simp⟩
      · rintro ⟨h,_⟩; cases h; rfl
    | some p =>
      constructor
      · simp [walk,Option.bind_eq_some_iff]
        rintro xs h rfl
        exact ⟨.link (ih.mp h).1,(Nat.succ_le_succ (ih.mp h).2)⟩
      · rintro ⟨h,n⟩
        cases h with
        | link prior =>
          simp [walk,ih.mpr ⟨prior,Nat.le_of_succ_le_succ n⟩]

theorem admitted (h : ok f live c p = true) :
    p.all live = true ∧ ∃ xs, Chain f p xs ∧ xs.length ≤ 64 ∧ c ∉ xs ∧ xs.Nodup := by
  simp only [ok,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨direct,path,found,rest⟩ := h
  exact ⟨direct,_,(exact.mp found).1,(exact.mp found).2,rest⟩

theorem requiresParent (h : ok f live c (some p) = true) : live p = true :=
  (admitted h).1

theorem noSelf : ok f live c (some c) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨_,_,ch,_,n,_⟩ := admitted allowed
  cases ch
  exact n List.mem_cons_self

theorem stopped (gap : f p = none) (active : live p = true)
    (other : p ≠ c) : ok f live c (some p) = true := by
  simp [ok,walk,gap,active,Ne.symm other]

#print axioms exact
#print axioms admitted
#print axioms requiresParent
#print axioms noSelf
#print axioms stopped

end Wvn.QueueDependencies
