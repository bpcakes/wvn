/- PS-WIRE-CHK-02. Match validated NFC path segments. An absent pattern
   element consumes any number of input elements. At the outer level this
   is a whole-segment **. Within one name it represents *. -/
namespace Wvn.ScopeGlob

variable {A B : Type}

inductive Fits (eq : A → B → Bool) : List (Option A) → List B → Prop where
  | empty : Fits eq [] []
  | take : eq p x = true → Fits eq ps xs → Fits eq (some p::ps) (x::xs)
  | skip : Fits eq ps xs → Fits eq (none::ps) xs
  | more : Fits eq (none::ps) xs → Fits eq (none::ps) (x::xs)

def accepts (eq : A → B → Bool) : List (Option A) → List B → Bool
  | [],xs => xs.isEmpty
  | some _::_,[] => false
  | some p::ps,x::xs => eq p x && accepts eq ps xs
  | none::ps,[] => accepts eq ps []
  | none::ps,x::xs => accepts eq ps (x::xs) || accepts eq (none::ps) xs
termination_by ps xs => ps.length + xs.length
decreasing_by all_goals simp <;> omega

theorem sound (h : accepts eq ps xs = true) : Fits eq ps xs := by
  induction ps, xs using accepts.induct with
  | case1 xs =>
    cases xs
    · exact .empty
    · simp [accepts] at h
  | case2 => simp [accepts] at h
  | case3 p ps x xs ih =>
    rw [accepts, Bool.and_eq_true] at h
    exact .take h.1 (ih h.2)
  | case4 ps ih => exact .skip (ih (by rwa [accepts] at h))
  | case5 ps x xs left right =>
    rw [accepts, Bool.or_eq_true] at h
    exact h.elim (fun a => .skip (left a)) (fun b => .more (right b))

theorem complete (h : Fits eq ps xs) : accepts eq ps xs = true := by
  induction h with
  | empty => rw [accepts]; rfl
  | take ok _ ih => rw [accepts,ok,ih]; rfl
  | @skip ps xs _ ih => cases xs <;> simp [accepts,ih]
  | more _ ih => rw [accepts, ih]; simp

theorem exactMatch : accepts eq ps xs = true ↔ Fits eq ps xs :=
  ⟨sound,complete⟩

def segment (pat path : String) : Bool :=
  let atoms := pat.toList.map (fun x => if x = '*' then none else some x)
  accepts (· == ·) atoms path.toList

def glob (pat : String) (path : List String) : Bool :=
  let names := (pat.splitOn "/").map (fun x => if x = "**" then none else some x)
  accepts segment names path

def applyRule (path : List String) (before : Bool) (rule : String) :=
  let neg := rule.startsWith "!"
  let pat := if neg then rule.drop 1 else rule
  if glob pat path then !neg else before

def selected (whole : Bool) (rules : List String) (path : List String) :=
  whole || rules.foldl (applyRule path) false

theorem wholeTree : selected true rs xs = true := rfl

theorem lastRule : selected false (rs ++ [r]) xs = applyRule xs (selected false rs xs) r := by
  simp [selected]

theorem absorb (xs : List B) (eq : A → B → Bool) : accepts eq [none] xs = true := by
  apply complete
  induction xs with
  | nil => exact .skip .empty
  | cons _ _ ih => exact .more ih

theorem suffixMiss (h : ∀ r ∈ suffix, ∀ b, applyRule xs b r = b) :
    selected false (rs ++ suffix) xs = selected false rs xs := by
  unfold selected
  rw [List.foldl_append]
  generalize List.foldl (applyRule xs) false rs = b
  induction suffix with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,h r (by simp)]
    exact ih fun r m => h r (List.mem_cons_of_mem _ m)

#print axioms sound
#print axioms complete
#print axioms exactMatch
#print axioms wholeTree
#print axioms lastRule
#print axioms absorb
#print axioms suffixMiss

end Wvn.ScopeGlob
