import ScopeGlob

/- PS-WIRE-CHK-02. Compute all suffix results once per pattern atom.
   The compiled matcher uses two columns. Its invariant also covers empty
   suffixes, so neither kind of wildcard needs recursive backtracking. -/
namespace Wvn.ScopeColumns
open ScopeGlob
variable {A B : Type} (eq : A → B → Bool)

def spec (ps : List (Option A)) : List B → List Bool
  | [] => [accepts eq ps []]
  | x::xs => accepts eq ps (x::xs) :: spec ps xs

def widen : List Bool → List Bool
  | [] => []
  | v::vs =>
    let tail := widen vs
    (v || tail.headD false)::tail

def compare (p : A) : List B → List Bool → List Bool
  | x::xs,_::ys => (eq p x && ys.headD false)::compare p xs ys
  | _,_ => [false]

def column (xs : List B) : List (Option A) → List Bool
  | [] => List.replicate xs.length false ++ [true]
  | none::ps => widen (column xs ps)
  | some p::ps => compare eq p xs (column xs ps)

theorem head : (spec eq ps xs).headD false = accepts eq ps xs := by
  cases xs <;> rfl

theorem base : column eq xs [] = spec eq [] xs := by
  simp only [column]
  induction xs with
  | nil => simp [spec,accepts]
  | cons x xs ih => simp [spec, accepts, List.replicate_succ, ih]

theorem wildcard : widen (spec eq ps xs) = spec eq (none::ps) xs := by
  induction xs with
  | nil => simp [spec,widen,accepts]
  | cons x xs ih =>
    rw [spec, widen, spec, ih, head]
    conv => rhs; lhs; rw [accepts]

theorem literal : compare eq p xs (spec eq ps xs) = spec eq (some p::ps) xs := by
  induction xs with
  | nil => simp [spec,compare,accepts]
  | cons x xs ih =>
    rw [spec, compare, spec, ih, head]
    conv => rhs; lhs; rw [accepts]

theorem correct : column eq xs ps = spec eq ps xs := by
  induction ps with
  | nil => exact base eq
  | cons p ps ih =>
    cases p
    · rw [column,ih,wildcard]
    · rw [column,ih,literal]

def fast (ps : List (Option A)) (xs : List B) := (column eq xs ps).headD false

theorem compute : fast eq ps xs = accepts eq ps xs := by rw [fast, correct, head]

theorem size : (column eq xs ps).length = xs.length+1 := by
  rw [correct]
  induction xs <;> simp_all [spec]

def name (pat item : String) : Bool :=
  fast (· == ·) (pat.toList.map (fun x => if x = '*' then none else some x)) item.toList

def rule (pat : String) (path : List String) : Bool :=
  fast name ((pat.splitOn "/").map (fun x => if x = "**" then none else some x)) path

theorem agree : rule p x = glob p x := by
  have nameOK : name = segment := by
    funext a b
    exact compute _ (xs := b.toList)
  rw [rule,nameOK,compute,glob]

def includePath (whole : Bool) (rules path : List String) : Bool :=
  whole || rules.foldl (fun prior r =>
    let neg := r.startsWith "!"
    if rule (if neg then r.drop 1 else r) path then !neg else prior) false

theorem selection :
    includePath whole rules path = selected whole rules path := by
  simp only [includePath,selected,agree]
  rfl

#print axioms head
#print axioms base
#print axioms wildcard
#print axioms literal
#print axioms correct
#print axioms compute
#print axioms size
#print axioms agree
#print axioms selection

end Wvn.ScopeColumns
