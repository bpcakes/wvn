import QueueLanding

/- PS-MUT-00, PS-WIRE-LOG-05. Repository-local effects and their
   restriction to a disclosed Repository. A withdrawn or evicted parent
   and a co-landing partner are never indirect removal instructions. -/
namespace Wvn.QueueFrame
open QueueProjection QueueAuthority QueueCohort

structure Block where
  exits : List Exit
  fresh : List Row
  landed : List Position

def scope (r : String) (b : Block) : Block :=
  ⟨b.exits.filter (fun e => e.repo == r),localRows r b.fresh,
    QueueLanding.visible r b.landed⟩

def advance (b : Block) (x : Row) : Option Row :=
  if b.landed.any (fun p => identifies p x) then none else transform b.exits x

theorem kept (miss : ∀ e ∈ b.exits, targets x e = false)
    (openSlot : ∀ p ∈ b.landed, identifies p x = false) : advance b x = some x := by
  have h : b.landed.any (fun p => identifies p x) = false := by simpa using openSlot
  simp [advance,h,untouched miss]

theorem sameSite (ok : advance b x = some y) :
    y.repo = x.repo ∧ y.branch = x.branch ∧ y.change = x.change ∧
    y.number = x.number ∧ y.parent = x.parent ∧ y.group = x.group := by
  unfold advance transform at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok; simp
    · simp [Option.map_eq_some_iff] at ok
      obtain ⟨_,_,rfl⟩ := ok
      simp

theorem sameExit {x : Row} {es : List Exit} (site : x.repo = r) :
    (es.filter (fun e : Exit => e.repo == r)).find? (targets x) = es.find? (targets x) := by
  subst r
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.repo = x.repo
    · simp [h,List.find?_cons,ih]
    · simp [h,targets,beq_eq_false_iff_ne.mpr (Ne.symm h)] at ih ⊢
      exact ih

theorem sameLand (site : x.repo = r) :
    (QueueLanding.visible r ps).any (fun p => identifies p x) =
    ps.any (fun p => identifies p x) := by
  subst r
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.repo = x.repo
    · simp [QueueLanding.visible,h] at ih ⊢
      rw [ih]
    · simp [QueueLanding.visible,h,identifies,same,beq_eq_false_iff_ne.mpr (Ne.symm h)] at ih ⊢
      exact ih

theorem localAction (site : x.repo = r) : advance (scope r b) x = advance b x := by
  simp only [scope,advance,transform,sameLand site,sameExit site]

theorem localResult :
    (localRows r xs).filterMap (advance (scope r b)) =
      localRows r (xs.filterMap (advance b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : advance b x with
    | none =>
      by_cases eq : x.repo = r
      · simp [localRows,eq,localAction eq,h] at ih ⊢
        exact ih
      · simp [localRows,eq,h] at ih ⊢
        exact ih
    | some y =>
      have site := (sameSite h).1
      by_cases eq : x.repo = r
      · simp [localRows,eq,localAction eq,h,site] at ih ⊢
        exact ih
      · simp [localRows,eq,h,site] at ih ⊢
        exact ih

#print axioms kept
#print axioms sameSite
#print axioms sameExit
#print axioms sameLand
#print axioms localAction
#print axioms localResult
end Wvn.QueueFrame
