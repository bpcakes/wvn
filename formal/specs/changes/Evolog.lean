import Closure
/- §3.3. Per-Change parent edges point from newer to older Revisions.
   The Branch base is independent of the Change's Evolog parents.
   Appending an offline edit may use a proper subset of the heads.
   Reconcile requires an equality comparison with the full set. -/
namespace Wvn.Evolog
open Graph
variable {R : Type}

structure Log (R : Type) where
  known : R → Prop
  head : R → Prop
  parent : R → R → Prop
  rank : R → Nat
  next : Nat

def start : Log R := ⟨fun _ => False, fun _ => False, fun _ _ => False, fun _ => 0, 0⟩

open Classical in
noncomputable def add (s : Log R) (r : R) (parents : R → Prop) : Log R where
  known x := s.known x ∨ x = r
  head x := (s.head x ∧ ¬ parents x) ∨ x = r
  parent x y := s.parent x y ∨ (x = r ∧ parents y)
  rank x := if x = r then s.next else s.rank x
  next := s.next + 1

structure Safe (s : Log R) : Prop where
  ranked : ∀ x, s.known x → s.rank x < s.next
  edges : ∀ x y, s.parent x y → s.known x ∧ s.known y ∧ s.rank y < s.rank x
  frontier : ∀ x, s.head x ↔ s.known x ∧ ¬ ∃ y, s.parent y x
  visible : ∀ x, s.known x → From s.parent s.head x

variable {s : Log R} {r : R} {parents : R → Prop}

theorem init : Safe (start : Log R) := by
  constructor <;> simp [start]

theorem liftPath {x y : R} (p : Reach s.parent x y) :
    Reach (add s r parents).parent x y := by
  induction p with
  | root => exact .root
  | edge _ h ih => exact .edge ih (.inl h)

theorem preserve (inv : Safe s) (fresh : ¬s.known r)
    (existsParent : ∀ x, parents x → s.known x) : Safe (add s r parents) := by
  have ne : ∀ x, s.known x → x ≠ r := fun _ h eq => fresh (eq ▸ h)
  constructor
  · rintro x (old | eq)
    · simpa [add, ne x old] using Nat.lt_succ_of_lt (inv.ranked x old)
    · subst x
      simp [add]
  · rintro x y (old | ⟨eq,h⟩)
    · obtain ⟨a,b,lt⟩ := inv.edges x y old
      exact ⟨.inl a, .inl b, by simpa [add, ne x a, ne y b] using lt⟩
    · subst x
      have hy := existsParent y h
      exact ⟨.inr rfl, .inl hy, by simpa [add, ne y hy] using inv.ranked y hy⟩
  · intro x
    constructor
    · rintro (⟨old,keep⟩ | eq)
      · have f := (inv.frontier x).mp old
        refine ⟨.inl f.1, ?_⟩
        rintro ⟨y, edge | ⟨_, hit⟩⟩
        · exact f.2 ⟨y, edge⟩
        · exact keep hit
      · subst x
        refine ⟨.inr rfl, ?_⟩
        rintro ⟨y, edge | ⟨_, hit⟩⟩
        · exact fresh (inv.edges y r edge).2.1
        · exact fresh (existsParent r hit)
    · rintro ⟨old | eq, noChild⟩
      · exact .inl ⟨(inv.frontier x).mpr ⟨old, fun ⟨y,h⟩ => noChild ⟨y,.inl h⟩⟩,
          fun hit => noChild ⟨r,.inr ⟨rfl, hit⟩⟩⟩
      · exact .inr eq
  · rintro x (old | eq)
    · obtain ⟨h,head,path⟩ := inv.visible x old
      by_cases used : parents h
      · exact ⟨r, .inr rfl, Graph.trans (.edge .root (.inr ⟨rfl,used⟩)) (liftPath path)⟩
      · exact ⟨h, .inl ⟨head,used⟩, liftPath path⟩
    · exact ⟨x, .inr eq, .root⟩

inductive History : Log R → Prop where
  | empty : History start
  | append {s : Log R} {r : R} {parents : R → Prop} (prev : History s)
      (fresh : ¬s.known r) (existsParent : ∀ x, parents x → s.known x) :
      History (add s r parents)

theorem allHistories (h : History s) : Safe s := by
  induction h with
  | empty => exact init
  | append _ fresh valid ih => exact preserve ih fresh valid

theorem reconcile (s : Log R) (r : R) (observed : R → Prop) (same : observed = s.head) :
    ∀ x, (add s r observed).head x ↔ x = r := by
  subst observed
  simp [add]

theorem concurrent {x : R} (head : s.head x) (unseen : ¬parents x) :
    (add s r parents).head x := .inl ⟨head,unseen⟩

theorem acyclic (ok : Safe s) {x y : R} (edge : s.parent x y) :
    ¬ Reach s.parent y x := by
  have down : ∀ a b, Reach s.parent a b → s.rank b ≤ s.rank a := by
    intro a b path
    induction path with
    | root => exact Nat.le_refl _
    | edge _ e ih => exact Nat.le_trans (Nat.le_of_lt (ok.edges _ _ e).2.2) ih
  exact fun back => Nat.not_lt_of_ge (down y x back) (ok.edges x y edge).2.2

#print axioms init
#print axioms liftPath
#print axioms preserve
#print axioms allHistories
#print axioms reconcile
#print axioms concurrent
#print axioms acyclic

end Wvn.Evolog
