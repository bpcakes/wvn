import StorageSafety
/- §3.1. A time-indexed refinement of the retained-set projection.
   The authoritative ledger is not inside the database being restored.
   Multiple distinct IDs may refer to extensionally identical cuts. -/
namespace Wvn.Retention
open Store Graph
variable {M P : Type}

structure Entry (M P : Type) where
  id : Nat
  image : Image M P
  deadline : Nat

def protects (ledger : List (Entry M P)) (now : Nat) (i : Image M P) :=
  ∃ e, e ∈ ledger ∧ e.image = i ∧ now < e.deadline

-- This is only the retention projection. Snapshot.lean separately
-- requires the two completed uploads and their binding to the same cut.
structure LiveEntry (ledger : List (Entry M P)) (now : Nat) (e : Entry M P) : Prop where
  recorded : e ∈ ledger
  timely : now < e.deadline
  unique : ∀ a, a ∈ ledger → a.id = e.id → a = e

inductive Edit : List (Entry M P) → Nat → List (Entry M P) → Nat → Prop where
  | keep (l t) : Edit l t l t
  | append (l t) (e : Entry M P) (fresh : ∀ a, a ∈ l → a.id ≠ e.id)
      (future : t < e.deadline) : Edit l t (e :: l) t
  | sweep (l : List (Entry M P)) (t u : Nat) (monotone : t ≤ u) :
      Edit l t (l.filter (fun a => decide (u < a.deadline))) u

variable {l m : List (Entry M P)} {t u : Nat} {e : Entry M P}

theorem keepValid (edit : Edit l t m u) : t ≤ u ∧
    ∀ a, a ∈ l → u < a.deadline → a ∈ m := by
  cases edit with
  | keep => exact ⟨Nat.le_refl _,fun _ mem _ => mem⟩
  | append => exact ⟨Nat.le_refl _,fun _ mem _ => .tail _ mem⟩
  | sweep =>
    exact ⟨by assumption, fun _ mem alive => List.mem_filter.mpr ⟨mem,decide_eq_true alive⟩⟩

-- Relate every intervening catalog/Pack step to the independent ledger.
-- A normal restore copies no ledger from the old database (Edit.keep).
inductive Future (child : M → M → Prop) (inside : P → M → Prop)
    (source : World M P) (l : List (Entry M P)) (t : Nat) :
    World M P → List (Entry M P) → Nat → Prop where
  | initial : Future child inside source l t source l t
  | next {s y m u n v} (prior : Future child inside source l t s m u)
      (edit : Edit m u n v) (step : Step child inside s y)
      (registry : y.retained = protects n v) :
      Future child inside source l t y n v

variable {child : M → M → Prop} {inside : P → M → Prop} {source y : World M P}

theorem untilDeadline (receipt : LiveEntry l t e)
    (prior : History child inside source) (registry : source.retained = protects l t)
    (trace : Future child inside source l t y m u) (live : u < e.deadline) :
    History child inside y ∧ e ∈ m ∧ y.retained e.image := by
  induction trace with
  | initial =>
    exact ⟨prior,receipt.recorded,by rw [registry]; exact ⟨e,receipt.recorded,rfl,live⟩⟩
  | next _ change step linked ih =>
    obtain ⟨time,kept⟩ := keepValid change
    obtain ⟨history,recorded,_⟩ := ih (Nat.lt_of_le_of_lt time live)
    have mem := kept e recorded live
    exact ⟨.next history step,mem,by rw [linked]; exact ⟨e,mem,rfl,live⟩⟩

theorem anyRestore (receipt : LiveEntry l t e)
    (prior : History child inside source) (registry : source.retained = protects l t)
    (trace : Future child inside source l t y m u) (live : u < e.deadline) :
    (∀ p, e.image.packs p → y.bytes p ∧ ¬ y.deleting p) ∧
    (∀ b, From child e.image.roots b → ReadableAt inside (restore y e.image) b) := by
  obtain ⟨history,_,kept⟩ := untilDeadline receipt prior registry trace live
  exact ⟨fun _ hp => manifestDurable history kept hp,
         (restoresExactly history kept).2.2.2.2.1⟩

#print axioms keepValid
#print axioms untilDeadline
#print axioms anyRestore
end Wvn.Retention
