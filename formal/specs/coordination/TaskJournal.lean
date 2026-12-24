/- §10. Event identity denotes one verified immutable event. A field key
   includes Repository, TaskUid and dimension. Causal predecessors are
   supplied by a validated history, independently of delivery order. -/
namespace Wvn.TaskJournal
variable {Event Key : Type}

def Frontier (field : Event → Key) (precedes : Event → Event → Prop)
    (log : List Event) (key : Key) (e : Event) :=
  e ∈ log ∧ field e = key ∧ ¬∃ f, f ∈ log ∧ field f = key ∧ precedes e f

theorem deterministic (field : Event → Key) (precedes : Event → Event → Prop)
    (a b : List Event) (seen : ∀ e, e ∈ a ↔ e ∈ b) :
    Frontier field precedes a = Frontier field precedes b := by
  funext k e
  apply propext
  simp only [Frontier, seen]



structure Field where
  repo : Nat
  task : Nat
  dimension : Nat

variable {field : Nat → Field} {before : Nat → Nat → Prop} {log : List Nat}
variable {k : Field} {a b : Nat}

theorem merge (field : Nat → Field) (before : Nat → Nat → Prop) (xs ys : List Nat) :
    Frontier field before (xs ++ ys) = Frontier field before (ys ++ xs) ∧
    Frontier field before (xs ++ ys ++ xs) = Frontier field before (xs ++ ys) := by
  constructor <;> apply deterministic <;> intro i <;> simp only [List.mem_append] <;> grind

-- A conflicting dimension cannot be projected as a single exclusive
-- value until both branches have been resolved or a rule is supplied.
theorem noChoice (value : Nat → Nat)
    (x : Frontier field before log k a) (y : Frontier field before log k b)
    (different : value a ≠ value b) :
    ¬ ∃ v, ∀ e, Frontier field before log k e → value e = v := by
  rintro ⟨v,single⟩
  exact different ((single _ x).trans (single _ y).symm)

theorem resolve (key : field a = k) (valid : ¬before a a)
    (namesAll : ∀ i, i ∈ log → field i = k → before i a)
    (noFuture : ∀ i, i ∈ log → ¬before a i) :
    ∀ e, Frontier field before (a :: log) k e ↔ e = a := by
  intro e
  constructor
  · rintro ⟨member,same,head⟩
    rcases List.mem_cons.mp member with rfl|prior
    · rfl
    · exact False.elim (head ⟨a,.head _,key,namesAll _ prior same⟩)
  · rintro rfl
    refine ⟨.head _,key,?_⟩
    rintro ⟨i,member,_,after⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact valid after
    · exact noFuture _ old after

-- Single-authority --external-ref --if-absent. A key here denotes the
-- exact normalized (Repository, external reference) pair.
abbrev Registry := Nat → Option Nat
def reserve (s : Registry) (key uid : Nat) : Registry × Nat :=
  match s key with
  | some present => (s,present)
  | none => (fun k => if k = key then some uid else s k,uid)

theorem firstWriter (s : Registry) (key candidate : Nat) :
    (reserve s key candidate).1 key = some (reserve s key candidate).2 := by
  unfold reserve
  split <;> simp [*]

theorem stable {s : Registry} {key uid : Nat} (hit : s key = some uid)
    (requests : List (Nat × Nat)) :
    let later := requests.foldl (fun r q => (reserve r q.1 q.2).1) s
    later key = some uid ∧ ∀ candidate, reserve later key candidate = (later,uid) := by
  have keep : ∀ (r : Registry) (q : Nat × Nat), r key = some uid →
      (reserve r q.1 q.2).1 key = some uid := by
    intro r q known
    unfold reserve
    split
    · exact known
    · rename_i missing
      have diff : key ≠ q.1 := by intro same; rw [same,missing] at known; contradiction
      simp [diff,known]
  induction requests generalizing s with
  | nil => exact ⟨hit,fun _ => by simp [reserve,hit]⟩
  | cons q qs ih => exact ih (keep s q hit)

#print axioms deterministic
#print axioms merge
#print axioms noChoice
#print axioms resolve
#print axioms firstWriter
#print axioms stable

end Wvn.TaskJournal
