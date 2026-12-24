import Projections
import Savepoints
/- §8. Event identity denotes one verified immutable event. A field key
   includes Repository, TaskUid and dimension. Causal predecessors are
   supplied by a validated history, independently of delivery order. -/
namespace Wvn.TaskJournal
open Projection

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

structure Link where
  repo : Nat
  task : Nat
  change : Nat
  slot : Nat
  lease : Nat
  deriving DecidableEq

structure Views where
  current : Nat → Option Link
  taskChanges : Nat → Nat → Nat → Prop

def consistent (views : Views) :=
  ∀ slot link, views.current slot = some link →
    link.slot = slot ∧ views.taskChanges link.repo link.task link.change

def assign (l : Link) (allowed : Bool) : Savepoints.Item Views Link Bool :=
  fun s => ⟨⟨fun slot => if slot = l.slot then some l else s.current slot,
    fun r t c => s.taskChanges r t c ∨ (r = l.repo ∧ t = l.task ∧ c = l.change)⟩,
    [l],allowed,allowed⟩

theorem linked (l : Link) (allowed : Bool) : Savepoints.preserves consistent (assign l allowed) := by
  intro s previous _ slot link hit
  by_cases same : slot = l.slot
  · have eq : l = link := by simpa [assign,same] using hit
    subst link
    exact ⟨same.symm,.inr ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨owner,record⟩ := previous slot link (by simpa [assign,same] using hit)
    exact ⟨owner,.inl record⟩

theorem durableLink {s t : Savepoints.View Views Link Bool}
    {xs : List (Savepoints.Item Views Link Bool)} (past : Savepoints.History s xs t)
    (initial : consistent s.db)
    (items : ∀ op, op ∈ xs → ∃ l approved, op = assign l approved) : consistent t.db := by
  rw [(Savepoints.durable past).1]
  apply Savepoints.allPrefixes consistent s xs initial
  intro op hit
  obtain ⟨l,ok,rfl⟩ := items op hit
  exact linked l ok

#print axioms merge
#print axioms noChoice
#print axioms resolve
#print axioms firstWriter
#print axioms stable
#print axioms linked
#print axioms durableLink
end Wvn.TaskJournal
