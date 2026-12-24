import AuthorityLog
/- Single-shard singleton-frame restriction. Slots are local to the shard.
   Candidate authority journal. A slot is one immutable, conditional object,
   keyed by ordinal alone. The key must not vary with payload or generation.
   Requests come only from an observed contiguous prefix. Storage can finish
   them in any order, including after a lost response and a restore. -/
namespace Wvn.AuthoritySlots
open AuthorityLog
abbrev Slots := Nat → Option Op
abbrev Log := List Op

def view (events : Log) : Slots := fun i => events[i]?

-- No length/CAS primitive, no read of other keys inside the operation.
def create (store : Slots) (n : Nat) (op : Op) : Slots :=
  fun i => if i = n ∧ (store n).isNone then some op else store i

def extendsView (small large : Slots) :=
  ∀ i e, small i = some e → large i = some e

def proposal (s : Slots) (observed : Log) := extendsView (view observed) s

theorem immutable (s : Slots) (n : Nat) (op : Op) : extendsView s (create s n op) := by
  intro i e found
  by_cases same : i = n
  · subst i
    simp [create,found]
  · simp [create,same,found]

theorem stillValid {s : Slots} {prefixLog : Log} (h : proposal s prefixLog) (n : Nat) (op : Op) :
    proposal (create s n op) prefixLog :=
  fun i e found => immutable s n op _ _ (h i e found)

theorem colliding {s : Slots} {n : Nat} {e : Op} (present : s n = some e) (op : Op) :
    create s n op = s := by funext i; simp [create,present]

theorem fresh (events : Log) (op : Op) :
    create (view events) events.length op = view (events ++ [op]) := by
  funext i
  by_cases same : i = events.length
  · subst i
    simp [create,view]
  · by_cases less : i < events.length
    · simp [create,same,view,List.getElem?_append_left less]
    · have h : (events ++ [op]).length ≤ i := by rw [List.length_append]; simp; omega
      simp [create,view,same,List.getElem?_eq_none h,
        List.getElem?_eq_none (Nat.le_of_not_gt less)]

theorem noHole {observed events : Log} (ok : proposal (view events) observed) :
    observed.length ≤ events.length := by
  apply Nat.le_of_not_gt
  intro long
  have mismatch := ok _ _ (List.getElem?_eq_getElem long)
  simp [view] at mismatch

theorem refinement {observed events : Log} (ok : proposal (view events) observed) (op : Op) :
    create (view events) observed.length op = view (appendAt events observed.length op) := by
  rcases Nat.eq_or_lt_of_le (noHole ok) with same | lt
  · rw [same,fresh,appendAt,if_pos rfl]
  · rw [colliding (s := view events) (List.getElem?_eq_getElem lt),appendAt,if_neg (Nat.ne_of_lt lt)]

inductive History : Slots → Log → Prop where
  | start : History (fun _ => none) []
  | complete {s : Slots} {events : Log} (prior : History s events)
      (observed : Log) (issued : proposal s observed) (op : Op) :
      History (create s observed.length op) (appendAt events observed.length op)

theorem coherent {s : Slots} {events : Log} (h : History s events) :
    s = view events ∧ Rollback.Sound (replay events).authority := by
  refine ⟨?_,(invariant events).2⟩
  induction h with
  | start => rfl
  | complete _ _ ok op ih =>
    subst_vars
    exact refinement ok op

theorem unique {s : Slots} {xs ys : Log} (x : History s xs) (y : History s ys) :
    xs = ys := by
  have h := (coherent x).1.symm.trans (coherent y).1
  exact List.ext_getElem? (fun i => congrFun h i)

theorem delayed (observed tail : Log) (first late : Op) :
    create (view (observed ++ first :: tail)) observed.length late =
      view (observed ++ first :: tail) := by
  apply colliding (e := first)
  simp [view]

theorem install (log : Log) (pending : List Op) (late : Op) :
    let durable := create (view log) log.length .barrier
    let restored := replay (log ++ [.barrier])
    durable = view (log ++ [.barrier]) ∧
    create (view (log ++ .barrier :: pending)) log.length late =
      view (log ++ .barrier :: pending) ∧
    restored.authority.generation = (replay log).authority.generation+1 ∧
    restored.authority.projection = (replay log).authority.durable ∧
    restored.scopes = (replay log).scopes ∧ restored.revoked = (replay log).revoked := by
  have ok := resumeExact log
  simp only [appendAt] at ok
  exact ⟨fresh _ _,delayed _ _ _ _,ok⟩

-- Blindly choosing a future key is outside the refinement. A conditional
-- create on an empty store accepts ordinal 1 even with no ordinal 0.
theorem gap : ¬∃ events, create (view []) 1 .barrier = view events := by
  rintro ⟨events,eq⟩
  cases events with
  | nil => have := congrFun eq 1; simp [create,view] at this
  | cons _ _ => have := congrFun eq 0; simp [create,view] at this

#print axioms immutable
#print axioms stillValid
#print axioms colliding
#print axioms fresh
#print axioms noHole
#print axioms refinement
#print axioms coherent
#print axioms unique
#print axioms delayed
#print axioms install
#print axioms gap
end Wvn.AuthoritySlots
