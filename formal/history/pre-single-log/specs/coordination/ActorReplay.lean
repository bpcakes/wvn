import Footprints
import QueueJournal
/- sharded WIRE-REP-05, sharded MUT-COORD-01 and sharded PROJ-06 disagree about
   ledger keys. These IDs are opaque symbols. No digest collisions or
   interpretation of request_hash as an actor index are needed for
   the two-entry witness. -/
namespace Wvn.ActorReplay
open Footprints JournalFrame

structure Request where
  actor : Nat
  idem : Nat
  digest : Nat
  deriving DecidableEq

structure Issue where
  name : Nat
  request : Request
  value : Nat
  deriving DecidableEq

def payload (x : Issue) := (x.name,x.request.idem,x.request.digest,x.value)
def actorKey (q : Request) := (q.actor,q.idem)
def wireKey (x : Issue) := (x.name,x.request.idem)

def keys (x : Issue) : SetPair :=
  let ks := [Key.repo (.seqKey x.name x.request.idem),Key.repo (.seqHigh x.name)]
  ⟨ks,ks⟩

inductive Reply where
  | fresh
  | replay (value : Nat)
  | conflict
  deriving DecidableEq

def consult (x : Issue) (q : Request) :=
  if actorKey x.request = actorKey q then
    if x.request.digest = q.digest then Reply.replay x.value else .conflict
  else Reply.fresh

def first : Issue := ⟨1,⟨7,5,21⟩,1⟩
def second : Issue := ⟨2,⟨7,5,22⟩,1⟩

-- Empty sequences and no prior request. Both value=1 checks at the
-- same authenticated Repository prefix pass. Serial evaluation can
-- never produce this frame, in either order.
theorem collision : isolated [keys first,keys second] = true ∧
    first.value = 0+1 ∧ second.value = 0+1 ∧
    wireKey first ≠ wireKey second ∧ first.request.digest ≠ second.request.digest ∧
    consult first second.request = .conflict ∧ consult second first.request = .conflict := by decide

theorem differentActors :
    wireKey first = wireKey {first with request := ⟨8,5,22⟩} ∧
      consult first ⟨8,5,22⟩ = .fresh := by decide

-- Conditional impossibility for a wire-only replay function. The
-- published type does not carry an actor or a reversible actor map.
theorem missingActor :
    ¬∃ f : (Nat × Nat × Nat × Nat) → Request → Reply,
      ∀ x q, f (payload x) q = consult x q := by
  rintro ⟨f,correct⟩
  let other : Issue := {first with request := ⟨8,5,21⟩}
  have same : payload first = payload other := rfl
  have a := correct first ⟨7,5,99⟩
  have b := correct other ⟨7,5,99⟩
  rw [same,b] at a
  contradiction

-- Two fully independent entries may issue on the same ordinal. Even
-- changing the idempotency key cannot repair an ordinal-only ledger.
def other : Issue := ⟨2,⟨8,6,22⟩,1⟩
theorem oneOrdinal : isolated [keys first,keys other] = true ∧
    consult first other.request = .fresh ∧ consult other first.request = .fresh ∧
    (∀ n, ¬∃ project : Nat → Nat × Nat, project n = (first.request.idem,first.value) ∧
      project n = (other.request.idem,other.value)) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro n ⟨p,h₁,h₂⟩
  have := h₁.symm.trans h₂
  contradiction

-- Candidate actor-qualified replay for one Repository. The same
-- request key is shared by every sequence and Claim operation.
structure Ledger where
  high : Nat → Nat
  replies : (Nat × Nat) → Option (Nat × Nat)

def lookup (s : Ledger) (q : Request) :=
  match s.replies (actorKey q) with
  | none => Reply.fresh
  | some (digest,value) => if digest = q.digest then .replay value else .conflict

def applyIssue (s : Ledger) (x : Issue) : Option Ledger :=
  if s.replies (actorKey x.request) = none ∧ s.high x.name < maxSQL-1 ∧
      x.value = s.high x.name + 1 then
    some ⟨fun k => if k = x.name then x.value else s.high k,
      fun k => if k = actorKey x.request then some (x.request.digest,x.value) else s.replies k⟩
  else none

def fold (s : Ledger) : List Issue → Option Ledger
  | [] => some s
  | x :: xs => (applyIssue s x).bind (fun t => fold t xs)

def Extends (s t : Ledger) :=
  (∀ name, s.high name ≤ t.high name) ∧
  ∀ k v, s.replies k = some v → t.replies k = some v

theorem extendsOne (ok : applyIssue s x = some t) : Extends s t ∧
    t.replies (actorKey x.request) = some (x.request.digest,x.value) ∧
    t.high x.name = x.value ∧ 0 < x.value ∧ x.value < maxSQL := by
  unfold applyIssue at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    refine ⟨⟨fun k => ?_,fun k v old => ?_⟩,by simp,by simp,by omega,by omega⟩
    · by_cases eq : k = x.name <;> simp [eq,h.2.2]
    · have diff : k ≠ actorKey x.request := by intro eq; rw [eq,h.1] at old; contradiction
      simp [diff,old]
  · contradiction

theorem extendsAll (ok : fold s xs = some t) :
    Extends s t ∧ ∀ x ∈ xs, t.replies (actorKey x.request) = some (x.request.digest,x.value) := by
  induction xs generalizing s with
  | nil =>
    cases ok
    exact ⟨⟨fun _ => Nat.le_refl _,fun _ _ h => h⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,record,_⟩ := extendsOne head
    obtain ⟨b,rest⟩ := ih tail
    refine ⟨⟨fun k => Nat.le_trans (a.1 k) (b.1 k),fun k v h => b.2 k v (a.2 k v h)⟩,?_⟩
    intro y member
    rcases List.mem_cons.mp member with rfl|later
    · exact b.2 _ _ record
    · exact rest y later

theorem sameReply (ok : fold s xs = some t) (member : x ∈ xs) :
    lookup t x.request = .replay x.value ∧
    (∀ q, actorKey q = actorKey x.request → q.digest ≠ x.request.digest →
      lookup t q = .conflict) := by
  have ledger := (extendsAll ok).2 x member
  constructor
  · simp [lookup,ledger]
  · intro q same diff
    simp [lookup,same,ledger,Ne.symm diff]

theorem cut : fold s (a ++ b) = (fold s a).bind (fun t => fold t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih => cases h : applyIssue s x <;> simp [fold,h,ih]

theorem exclusion : fold s [first,second] = none := by
  cases h : applyIssue s first with
  | none => simp [fold,h]
  | some t =>
    have recorded := (extendsOne h).2.1
    have same : actorKey second.request = actorKey first.request := rfl
    simp only [fold,h,Option.bind_some]
    simp [applyIssue,same,recorded]

#print axioms collision
#print axioms differentActors
#print axioms missingActor
#print axioms oneOrdinal
#print axioms extendsOne
#print axioms extendsAll
#print axioms sameReply
#print axioms cut
#print axioms exclusion
end Wvn.ActorReplay
