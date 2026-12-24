import ExportBytes
/- sharded PROJ-08. Projection of the Export directory portion of HostFS.
   The complete map carries the exact immutable copy as a proof witness.
   Acknowledgment needs both parents. A crash may keep or roll back an
   unacknowledged rename, and the sweep may see any subset of the staging
   directories. No sweep transition has a complete-name removal argument. -/
namespace Wvn.ExportRoot
open WireFields ExportCommit

structure State (B : Type) where
  stage : List String
  copies : String → Option B
  issued : String → Bool
  ack : String → Bool
  quarantined : Bool
  online : Bool

variable {B : Type}

def canServe (s : State B) := s.online && !s.quarantined
def cold : State B := ⟨[],fun _ => none,fun _ => false,fun _ => false,false,false⟩

def allocate (s : State B) (k : String) : State B :=
  {s with stage := k :: s.stage, issued := fun j => if j = k then true else s.issued j}

def rename (s : State B) (k : String) (x : B) : State B :=
  {s with stage := s.stage.erase k, copies := fun j => if j = k then some x else s.copies j}

def flush (s : State B) (k : String) : State B :=
  {s with ack := fun j => if j = k then true else s.ack j}

def boot (s : State B) (removed : String → Bool) (flushed : Bool) : State B :=
  {s with stage := residue s.stage removed, quarantined := !reopened s.stage removed flushed, online := true}

def interrupt (s : State B) (remaining : List String) (kept : String → Bool) : State B :=
  {s with stage := remaining, online := false,
          copies := fun j => if s.ack j || kept j then s.copies j else none}

structure Parents where
  staging : Bool
  complete : Bool

inductive Step (valid : String → B → Prop) : State B → State B → Prop where
  | start (online : canServe s = true) (name : ulid k = true) (fresh : s.issued k = false)
      (absent : s.copies k = none) (free : k ∉ s.stage) : Step valid s (allocate s k)
  | publish (online : canServe s = true) (present : k ∈ s.stage)
      (unused : s.copies k = none) (sealed : valid k x) : Step valid s (rename s k x)
  | acknowledge (online : canServe s = true) (present : s.copies k = some x) {f : Parents}
      (both : f.staging = true ∧ f.complete = true) : Step valid s (flush s k)
  | cancel (present : k ∈ s.stage) : Step valid s {s with stage := s.stage.erase k}
  | failed {s : State B} : Step valid s {s with quarantined := true}
  | crash (remaining : List String) (kept : String → Bool) :
      Step valid s (interrupt s remaining kept)
  | sweep (offline : s.online = false) (removed : String → Bool) (flushed : Bool) :
      Step valid s (boot s removed flushed)

inductive Steps (valid : String → B → Prop) (s : State B) : State B → Prop where
  | refl : Steps valid s s
  | more {t u : State B} (prev : Steps valid s t) (next : Step valid t u) : Steps valid s u

variable {s t u : State B} {k : String} {x : B}

theorem service : canServe (boot s removed flushed) = true ↔
    (∀ j ∈ s.stage, removed j = true) ∧ flushed = true := by
  simp [canServe,boot,durableSweep]

theorem privacy (dirty : j ∈ (boot s removed flushed).stage) :
    (boot s removed flushed).quarantined = true ∧ canServe (boot s removed flushed) = false := by
  simp [boot,residue] at dirty
  have no : reopened s.stage removed flushed = false := Bool.eq_false_iff.mpr fun ok =>
    Bool.false_ne_true (dirty.2.symm.trans ((durableSweep.mp ok).1 j dirty.1))
  simp [boot,no,canServe]

theorem retains (h : Step valid s t) (d : s.ack k = true) (file : s.copies k = some x) :
    t.ack k = true ∧ t.copies k = some x := by
  cases h with
  | publish online present unused sealed =>
    rename_i j _
    have ne : k ≠ j := by intro eq; subst j; rw [unused] at file; contradiction
    simp [rename,ne,d,file]
  | acknowledge => simp [flush,d,file]
  | crash => simp [interrupt,d,file]
  | _ => exact ⟨d,file⟩

theorem durable (h : Steps valid s t) (d : s.ack k = true) (file : s.copies k = some x) :
    t.ack k = true ∧ t.copies k = some x := by
  induction h with
  | refl => exact ⟨d,file⟩
  | more _ step ih => exact retains step ih.1 ih.2

theorem neverReuse (h : Steps valid s t) (old : s.issued k = true) : t.issued k = true := by
  induction h with
  | refl => exact old
  | more _ step ih =>
    cases step with
    | start => simp [allocate,ih]
    | _ => exact ih

theorem integrity (h : Steps valid cold t) (found : t.copies k = some x) : valid k x := by
  induction h with
  | refl => contradiction
  | more _ step ih =>
    cases step with
    | publish online present unused sealed =>
      simp only [rename] at found
      split at found
      · cases Option.some.inj found
        subst k
        exact sealed
      · exact ih found
    | crash =>
      simp only [interrupt] at found
      split at found
      · exact ih found
      · contradiction
    | _ => exact ih found

theorem survivesSweep (s : State B) (r : String → Bool) (ok : Bool) :
    (boot s r ok).copies = s.copies := rfl

-- Older restores can drop every trace of an allocated and discarded
-- ID. In that case the sharded CORE-04 spent bit cannot be reconstructed
-- from directory enumeration, even when both parents are durable.
def directoryOnly (s : State B) := (s.stage,s.copies,s.quarantined)

def discarded (k : String) : State B := {cold with issued := fun j => decide (j = k)}

theorem reachableDiscard {valid : String → B → Prop} (name : ulid k = true) :
    Steps valid cold (discarded k) := by
  let opened : State B := boot cold (fun _ => true) true
  have a : Steps valid cold opened := .more .refl (.sweep rfl _ _)
  have b : Steps valid cold (allocate opened k) := .more a (.start rfl name rfl rfl (by simp [opened,boot,cold,residue]))
  have c := Steps.more b (Step.cancel (k := k) (by simp [allocate]))
  have d := Steps.more c (Step.crash [] (fun _ => true))
  simpa [opened,boot,cold,allocate,interrupt,discarded] using d

theorem needHistory (k : String) :
    directoryOnly (cold : State B) = directoryOnly (discarded k) ∧
    (cold : State B).issued k ≠ (discarded k : State B).issued k := by
  simp [directoryOnly,cold,discarded]

theorem noHistoryFromDirs (k : String) :
    ¬∃ recover : List String × (String → Option B) × Bool → Bool,
      ∀ s, recover (directoryOnly s) = s.issued k := by
  rintro ⟨recover,exact⟩
  apply (needHistory (B := B) k).2
  rw [← exact,← exact,(needHistory (B := B) k).1]

#print axioms service
#print axioms privacy
#print axioms retains
#print axioms durable
#print axioms neverReuse
#print axioms integrity
#print axioms survivesSweep
#print axioms reachableDiscard
#print axioms needHistory
#print axioms noHistoryFromDirs
end Wvn.ExportRoot
