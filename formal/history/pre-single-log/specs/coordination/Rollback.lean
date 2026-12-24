import Coordination
/- §§3.1 and 8. Proposed cutover. Model one named Sequence allocator
   and one Task. Extend pointwise to independent names. The durable
   authority owns the high-water mark, acknowledgements and retry map,
   exact current Claim and a fencing generation. SQLite has a restorable
   projection. Every participant must check the generation at effect time. -/
namespace Wvn.Rollback
open Coordination

structure Ledger where
  allocator : Counter
  task : Task

structure State where
  generation : Nat
  durable : Ledger
  projection : Ledger
  online : Prop

def Allowed (s : State) (token : Nat) := s.online ∧ token = s.generation

def install (s : State) (old : Ledger) : State :=
  ⟨s.generation+1,s.durable,old,False⟩

def resume (s : State) : State :=
  {s with projection := s.durable,online := True}

def commit (s : State) (new : Ledger) :=
  {s with projection := new,durable := new}

def allocate (s : State) (k : Nat) :=
  commit s {s.durable with allocator := (issue s.durable.allocator k).1}

inductive Step : State → State → Prop where
  | hold (s) : Step s s
  | restore (s old) : Step s (install s old)
  | activate (s) : Step s (resume s)
  | number {s : State} (token k : Nat) (ok : Allowed s token) : Step s (allocate s k)
  | acquire {s : State} (token a e : Nat) (ok : Allowed s token) :
      Step s (commit s {s.durable with task := take s.durable.task a e true})
  | giveUp {s : State} (token : Nat) (c : Claim) (ok : Allowed s token) :
      Step s (commit s {s.durable with task := release s.durable.task c})

structure Sound (s : State) : Prop where
  matchesLedger : s.online → s.projection = s.durable
  assigned : Good s.durable.allocator
  generations : ∀ c, s.durable.task.current = some c →
    c.generation ≤ s.durable.task.high ∧ c.fence < s.durable.task.nextFence

def first : Ledger := ⟨initial,⟨none,0,0⟩⟩
def start : State := ⟨0,first,first,True⟩

variable {s u : State}

theorem init : Sound start := by
  constructor <;> simp [start,first,Good,initial]

theorem safe (inv : Sound s) (move : Step s u) : Sound u := by
  cases move with
  | hold => exact inv
  | restore => exact ⟨fun h => False.elim h,inv.assigned,inv.generations⟩
  | activate => exact ⟨fun _ => rfl,inv.assigned,inv.generations⟩
  | number => exact ⟨fun _ => rfl,safeIssue inv.assigned _,inv.generations⟩
  | acquire token a e ok =>
    refine ⟨fun _ => rfl,inv.assigned,?_⟩
    intro c h
    cases empty : s.durable.task.current with
    | none =>
      simp [commit,take,empty] at h
      subst c
      simp [commit,take,empty]
    | some existing =>
      simp [commit,take,empty] at h
      subst c
      simpa [commit,take,empty] using inv.generations existing empty
  | giveUp token old ok =>
    refine ⟨fun _ => rfl,inv.assigned,?_⟩
    intro c h
    by_cases exactClaim : s.durable.task.current = some old
    · simp [commit,release,exactClaim] at h
    · exact inv.generations _ (by simpa [commit,release,exactClaim] using h) |>
        fun bounds => by simpa [commit,release,exactClaim] using bounds

inductive Later (s : State) : State → Prop where
  | start : Later s s
  | next {x y : State} (prior : Later s x) (move : Step x y) : Later s y

theorem always (run : Later start s) : Sound s := by
  induction run with
  | start => exact init
  | next _ step ih => exact safe ih step

theorem increases (later : Later s u) :
    s.generation ≤ u.generation ∧ s.durable.allocator.high ≤ u.durable.allocator.high := by
  induction later with
  | start => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | next _ step ih =>
    cases step with
    | hold | activate | acquire | giveUp => exact ⟨ih.1,ih.2⟩
    | restore => exact ⟨Nat.le.step ih.1,ih.2⟩
    | number =>
      refine ⟨ih.1,?_⟩
      simp only [allocate,commit,issue]
      split
      · exact ih.2
      · exact Nat.le.step ih.2

-- No request carrying an older authority generation can make an effect
-- after installation, including after a further restore.
theorem retired (old : Ledger) {token : Nat} (issued : token ≤ s.generation)
    (later : Later (install s old) u) : ¬ Allowed u token := by
  have bound : s.generation + 1 ≤ u.generation := (increases later).1
  intro allowed
  have eq := allowed.2
  omega

theorem retained {key n : Nat} (row : s.durable.allocator.assigned key = some n)
    (later : Later s u) : u.durable.allocator.assigned key = some n := by
  induction later with
  | start => exact row
  | next _ step ih =>
    cases step with
    | number => exact stable ih _
    | hold | activate | acquire | giveUp | restore => exact ih

theorem replay {key n : Nat} (earlier : s.durable.allocator.assigned key = some n)
    (later : Later s u) (sound : Sound u) (openNow : u.online) :
    issue u.projection.allocator key = (u.durable.allocator,n) ∧
    (∀ other, u.projection.allocator.assigned other = some n → other = key) := by
  rw [sound.matchesLedger openNow]
  have present := retained earlier later
  exact ⟨by simp [issue,present],fun other same => sound.assigned.2 other key n same present⟩

theorem allocated (s : State) (k : Nat) :
    (allocate s k).durable.allocator.assigned k = some (issue s.durable.allocator k).2 := by
  unfold allocate
  simp only [commit,issue]
  split <;> simp_all

theorem restoredClaim (s : State) (old : Ledger) :
    (resume (install s old)).projection.task = s.durable.task ∧
    (resume (install s old)).generation = s.generation + 1 := ⟨rfl,rfl⟩

-- A high-water mark by itself stops number reuse but cannot replay a
-- request whose original response was lost to the older database.
theorem floorAlone :
    let prior := (issue initial 5).1
    let restored := {initial with high := prior.high}
    (issue prior 5).2 = 1 ∧ (issue restored 5).2 = 2 := by decide

#print axioms init
#print axioms safe
#print axioms always
#print axioms increases
#print axioms retired
#print axioms retained
#print axioms replay
#print axioms allocated
#print axioms restoredClaim
#print axioms floorAlone
end Wvn.Rollback
