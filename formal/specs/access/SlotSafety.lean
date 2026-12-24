/-
§8. Projection for one Slot. A directory denotes an isolated physical
instance. OS-level absence of writers and isolation of distinct instances
are trusted. Equal path spellings do not imply equal directory identity.
-/
namespace Wvn.Host
variable {Path Entry : Type}
abbrev Files (Path Entry : Type) := Path → Option Entry

open Classical in
noncomputable def reset (excluded : Path → Prop) (live desired : Files Path Entry) :
    Files Path Entry := fun path => if excluded path then live path else desired path

def agrees (excluded : Path → Prop) (live desired : Files Path Entry) :=
  ∀ p, ¬excluded p → live p = desired p

theorem exactTree (excluded : Path → Prop) (live desired : Files Path Entry) :
    agrees excluded (reset excluded live desired) desired ∧
    ∀ p, excluded p → reset excluded live desired p = live p :=
  ⟨fun _ h => if_neg h, fun _ h => if_pos h⟩

-- Double option distinguishes "no edit" from a deleted entry.
open Classical in
noncomputable def edits (excluded : Path → Prop) (seed live : Files Path Entry)
    (p : Path) : Option (Option Entry) :=
  if excluded p ∨ seed p = live p then none else some (live p)

theorem dirtyArchived (excluded : Path → Prop) (seed live : Files Path Entry)
    {p : Path} (track : ¬excluded p) (changed : seed p ≠ live p) :
    edits excluded seed live p = some (live p) :=
  if_neg (fun h => h.elim track changed)

structure Lease where
  slot : Nat
  generation : Nat
  dir : Nat
  deriving DecidableEq

noncomputable def undo (now thenLease : Lease) (excluded : Path → Prop)
    (live saved : Files Path Entry) :=
  if now = thenLease then reset excluded live saved else live

theorem oldUndo (now earlier : Lease) (excluded : Path → Prop) (live saved : Files Path Entry)
    (stale : now ≠ earlier) : undo now earlier excluded live saved = live := if_neg stale

structure State where
  current : Option Lease
  quarantined : Nat → Prop
  priorWriter : Nat → Prop
  issued : Nat

def init : State := ⟨none, fun _ => False, fun _ => False, 0⟩

def issue (s : State) (slot dir : Nat) : State :=
  { s with current := some ⟨slot,s.issued+1,dir⟩, issued := s.issued+1 }

-- A crash with uncertain inspection goes through the same transition as
-- unknown writer status. Late writes remain possible only on the old dir.
def release (s : State) (l : Lease) (confirmed survives : Prop) : State :=
  { s with current := none
           quarantined := fun d => s.quarantined d ∨ (d = l.dir ∧ ¬confirmed)
           priorWriter := fun d => s.priorWriter d ∨ (d = l.dir ∧ survives) }

inductive Steps : State → Prop where
  | start : Steps init
  | acquire {s : State} (prior : Steps s) (idle : s.current = none) (slot dir : Nat)
      (allowed : ¬s.quarantined dir) : Steps (issue s slot dir)
  | endLease {s : State} (prior : Steps s) (l : Lease) (held : s.current = some l)
      (confirmed survives : Prop) (sound : confirmed → ¬survives) :
      Steps (release s l confirmed survives)

def Safe (s : State) :=
  (∀ dir, s.priorWriter dir → s.quarantined dir) ∧
  ∀ l, s.current = some l → l.generation = s.issued ∧ ¬s.quarantined l.dir

theorem separation {s : State} (h : Steps s) : Safe s := by
  induction h with
  | start => simp [Safe,init]
  | acquire _ _ slot dir allowed ih =>
    refine ⟨ih.1, ?_⟩
    intro l eq
    cases Option.some.inj eq
    exact ⟨rfl,allowed⟩
  | endLease _ l _ confirmed survives sound ih =>
    constructor
    · rintro d (prev | ⟨eq,alive⟩)
      · exact .inl (ih.1 _ prev)
      · exact .inr ⟨eq,fun yes => sound yes alive⟩
    · intro _ h
      cases h

theorem lateWriter {s : State} (h : Steps s) {l : Lease} (current : s.current = some l)
    {dir : Nat} (late : s.priorWriter dir) : dir ≠ l.dir := by
  obtain ⟨quarantine, live⟩ := separation h
  intro eq
  exact (live l current).2 (eq ▸ quarantine dir late)

theorem repeated {s : State} (h : Steps s) {l : Lease} (current : s.current = some l)
    (confirmed survives : Prop) (n d : Nat) :
    l.generation < (issue (release s l confirmed survives) n d).issued := by
  rw [((separation h).2 l current).1]
  exact Nat.lt_succ_self _

#print axioms exactTree
#print axioms dirtyArchived
#print axioms oldUndo
#print axioms separation
#print axioms lateWriter
#print axioms repeated

end Wvn.Host
