import Custody
/- §3.1. Projection of the deletion eligibility predicates for one Pack,
   with integer milliseconds. Orphans and retired entries have different
   eligibility rules. The actual delete drains outside the transaction. -/
namespace Wvn.Reaper
open Physical

inductive Row where
  | absent | active | retired (epoch : Nat)
  deriving DecidableEq

structure Record where
  row : Row
  now : Nat
  modified : Nat
  verifiedBytes : Prop
  handles : Prop
  -- OwnerId is encoded injectively. A plan row has NULL expiry.
  pendingExpiry : Nat → Option Nat
  planRow : Nat → Prop
  disjoint : ∀ i endAt, pendingExpiry i = some endAt → ¬planRow i
  landingPinned : Prop
  journalActive : Prop
  confirmed : Nat → Prop
  backups : Nat → Option Nat
  restoreHolds : Nat → Prop
  readers : Pin → Prop
  deleting : Prop

def current (entries : Nat → Option Nat) (now id : Nat) :=
  ∃ expiry, entries id = some expiry ∧ now < expiry

def noLive (entries : Nat → Option Nat) (now : Nat) :=
  ∀ i endAt, entries i = some endAt → endAt ≤ now

def reader (r : Record) :=
  ∃ epoch x, r.row = .retired epoch ∧ r.readers x ∧ r.now < x.expires ∧ x.epoch ≤ epoch

def cell (r : Record) : Cell where
  bytes := r.verifiedBytes
  active := r.row = .active
  held := r.handles ∨ reader r ∨ (∃ b, current r.backups r.now b) ∨
    (∃ b, r.restoreHolds b) ∨ r.landingPinned ∨ r.journalActive
  pending i := current r.pendingExpiry r.now i ∨ r.planRow i
  confirmed i := (current r.pendingExpiry r.now i ∨ r.planRow i) ∧ r.confirmed i
  deleting := r.deleting

def candidate (r : Record) :=
  (r.row = .absent ∧ r.modified + 86400000 < r.now) ∨
  (∃ e, r.row = .retired e ∧ ReapAt r.readers r.now e)

structure Eligible (r : Record) : Prop where
  selected : candidate r
  idle : ¬r.deleting
  closed : ¬r.handles
  free : noLive r.pendingExpiry r.now
  released : noLive r.backups r.now
  unheld : ∀ b, ¬r.restoreHolds b
  noPlan : ∀ i, ¬r.planRow i
  noLanding : ¬r.landingPinned
  noJournal : ¬r.journalActive

variable {r : Record}

theorem expired {entries : Nat → Option Nat} {t : Nat} :
    noLive entries t ↔ ∀ i, ¬current entries t i := by
  constructor
  · rintro empty i ⟨e,found,live⟩
    exact Nat.not_lt_of_ge (empty i e found) live
  · intro absent i e found
    exact Nat.le_of_not_gt (fun valid => absent i ⟨e,found,valid⟩)

theorem noReader (ok : Eligible r) : ¬ reader r := by
  rintro ⟨epoch,pin,retired,registered,valid,blocks⟩
  rcases ok.selected with ⟨absent,_⟩ | ⟨e,row,older⟩
  · rw [absent] at retired
    contradiction
  · have eq := Row.retired.inj (row.symm.trans retired)
    subst e
    exact Nat.not_lt_of_ge blocks (older pin registered valid)

theorem claim (ok : Eligible r) : Move (cell r) {cell r with deleting := True} := by
  apply Move.claimDelete ok.idle
  · intro active
    change r.row = .active at active
    rcases ok.selected with ⟨row,_⟩ | ⟨_,row,_⟩ <;> rw [active] at row <;> contradiction
  · rintro (handle | pin | ⟨id,live⟩ | ⟨id,hold⟩ | landing | journal)
    · exact ok.closed handle
    · exact noReader ok pin
    · exact expired.mp ok.released id live
    · exact ok.unheld id hold
    · exact ok.noLanding landing
    · exact ok.noJournal journal
  · intro i pending
    exact pending.elim (expired.mp ok.free i) (ok.noPlan i)

theorem ageBoundary (absent : r.row = .absent) :
    candidate r ↔ r.modified + 86400000 < r.now := by simp [candidate,absent]

theorem ownerExclusion {id : Nat} (valid : current r.pendingExpiry r.now id) :
    ¬ Eligible r := fun ok => expired.mp ok.free id valid

theorem planExclusion {id : Nat} (valid : r.planRow id) :
    ¬ Eligible r := fun ok => ok.noPlan id valid

theorem protectedDecision (hold : r.landingPinned ∨ r.journalActive) :
    ¬ Eligible r := fun ok => hold.elim ok.noLanding ok.noJournal

theorem retained {id : Nat} (valid : current r.backups r.now id) :
    ¬ Eligible r := fun ok => expired.mp ok.released id valid

theorem protectedHold {id : Nat} (held : r.restoreHolds id) :
    ¬ Eligible r := fun ok => ok.unheld id held

theorem expiresBeforeRegistration {id deadline : Nat}
    (record : r.pendingExpiry id = some deadline) (expiredNow : deadline ≤ r.now) :
    ¬ (cell r).confirmed id := by
  rintro ⟨live,_⟩
  obtain ⟨d,h,before⟩ := live.resolve_right (r.disjoint _ _ record)
  have eq := Option.some.inj (h.symm.trans record)
  subst d
  exact Nat.not_lt_of_ge expiredNow before

-- An online sweep cannot select a retired row. The second branch of
-- candidate belongs exclusively to offline maintenance with writers paused.
def Online (r : Record) := Eligible r ∧ r.row = .absent

theorem onlineOrphan (ok : Online r) :
    r.modified+86400000 < r.now ∧ ¬(cell r).active ∧ ¬(cell r).held ∧
    (∀ i, ¬(cell r).pending i) ∧ Move (cell r) {cell r with deleting := True} := by
  have move := claim ok.1
  refine ⟨(ageBoundary ok.2).mp ok.1.selected,?_,?_,?_,move⟩
  · simp [cell,ok.2]
  · rintro (a | b | ⟨i,c⟩ | ⟨i,d⟩ | e | f)
    · exact ok.1.closed a
    · exact noReader ok.1 b
    · exact expired.mp ok.1.released i c
    · exact ok.1.unheld i d
    · exact ok.1.noLanding e
    · exact ok.1.noJournal f
  · intro i present
    exact present.elim (expired.mp ok.1.free i) (ok.1.noPlan i)

theorem noRetiredOnline (old : r.row = .retired e) : ¬Online r := by
  rintro ⟨_,none⟩
  rw [old] at none
  contradiction

#print axioms expired
#print axioms noReader
#print axioms claim
#print axioms ageBoundary
#print axioms ownerExclusion
#print axioms planExclusion
#print axioms protectedDecision
#print axioms retained
#print axioms protectedHold
#print axioms expiresBeforeRegistration
#print axioms onlineOrphan
#print axioms noRetiredOnline
end Wvn.Reaper
