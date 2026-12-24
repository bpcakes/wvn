import DeleteFence
/- sharded WIRE-DEL-01. Recovery refinement for one physical key. Unresolved *attempts*
   are journaled outside the SQLite cut before a transmission is possible.
   A later prefix may add definitive completions. No transport retry may
   bypass the reservation, and an ambiguous reply is never definitive. -/
namespace Wvn.DeleteLedger

structure Ledger where
  next : Nat
  sent : Nat → Prop
  applied : Nat → Prop
  closed : Nat → Prop

def empty : Ledger := ⟨0,fun _ => False,fun _ => False,fun _ => False⟩
def due (s : Ledger) (i : Nat) := i < s.next ∧ ¬ s.closed i
def recover (s : Ledger) (cut : Nat → Prop) (i : Nat) := cut i ∨ due s i

inductive Step : Ledger → Ledger → Prop where
  | mirror (s : Ledger) : Step s {s with next := s.next+1}
  | send (s : Ledger) (i : Nat) (logged : i < s.next) (fresh : ¬s.sent i) :
      Step s {s with sent := DeleteFence.add s.sent i}
  | arrive (s : Ledger) (i : Nat) (transmitted : s.sent i) (pending : ¬s.applied i) :
      Step s {s with applied := DeleteFence.add s.applied i}
  | done (s : Ledger) (i : Nat) (confirmed : s.applied i) :
      Step s {s with closed := DeleteFence.add s.closed i}
  | pause (s : Ledger) : Step s s

inductive Trace (s : Ledger) : Ledger → Prop where
  | start : Trace s s
  | next {t u : Ledger} (h : Trace s t) (step : Step t u) : Trace s u

structure Sound (s : Ledger) : Prop where
  logged : ∀ i, s.sent i → i < s.next
  issued : ∀ i, s.applied i → s.sent i
  arrived : ∀ i, s.closed i → s.applied i

variable {s t : Ledger}

theorem reachable (h : Trace empty t) : Sound t := by
  induction h with
  | start => exact ⟨by simp [empty],by simp [empty],by simp [empty]⟩
  | next _ step ok =>
    cases step with
    | mirror => exact ⟨fun i a => Nat.lt_succ_of_lt (ok.logged i a),ok.issued,ok.arrived⟩
    | send i logged _ =>
      refine ⟨?_,fun j a => .inl (ok.issued j a),ok.arrived⟩
      rintro j (old|rfl)
      · exact ok.logged j old
      · exact logged
    | arrive i sent _ =>
      refine ⟨ok.logged,?_,fun j a => .inl (ok.arrived j a)⟩
      rintro j (old|rfl)
      · exact ok.issued j old
      · exact sent
    | done i applied =>
      refine ⟨ok.logged,ok.issued,?_⟩
      rintro j (old|rfl)
      · exact ok.arrived j old
      · exact applied
    | pause => exact ok

theorem monotone (h : Trace s t) :
    s.next ≤ t.next ∧ (∀ i, s.sent i → t.sent i) ∧ (∀ i, s.closed i → t.closed i) := by
  induction h with
  | start => exact ⟨Nat.le_refl _,fun _ => id,fun _ => id⟩
  | next _ step ih =>
    cases step with
    | mirror => exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩
    | send => exact ⟨ih.1,fun i a => .inl (ih.2.1 i a),ih.2.2⟩
    | done => exact ⟨ih.1,ih.2.1,fun i a => .inl (ih.2.2 i a)⟩
    | _ => exact ih

theorem outstanding (h : Trace empty s) (cut : Nat → Prop) {i : Nat}
    (sent : s.sent i) (openAttempt : ¬s.closed i) : recover s cut i :=
  .inr ⟨(reachable h).logged i sent,openAttempt⟩

theorem late (h : Trace empty s) (cut : Nat → Prop) {i : Nat}
    (sent : s.sent i) (inFlight : ¬s.applied i) : recover s cut i :=
  outstanding h cut sent fun done => inFlight ((reachable h).arrived i done)

-- Restore stops issuing attempts before it scans the external ledger.
-- Delayed remote completion or recording a definitive reply after that
-- scan can make recovery conservative but cannot create a missing fence.
theorem scan (h : Trace empty s) (later : Trace s t) (cut : Nat → Prop)
    (quiesced : ∀ i, t.sent i → s.sent i) {i : Nat}
    (issued : t.sent i) (notDone : ¬t.closed i) : recover s cut i :=
  outstanding h cut (quiesced _ issued) fun done => notDone ((monotone later).2.2 i done)

theorem noReuse (h : Trace empty s) (later : Trace s t) {i : Nat} (old : s.sent i) :
    i < t.next ∧ t.sent i :=
  ⟨Nat.lt_of_lt_of_le ((reachable h).logged i old) (monotone later).1,(monotone later).2.1 i old⟩

-- A complete snapshot can construct the attempt components of the
-- per-key deletion journal. Replies in memory may have been lost.
def rebuild (s : Ledger) (c : Physical.Cell) : DeleteFence.Journal :=
  ⟨{c with deleting := ∃ i, due s i},s.next,due s,
    fun i => s.sent i ∧ ¬s.applied i,fun _ => False⟩

theorem linked (h : Trace empty s) (c : Physical.Cell) :
    DeleteFence.Linked (rebuild s c) := by
  refine ⟨fun _ a => a.1,fun i a => ⟨i,a⟩,?_,fun _ a => False.elim a⟩
  exact fun i a => ⟨(reachable h).logged i a.1,fun done => a.2 ((reachable h).arrived i done)⟩

#print axioms reachable
#print axioms monotone
#print axioms outstanding
#print axioms late
#print axioms scan
#print axioms noReuse
#print axioms linked
end Wvn.DeleteLedger
