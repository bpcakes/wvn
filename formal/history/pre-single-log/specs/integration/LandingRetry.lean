import ReservationSweep
import ShardedReplay
/- §3.3. A rebind is one serialized decision on the durably projected
   suffix. A stale rescan cannot re-arm a canceled reservation. Window
   admission is checked again on the resulting authority snapshot. -/
namespace Wvn.LandingRetry
open ReservationSweep JournalProjection ShardedReplay

def symbol : Entry → Seen
  | .commitLanding c => .committed c.id
  | .abortLanding i => .aborted i
  | .barrier .. => .barrier
  | _ => .other

def symbols (f : JournalFrame.Frame Fact) := f.entries.map fun e => symbol e.payload

def tape (r : Hold) (frames : List (JournalFrame.Frame Fact)) : Tape :=
  ⟨r.repo,r.checked,frames.map symbols⟩

theorem cursor : (tape r frames).cursor = r.checked + frames.length := by
  simp [Tape.cursor,tape]

theorem exactFrame {id : Nat} :
    Seen.committed id ∈ symbols f ↔
      ∃ c, c.id = id ∧ Entry.commitLanding c ∈ f.entries.map (·.payload) := by
  simp only [symbols,List.mem_map]
  constructor
  · rintro ⟨e,member,hit⟩
    cases h : e.payload <;> simp [h,symbol] at hit
    exact ⟨_,hit,e,member,h⟩
  · rintro ⟨c,rfl,e,mem,hit⟩
    exact ⟨e,mem,by simp [hit,symbol]⟩

theorem exactAbort {id : Nat} : Seen.aborted id ∈ symbols f ↔
    Entry.abortLanding id ∈ f.entries.map (·.payload) := by
  simp only [symbols,List.mem_map]
  constructor <;> rintro ⟨e,member,hit⟩ <;> refine ⟨e,member,?_⟩
  · cases h : e.payload <;> simp [h,symbol] at hit
    rw [hit]
  · simp [hit,symbol]

theorem collision (other : inspect r (tape r frames) = .other) :
    r.checked < (tape r frames).cursor ∧
    ∀ f ∈ frames, Seen.barrier ∉ symbols f ∧
      Entry.abortLanding r.id ∉ f.entries.map (·.payload) ∧
      ∀ c : Commit, c.id = r.id → Entry.commitLanding c ∉ f.entries.map (·.payload) := by
  have good := ReservationSweep.projected (r := r) (t := tape r frames)
    (by simp [other]) (by simp [other]) (by simp [other])
  refine ⟨good.2.2.1,?_⟩
  intro f hit
  have seen : symbols f ∈ (tape r frames).rows := List.mem_map_of_mem hit
  have empty : votes r.id (symbols f) = [] := by
    unfold inspect at other
    split at other <;> try contradiction
    split at other <;> try contradiction
    split at other <;> try contradiction
    generalize (tape r frames).rows = rows at other seen
    cases rows with
    | nil => contradiction
    | cons row rest =>
      simp only [List.mem_cons] at seen
      simp only at other
      split at other <;> try contradiction
      rename_i absent
      simp at absent
      rcases seen with eq | later
      · rw [eq]
        cases h : votes r.id row with
        | nil => rfl
        | cons e es =>
          have mem : e ∈ votes r.id row := by simp [h]
          have same := (List.mem_filter.mp mem).2
          cases es <;> simp [h] at other
          subst e
          contradiction
      · exact absent _ later
  have no : ∀ e ∈ symbols f, e ≠ .committed r.id ∧ e ≠ .aborted r.id := by
    intro e mem
    have := show e ∉ votes r.id (symbols f) by simp [empty]
    simpa [votes,mem] using this
  exact ⟨good.2.2.2.2.2 _ seen,fun yes => (no _ (exactAbort.mpr yes)).2 rfl,
    fun c same yes => (no _ (exactFrame.mpr ⟨c,same,yes⟩)).1 rfl⟩

-- The old identity and cursor guard both paths even when the log
-- projection and a sweep overlap. Invalidation clears without any PUT.
theorem failed (foreign : inspect r t = .other) (miss : fresh.passed = false) :
    release r (some r) t (some fresh) = none :=
  refuses rfl foreign (by simp [allowed,miss])

theorem canceled : release r none t retry = none := by simp [release,resolve]

theorem staleOffer {live : Option Hold} (different : live.map ReservationSweep.key ≠ some (ReservationSweep.key r)) :
    resolve r live t retry = .stale ∧ release r live t retry = live := by
  simp only [release,resolve,if_pos different, and_self]

def offerFor (w : Window.Request) : Retry := ⟨w.context.now,w.maxReservationMs,true⟩

structure SameWindow (r : Hold) (t : Tape) (w : Window.Request) : Prop where
  id : w.landingId = r.id
  repo : w.repo = r.repo
  checked : w.checked = t.cursor
  fresh : r.decided ≤ w.context.now

theorem replacement (foreign : inspect r t = .other)
    (same : SameWindow r t w) (review : Window.Admitted s v w) :
    release r (some r) t (some (offerFor w)) = some (reserve w) ∧
    (reserve w).decided = w.context.now ∧
    (reserve w).due = w.context.now + w.maxReservationMs ∧
    (reserve w).due < JournalFrame.maxSQL ∧ r.checked < w.checked ∧
    (∀ staleTape fresh, release r (some (reserve w)) staleTape fresh = some (reserve w)) := by
  have later : r.checked < w.checked := by
    rw [same.checked]
    exact (ReservationSweep.projected (r := r) (t := t) (by simp [foreign])
      (by simp [foreign]) (by simp [foreign])).2.2.1
  have fresh : allowed r t (offerFor w) = true := by
    simp [allowed,offerFor,same.fresh,←same.checked,review.writable,RecoveryBudget.fitsExact]
    exact (Window.protectedBudget review).2
  refine ⟨?_,rfl,rfl,(bounded review).1,later,fun _ _ => (resampled review later).1⟩
  rw [rebind rfl foreign fresh]
  simp [offerFor,reserve,Window.expires,same.id,same.repo,same.checked]

theorem revalidated {frames : List (JournalFrame.Frame Fact)}
    (foreign : inspect r (tape r frames) = .other)
    (same : SameWindow r (tape r frames) w)
    (review : Window.Admitted (replay initial (past ++ frames)) v w)
    (bound : Window.Record w c) :
    release r (some r) (tape r frames) (some (offerFor w)) = some (reserve w) ∧
    w.checked = r.checked + frames.length ∧ c.decidedAt = w.context.now ∧
    c.decidedAt < w.grantExpiry ∧ c.decidedAt ≤ (replay (replay initial past) frames).ceiling ∧
    (∀ repo, w.requiredConsumers repo → w.observed repo = w.checkedTip c.decidedAt repo) ∧
    JournalFrame.CanAppend w.checked := by
  obtain ⟨live,ceiling,consumers,ok⟩ := Window.decisionSnapshot review bound
  exact ⟨(replacement foreign same review).1,same.checked.trans cursor,bound.time,
    live,by simpa [splitFrame] using ceiling,consumers,ok⟩

-- A chain of successful retries has strictly increasing bounded ordinals.
-- This excludes infinite rebinding. It cannot force a provider reply.
inductive Series : Hold → Hold → Nat → Prop where
  | nil : Series r r 0
  | more (past : Series first old n) (foreign : inspect old t = .other)
      (same : SameWindow old t w) (review : Window.Admitted s v w) :
      Series first (reserve w) (n+1)

theorem finite (valid : JournalFrame.CanAppend r.checked)
    (h : Series r last count) : r.checked + count ≤ last.checked ∧
    JournalFrame.CanAppend last.checked ∧ count < JournalFrame.maxSQL := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,valid,by decide⟩
  | more prev foreign same review ih =>
    have inc := (replacement foreign same review).2.2.2.2.1
    have fits := RecoveryBudget.repoExact.mp review.writable
    simp only [reserve,JournalFrame.CanAppend]
    omega

#print axioms cursor
#print axioms exactFrame
#print axioms exactAbort
#print axioms collision
#print axioms failed
#print axioms canceled
#print axioms staleOffer
#print axioms replacement
#print axioms revalidated
#print axioms finite
end Wvn.LandingRetry
