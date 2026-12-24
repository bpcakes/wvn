import Window
/- §3.3. Replace a reservation only after Project and Revalidate.
   A timeout or startup triggers a read. Neither is evidence by
   itself. The cursor counts complete, durably projected frames. -/
namespace Wvn.ReservationSweep
open JournalProjection LandingCommit

structure Hold where
  id : Nat
  repo : Nat
  checked : Nat
  decided : Nat
  due : Nat
  deriving DecidableEq

def reserve (w : Window.Request) : Hold :=
  ⟨w.landingId,w.repo,w.checked,w.context.now,Window.expires w⟩

theorem bounded (yes : Window.Admitted s v w) :
    (reserve w).due < JournalFrame.maxSQL ∧ RecoveryBudget.repo (reserve w).checked = true :=
  ⟨(Window.protectedBudget yes).2,yes.writable⟩

inductive Seen where
  | empty | committed (id : Nat) | aborted (id : Nat)
  | other | barrier | unavailable
  deriving DecidableEq

inductive Action where
  | wait | inspect | offerAbort (ordinal : Nat) | applyCommit | applyAbort
  | projectAndRescan | offline
  deriving DecidableEq

def choose (r : Hold) (boot : Bool) (now : Nat) (read : Option Seen) : Action :=
  if boot = false ∧ now < r.due then .wait else
  match read with
  | none => .inspect
  | some .empty => .offerAbort r.checked
  | some (.committed i) => if i = r.id then .applyCommit else .projectAndRescan
  | some (.aborted i) => if i = r.id then .applyAbort else .projectAndRescan
  | some .other => .projectAndRescan
  | some .barrier | some .unavailable => .offline

theorem exactTime : choose r boot now none = .inspect ↔ boot = true ∨ r.due ≤ now := by
  cases boot <;> simp [choose]

theorem noBlind {r : Hold} (due : boot = true ∨ r.due ≤ now) :
    choose r boot now (some .empty) = .offerAbort r.checked ∧
    choose r boot now (some (.committed r.id)) = .applyCommit ∧
    choose r boot now (some (.aborted r.id)) = .applyAbort ∧
    choose r boot now (some .barrier) = .offline ∧
    choose r boot now (some .other) = .projectAndRescan := by
  have act : ¬(boot = false ∧ now < r.due) := by cases boot <;> simp_all <;> omega
  simp [choose,act]

-- The cursor read may already be obsolete by conditional creation.
-- Whichever write won, even an arbitrarily delayed loser cannot replace it.
def occupy (past : List Entry) (r : Hold) := writeAt past r.checked (.abortLanding r.id)

theorem abortFirst {r : Hold} {past : List Entry} (empty : r.checked = past.length) (more : List Entry) :
    writeAt (occupy past r ++ more) r.checked (.commitLanding c) = occupy past r ++ more ∧
    Decided (project s (occupy past r ++ more)) r.id := by
  simp only [occupy,empty,writeAt,if_true,List.append_assoc,List.singleton_append]
  constructor
  · simp
  · rw [show project s (past ++ .abortLanding r.id :: more) =
        project (step (project s past) (.abortLanding r.id)) more by simp [project]]
    exact permanent (.inl (.head _)) more

theorem commitFirst {r : Hold} {past : List Entry} {c : Commit} (empty : r.checked = past.length) (same : c.id = r.id)
    (more : List Entry) :
    occupy (past ++ .commitLanding c :: more) r = past ++ .commitLanding c :: more ∧
    Decided (project s (past ++ .commitLanding c :: more)) r.id := by
  refine ⟨by rw [occupy,empty,occupied],?_⟩
  rw [show project s (past ++ .commitLanding c :: more) =
      project (step (project s past) (.commitLanding c)) more by simp [project]]
  exact permanent (.inr ⟨c,.head _,same⟩) more

def key (r : Hold) := (r.repo,r.id,r.checked)

-- A contiguous, authenticated suffix [first, cursor) already committed
-- by the Write-Actor. Check the entire frame, not just its first entry.
structure Tape where
  repo : Nat
  first : Nat
  rows : List (List Seen)
  deriving DecidableEq

def Tape.cursor (t : Tape) := t.first + t.rows.length

def entriesOK (row : List Seen) := decide
  (1 ≤ row.length ∧ row.length ≤ 32 ∧ Seen.unavailable ∉ row ∧ Seen.empty ∉ row)

def votes (id : Nat) (row : List Seen) :=
  row.filter fun e => decide (e = .committed id ∨ e = .aborted id)

def inspect (r : Hold) (t : Tape) : Seen :=
  if t.repo ≠ r.repo ∨ t.first ≠ r.checked ∨ t.cursor ≥ JournalFrame.maxSQL then .unavailable
  else if t.rows.any (fun row => decide (.barrier ∈ row)) then .barrier
  else if !(t.rows.all entriesOK) then .unavailable
  else match t.rows with
    | [] => .empty
    | row :: rest =>
      if rest.any (fun ys => !(votes r.id ys).isEmpty) then .unavailable
      else match votes r.id row with
        | [] => .other
        | [e] => e
        | _ => .unavailable

inductive Result where
  | stale | rescan | offline | commit | abort | rejected | rebind (next : Hold)
  deriving DecidableEq

structure Retry where
  now : Nat
  duration : Nat
  passed : Bool

def allowed (r : Hold) (t : Tape) (tryAgain : Retry) :=
  tryAgain.passed && decide (r.decided ≤ tryAgain.now) &&
    RecoveryBudget.repo t.cursor && RecoveryBudget.fits tryAgain.now 0 tryAgain.duration

def resolve (r : Hold) (live : Option Hold) (t : Tape) (retry : Option Retry) : Result :=
  if live.map key ≠ some (key r) then .stale else
  match inspect r t with
  | .barrier | .unavailable => .offline
  | .empty => .rescan
  | .committed i => if i = r.id then .commit else .offline
  | .aborted i => if i = r.id then .abort else .offline
  | .other =>
    match retry with
    | none => .rescan
    | some fresh =>
      if allowed r t fresh then
        .rebind ⟨r.id,r.repo,t.cursor,fresh.now,fresh.now+fresh.duration⟩
      else .rejected

def release (r : Hold) (live : Option Hold) (t : Tape) (retry : Option Retry) :=
  match resolve r live t retry with
  | .commit | .abort | .rejected => none
  | .rebind next => some next
  | _ => live

theorem projected (ok : inspect r t ≠ .unavailable) (won : inspect r t ≠ .empty)
    (openSlot : inspect r t ≠ .barrier) :
    t.repo = r.repo ∧ t.first = r.checked ∧ r.checked < t.cursor ∧
    t.cursor < JournalFrame.maxSQL ∧ t.rows.all entriesOK = true ∧
    ∀ row ∈ t.rows, Seen.barrier ∉ row := by
  have good : ¬(t.repo ≠ r.repo ∨ t.first ≠ r.checked ∨ t.cursor ≥ JournalFrame.maxSQL) := by
    intro bad
    exact ok (by unfold inspect; rw [if_pos bad])
  have noBarrier : ¬ t.rows.any (fun row => decide (.barrier ∈ row)) = true := by
    intro bad
    exact openSlot (by unfold inspect; rw [if_neg good,if_pos bad])
  have all : t.rows.all entriesOK = true := by
    cases chk : t.rows.all entriesOK
    · exact (ok (by unfold inspect; rw [if_neg good,if_neg noBarrier,chk]; rfl)).elim
    · rfl
  have nonempty : t.rows ≠ [] := by
    intro empty
    exact won (by unfold inspect; rw [if_neg good,if_neg noBarrier,all,empty]; rfl)
  have pos : 0 < t.rows.length := by cases h : t.rows <;> simp_all
  have rights : t.repo = r.repo ∧ t.first = r.checked ∧ t.cursor < JournalFrame.maxSQL := by
    simp at good; exact good
  refine ⟨rights.1,rights.2.1,by rw [Tape.cursor,rights.2.1]; omega,rights.2.2,all,?_⟩
  simp at noBarrier
  exact noBarrier

theorem requiresProjection (held : live ≠ none) (cleared : release r live t retry = none) :
    live.map key = some (key r) ∧ r.checked < t.cursor ∧
      (inspect r t = .committed r.id ∨ inspect r t = .aborted r.id ∨
       (inspect r t = .other ∧ ∃ x, retry = some x ∧ allowed r t x = false)) := by
  unfold release resolve at cleared
  have locked : live.map key = some (key r) := by
    by_cases ok : live.map key = some (key r)
    · exact ok
    · simp [ok,held] at cleared
  rw [if_neg (fun neg => neg locked)] at cleared
  have facts : inspect r t = .committed r.id ∨ inspect r t = .aborted r.id ∨
       (inspect r t = .other ∧ ∃ x, retry = some x ∧ allowed r t x = false) := by
    cases info : inspect r t <;> cases retry <;> simp [info] at cleared ⊢ <;> grind
  exact ⟨locked,(projected (r := r) (t := t) (by grind) (by grind) (by grind)).2.2.1,facts⟩

theorem stale {current r : Hold} (changed : current.checked ≠ r.checked) :
    release r (some current) t retry = some current := by
  simp [release,resolve,key,changed]

theorem refuses (same : live.map key = some (key r)) (occupied : inspect r t = .other)
    (failed : allowed r t x = false) : release r live t (some x) = none := by
  simp [release,resolve,same,occupied,failed]

theorem rebind (same : live.map key = some (key r)) (occupied : inspect r t = .other)
    (fresh : allowed r t x = true) :
    release r live t (some x) = some ⟨r.id,r.repo,t.cursor,x.now,x.now+x.duration⟩ := by
  simp [release,resolve,same,occupied,fresh]

theorem resampled {old : Hold} (retry : Window.Admitted db v w)
    (later : old.checked < w.checked) :
    release old (some (reserve w)) t fresh = some (reserve w) ∧
    (reserve w).checked = v.cursor (.repo w.repo) := by
  exact ⟨stale (Nat.ne_of_gt later),retry.prefixLen⟩

#print axioms bounded
#print axioms exactTime
#print axioms noBlind
#print axioms abortFirst
#print axioms commitFirst
#print axioms projected
#print axioms requiresProjection
#print axioms stale
#print axioms refuses
#print axioms rebind
#print axioms resampled
end Wvn.ReservationSweep
