import LandingRetry
import LandingTable
/- sharded MUT-LAND-02 and §3.3 L2. Read and project the complete suffix.
   Both sources require an unexpired active owner. The relaxed rule
   is solely a regression control for a weaker transition. -/
namespace Wvn.LandingWorker
open ReservationSweep

inductive Rule where
  | rfc | relaxed
  deriving DecidableEq

structure Context where
  boot : Bool
  owner : Bool
  retries : Nat
  ceiling : Nat
  deriving DecidableEq

def mayResume (rule : Rule) (c : Context) (r : Hold) (now : Nat) :=
  !c.boot && decide (c.retries < 8) && ((c.owner && decide (now < r.due)) || decide (rule = .relaxed))

def sample (rule : Rule) (c : Context) (r : Hold) (fresh : Retry) : Retry :=
  {fresh with
    passed := fresh.passed && mayResume rule c r fresh.now && decide (fresh.now ≤ c.ceiling ∧ c.ceiling < JournalFrame.maxSQL)}

-- Called after observation and contiguous projection. The WAL cursor
-- must equal the end of the supplied suffix at compare-and-rebind.
def after (rule : Rule) (c : Context) (r : Hold) (live : Option Hold)
    (t : Tape) (cursor : Nat) (fresh : Retry) : Result :=
  if live.map key ≠ some (key r) then .stale
  else if cursor ≠ t.cursor then .offline
  else resolve r live t (some (sample rule c r fresh))

def due (c : Context) (r : Hold) (now : Nat) := c.boot || decide (r.due ≤ now)

inductive Offer where
  | wait | commit (n : Nat) | abort (n : Nat)
  deriving DecidableEq

def vacant (c : Context) (h : Hold) (now : Nat) :=
  if due c h now then Offer.abort h.checked
  else if c.owner then .commit h.checked else .wait

theorem offer (c : Context) (r : Hold) (now : Nat) :
    (vacant c r now = .abort r.checked ↔ c.boot = true ∨ r.due ≤ now) ∧
    (vacant c r now = .commit r.checked ↔ c.boot = false ∧ now < r.due ∧ c.owner = true) := by
  unfold vacant due
  simp; grind

theorem waitUntil (c : Context) (r : Hold) (now : Nat) :
    vacant c r now = .wait ↔ c.boot = false ∧ c.owner = false ∧ now < r.due := by
  unfold vacant due
  simp; grind

-- The timer changes no WAL row. An intervening winner is resolved
-- by projection, so only a still-empty ordinal can receive this offer.
theorem timeout (waiting : vacant c h now = .wait) :
    (∀ earlier, now ≤ earlier → earlier < h.due → vacant c h earlier = .wait) ∧
    vacant c h h.due = .abort h.checked ∧
    ∀ late, h.due ≤ late → vacant c h late = .abort h.checked := by
  obtain ⟨boot,owner,_⟩ := (waitUntil c h now).mp waiting
  exact ⟨fun _ _ lt => (waitUntil _ _ _).mpr ⟨boot,owner,lt⟩,
    (offer _ _ _).1.mpr (.inr (Nat.le_refl _)),fun _ le => (offer _ _ _).1.mpr (.inr le)⟩

theorem stale {live : Option Hold} (old : live.map key ≠ some (key r)) :
    after rule c r live t cursor fresh = .stale := by simp [after,old]

theorem missingProjection {live : Option Hold} (same : live.map key = some (key r)) (notDurable : cursor ≠ t.cursor) :
    after rule c r live t cursor fresh = .offline := by simp [after,same,notDurable]

theorem blocked {live : Option Hold} (same : live.map key = some (key r))
    (halt : inspect r t = .barrier ∨ inspect r t = .unavailable) :
    after rule c r live t cursor fresh = .offline := by
  rcases halt with h | h <;> simp [after,resolve,same,h]

theorem occupied {live : Option Hold} (same : live.map key = some (key r)) (other : inspect r t = .other) :
    after rule c r live t t.cursor fresh =
      if allowed r t (sample rule c r fresh) then
        .rebind ⟨r.id,r.repo,t.cursor,fresh.now,fresh.now+fresh.duration⟩
      else .rejected := by simp [after,resolve,same,other,sample]

theorem retryExact {live : Option Hold} (same : live.map key = some (key r)) (other : inspect r t = .other) :
    after rule c r live t t.cursor fresh = .rebind next ↔
      (c.boot = false ∧ c.retries < 8 ∧ ((c.owner = true ∧ fresh.now < r.due) ∨ rule = .relaxed)) ∧
      (fresh.now ≤ c.ceiling ∧ c.ceiling < JournalFrame.maxSQL) ∧
      allowed r t fresh = true ∧ next = ⟨r.id,r.repo,t.cursor,fresh.now,fresh.now+fresh.duration⟩ := by
  rw [occupied same other]
  simp [allowed,sample,mayResume]
  grind

theorem stop {c : Context} {fresh : Retry} {live : Option Hold} (same : live.map key = some (key r)) (other : inspect r t = .other)
    (guarded : c.boot = true ∨ 8 ≤ c.retries ∨ fresh.passed = false ∨
      (rule = Rule.rfc ∧ (c.owner = false ∨ r.due ≤ fresh.now))) :
    after rule c r live t t.cursor fresh = .rejected := by
  rw [occupied same other]
  simp [allowed,sample,mayResume]
  grind

theorem agreement {c : Context} {fresh : Retry} {r : Hold} (resolved : c.boot = true ∨ (c.owner = true ∧ fresh.now < r.due) ∨ 8 ≤ c.retries ∨ fresh.passed = false) :
    after .rfc c r live t cursor fresh = after .relaxed c r live t cursor fresh := by
  have eq : sample .rfc c r fresh = sample .relaxed c r fresh := by
    simp [sample,mayResume]; grind
  unfold after
  rw [eq]

theorem conflict {c : Context} {fresh : Retry} {live : Option Hold} (same : live.map key = some (key r)) (other : inspect r t = .other)
    (idle : c.boot = false ∧ c.owner = false ∧ c.retries < 8) (expired : r.due ≤ fresh.now)
    (clock : fresh.now ≤ c.ceiling ∧ c.ceiling < JournalFrame.maxSQL)
    (ok : allowed r t fresh = true) :
    due c r fresh.now = true ∧
    after .rfc c r live t t.cursor fresh = .rejected ∧
    after .relaxed c r live t t.cursor fresh =
      .rebind ⟨r.id,r.repo,t.cursor,fresh.now,fresh.now+fresh.duration⟩ := by
  exact ⟨by simp [due,expired],stop same other (.inr (.inr (.inr ⟨rfl,.inl idle.2.1⟩))),
    (retryExact same other).mpr ⟨⟨idle.1,idle.2.2,.inr rfl⟩,clock,ok,rfl⟩⟩

theorem projectedBeforePut (win : after rule c r live t cursor fresh = .rebind next) :
    live.map key = some (key r) ∧ inspect r t = .other ∧
    next.checked = cursor ∧ cursor = t.cursor ∧ r.checked < cursor ∧
    next.decided = fresh.now ∧ next.due = fresh.now+fresh.duration ∧ c.retries+1 ≤ 8 ∧
    next.due < JournalFrame.maxSQL ∧ RecoveryBudget.repo cursor = true := by
  have cut : live.map key = some (key r) ∧ cursor = t.cursor := by
    unfold after at win
    split at win
    · contradiction
    · split at win
      · contradiction
      · grind
  obtain ⟨same,rfl⟩ := cut
  have other : inspect r t = .other := by
    cases h : inspect r t <;> simp [after,same,resolve,h] at win ⊢ <;> grind
  obtain ⟨⟨_,cap,_⟩,_,cost,rfl⟩ := (retryExact same other).mp win
  have inc := (projected (r := r) (t := t) (by simp [other])
    (by simp [other]) (by simp [other])).2.2.1
  simp [allowed,RecoveryBudget.fitsExact] at cost
  exact ⟨same,other,rfl,rfl,inc,rfl,rfl,cap,cost.2,cost.1.2⟩

theorem activeOnly (win : after .rfc c r live t cursor fresh = .rebind next) :
    c.boot = false ∧ c.owner = true ∧ fresh.now < r.due ∧ c.retries < 8 := by
  obtain ⟨same,other,_,rfl,_⟩ := projectedBeforePut win
  have yes := ((retryExact same other).mp win).1
  grind

theorem deadline {fresh : Retry} {live : Option Hold} (same : live.map key = some (key r))
    (other : inspect r t = .other) (late : r.due ≤ fresh.now) :
    after .rfc c r live t t.cursor fresh = .rejected :=
  stop same other (.inr (.inr (.inr ⟨rfl,.inr late⟩)))

-- A chain must increment the counter in the same commit as the rebind.
-- A new collision cannot reset it. Gaps and blocked I/O are separate.
inductive Chain (rule : Rule) : Nat → Hold → Nat → Hold → Prop where
  | start : Chain rule k r 0 r
  | more (h : Chain rule k first n r) (step : after rule c r (some r) t cursor fresh = .rebind next)
      (count : c.retries = k + n) : Chain rule k first (n+1) next

theorem finite (bound : k ≤ 8) (h : Chain rule k first n last) :
    k+n ≤ 8 ∧ first.checked+n ≤ last.checked := by
  induction h with
  | start => exact ⟨bound,Nat.le_refl _⟩
  | more _ step count ih =>
    obtain ⟨_,_,eq,_,inc,_,_,cap,_⟩ := projectedBeforePut step
    omega

#print axioms offer
#print axioms waitUntil
#print axioms timeout
#print axioms stale
#print axioms missingProjection
#print axioms blocked
#print axioms occupied
#print axioms retryExact
#print axioms stop
#print axioms agreement
#print axioms conflict
#print axioms projectedBeforePut
#print axioms activeOnly
#print axioms deadline
#print axioms finite
end Wvn.LandingWorker
