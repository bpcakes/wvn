import LandingWorker
/- sharded PROJ-04. Focus on the serialized compare-and-rebind or reject
   point after contiguous projection. The tape is derived from the
   Repository frame prefix. The admission verdict is still an input. -/
namespace Wvn.LandingAlpha
open LandingTable ReservationSweep LandingWorker

structure Durable where
  store : ShardedReplay.Logs
  cursors : JournalFrame.Vector
  holds : Table
  retries : Id → Nat
  ceiling : Nat

structure Reg where
  boot : Bool
  owns : Id → Bool

structure Focus where
  row : Option Row
  cursor : Nat
  tape : Tape
  worker : Context
  deriving DecidableEq

def slice (s : Durable) (r : Hold) : Tape :=
  LandingRetry.tape r ((s.store (.repo r.repo)).drop r.checked)

def alpha (s : Durable) (g : Reg) (r : Hold) : Focus :=
  ⟨s.holds (index r),s.cursors (.repo r.repo),slice s r,
   ⟨g.boot,g.owns (index r),s.retries (index r),s.ceiling⟩⟩

theorem tip {s : Durable} {r : Hold} (h : r.checked ≤ (s.store (.repo r.repo)).length) :
    (alpha s g r).tape.cursor = (s.store (.repo r.repo)).length := by
  simp [alpha,slice,LandingRetry.cursor]
  omega

def evaluate (p : Focus) (r : Hold) (f : Retry) :=
  if p.worker.owner || due p.worker r f.now then
    after .rfc p.worker r (p.row.map Row.hold) p.tape p.cursor f
  else .rescan

-- Restrict this simulation to Other. ProjectDecisionL3 changes the
-- Branch, queue and outbox and is not an alias for a rejected retry.
def update (s : Durable) (g : Reg) (r : Hold) (f : Retry) : Durable :=
  let p := alpha s g r
  let new := write s.holds r p.tape (some (sample .rfc p.worker r f))
  match evaluate p r f with
  | .rebind _ =>
    {s with
      holds := new
      retries := fun k => if k = index r then s.retries k + 1 else s.retries k}
  | .rejected =>
    {s with
      holds := new
      retries := fun k => if k = index r then 0 else s.retries k}
  | _ => s

def next (p : Focus) (r : Hold) (f : Retry) : Focus :=
  match evaluate p r f with
  | .rebind h =>
    {p with
      row := p.row.map fun x => ⟨h,x.data⟩
      worker := {p.worker with retries := p.worker.retries+1}}
  | .rejected => {p with row := none,worker := {p.worker with retries := 0}}
  | _ => p

theorem result (h : evaluate (alpha s g r) r f = a)
    (changed : a = .rejected ∨ ∃ h, a = .rebind h) :
    resolve r (atHead s.holds r) (slice s r)
      (some (sample .rfc (alpha s g r).worker r f)) = a := by
  unfold evaluate at h
  split at h
  · unfold after at h
    split at h
    · grind
    · split at h
      · grind
      · exact h
  · grind

theorem commutes :
    alpha (update s g r f) g r = next (alpha s g r) r f := by
  simp only [update,next]
  cases h : evaluate (alpha s g r) r f <;> try rfl
  · have eq := result h (.inl rfl)
    simp [alpha,slice] at eq
    simp [alpha,slice,write,put,release,eq]
  · have eq := result h (.inr ⟨_,rfl⟩)
    simp [alpha,slice] at eq
    simp [alpha,slice,write,put,release,eq]
    cases s.holds (index r) <;> rfl

theorem outside (different : k ≠ index r) :
    (update s g r f).holds k = s.holds k ∧ (update s g r f).retries k = s.retries k := by
  simp only [update]
  split <;> simp [LandingTable.other different,different]

theorem retained {s : Durable} (safe : Safe s.holds) : Safe (update s g r f).holds := by
  simp only [update]
  split <;> first | exact safe | exact safeWrite safe

theorem staleView {s : Durable} (old : (atHead s.holds r).map key ≠ some (key r)) : update s g r f = s := by
  have mismatch : ((alpha s g r).row.map Row.hold).map key ≠ some (key r) := old
  by_cases hit : ((alpha s g r).worker.owner || due (alpha s g r).worker r f.now) = true
  · simp only [update,evaluate,if_pos hit,after,if_pos mismatch]
  · simp [update,evaluate,hit]

theorem progress (hit : evaluate (alpha s g r) r f = .rebind h) :
    r.checked < h.checked ∧ h.checked = s.cursors (.repo r.repo) ∧
    h.checked = (s.store (.repo r.repo)).length ∧
    (update s g r f).retries (index r) = s.retries (index r) + 1 ∧
    (update s g r f).retries (index r) ≤ 8 ∧
    (update s g r f).store = s.store := by
  have decision := hit
  unfold evaluate at decision
  split at decision
  · obtain ⟨_,_,eq,projected,inc,_,_,cap,_⟩ := projectedBeforePut decision
    have le : r.checked ≤ (s.store (.repo r.repo)).length := by
      simp only [alpha,slice,LandingRetry.cursor,List.length_drop] at projected inc
      omega
    have count : (update s g r f).retries (index r) = s.retries (index r) + 1 := by
      simp [update,hit]
    exact ⟨eq.symm ▸ inc,eq,eq.trans (projected.trans (tip le)),count,
      by rw [count]; exact cap,by simp [update,hit]⟩
  · contradiction

-- Both directions for an arbitrary finite series of observed
-- comparisons, including stuttering stale sweeps. No fairness premise
-- is smuggled into this local state equation.
def drive (g : Reg) (r : Hold) (s : Durable) (events : List Retry) :=
  events.foldl (fun c f => update c g r f) s

def replay (r : Hold) (p : Focus) (events : List Retry) :=
  events.foldl (fun a f => next a r f) p

theorem paths : alpha (drive g r s fs) g r = replay r (alpha s g r) fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [show drive g r s (f :: fs) = drive g r (update s g r f) fs from rfl,ih,commutes]
    rfl

theorem reverse : alpha (drive g r s fs) g r = p ↔ replay r (alpha s g r) fs = p := by
  rw [paths]

theorem forward (h : replay r (alpha s g r) fs = p) :
    ∃ t, drive g r s fs = t ∧ alpha t g r = p := ⟨_,rfl,reverse.mpr h⟩

#print axioms tip
#print axioms result
#print axioms commutes
#print axioms outside
#print axioms retained
#print axioms staleView
#print axioms progress
#print axioms paths
#print axioms reverse
#print axioms forward
end Wvn.LandingAlpha
