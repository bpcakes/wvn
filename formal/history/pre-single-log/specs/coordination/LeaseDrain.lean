import ResourceFence
/- sharded MUT-COORD-01. Model an env_id at the Write-Actor after checking
   SeqAndLease, CallerGrantReads and the active Deployment table. Old
   authority rows can still be present. The lock remains held through
   the whole transition, including the instant its last lease expires. -/
namespace Wvn.LeaseDrain
open ResourceFence

def m := 9223372036854775807

structure View where
  generation : Nat
  now : Nat
  granted : Bool
  locked : Bool

structure Row where
  key : Token
  start : Nat
  stop : Nat
  deriving DecidableEq

def current (s : View) (r : Row) : Bool :=
  decide (r.key.generation = s.generation ∧ r.start ≤ s.now ∧ s.now < r.stop)

def gate (s : View) : Bool :=
  s.granted && !s.locked && decide (0 < s.generation ∧ s.generation < m)

def renew (s : View) (r : Row) (t : Token) (later : Nat) : Option Row :=
  if gate s ∧ current s r ∧ t = r.key ∧ 0 < t.fence ∧ t.fence < m ∧ r.stop ≤ later ∧ later < m
  then some {r with stop := later} else none

-- Use a per-generation high water. A future row (clock regression)
-- must never be treated as an expired lease.
def eligible (s : View) (r : Row) (high : Nat) :=
  decide (r.key.generation < s.generation ∨
    (r.key.generation = s.generation ∧ r.stop ≤ s.now ∧ r.key.fence ≤ high))

def acquire (s : View) (old : Option Row) (high owner untilMs : Nat) : Option Row :=
  if gate s ∧ (∀ r ∈ old, eligible s r high = true) ∧ high+1 < m ∧ s.now < untilMs ∧ untilMs < m
  then some ⟨⟨s.generation,high+1,owner⟩,s.now,untilMs⟩ else none

theorem accepted :
    renew s r t later = some next ↔
    gate s = true ∧ current s r = true ∧ t = r.key ∧ 0 < t.fence ∧ t.fence < m ∧
      r.stop ≤ later ∧ later < m ∧ {r with stop := later} = next := by
  simp [renew,and_assoc]

theorem live (h : renew s r t later = some next) :
    current s next = true ∧ next.key = t ∧ r.stop ≤ next.stop ∧ next.stop < m := by
  obtain ⟨_,ok,rfl,_,_,le,lt,rfl⟩ := accepted.mp h
  simp only [current,decide_eq_true_eq] at ok ⊢
  exact ⟨⟨ok.1,ok.2.1, Nat.lt_of_lt_of_le ok.2.2 le⟩,trivial,le,lt⟩

theorem equalDeadline (h : renew s r t r.stop = some next) : next = r :=
  (accepted.mp h).2.2.2.2.2.2.2.symm

theorem stale (old : t.generation < s.generation) :
    renew s r t untilMs = none := by
  unfold renew
  apply if_neg
  rintro ⟨_,here,rfl,_⟩
  simp [current] at here
  exact Nat.ne_of_lt old here.1

theorem expired (elapsed : r.stop ≤ s.now) : renew s r t later = none := by
  simp [renew,current,Nat.not_lt_of_ge elapsed]

theorem blocked (locked : s.locked = true) :
    acquire s old h actor untilMs = none ∧ renew s r t later = none := by
  simp [acquire,renew,gate,locked]

theorem liveBlocks (occupied : current s r = true) :
    acquire s (some r) high owner untilMs = none := by
  simp [current] at occupied
  simp [acquire,eligible,occupied.1,Nat.not_le_of_lt occupied.2.2]

theorem acquired (ok : acquire s old high actor untilMs = some r) :
    r.key = ⟨s.generation, high+1, actor⟩ ∧ current s r = true ∧
    r.key.fence < m ∧ r.stop < m ∧ r.start = s.now := by
  unfold acquire at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    exact ⟨rfl,by simp [current,h.2.2.2.1],h.2.2.1,h.2.2.2.2,rfl⟩
  · contradiction

theorem fresh (ok : acquire s (some r) high actor untilMs = some next) :
    r.key.generation < next.key.generation ∨
    (r.key.generation = next.key.generation ∧ r.stop ≤ next.start ∧ r.key.fence < next.key.fence) := by
  have ready : eligible s r high = true := by
    unfold acquire at ok
    split at ok
    · rename_i h
      exact h.2.1 r rfl
    · contradiction
  rw [(acquired ok).1, (acquired ok).2.2.2.2]
  simp [eligible] at ready
  exact ready.imp_right fun h => ⟨h.1,h.2.1,Nat.lt_succ_of_le h.2.2⟩

theorem takeover (ok : acquire s (some r) high actor untilMs = some next)
    (v : View) (deadline : Nat) :
    renew v next r.key deadline = none := by
  have neq : r.key ≠ next.key := by
    intro eq
    rcases fresh ok with h | h
    · exact (Nat.ne_of_lt h) (congrArg Token.generation eq)
    · exact (Nat.ne_of_lt h.2.2) (congrArg Token.fence eq)
  simp [renew,neq]

-- A drain snapshot lists all resource rows bound to this env_id.
-- Release or expiry may discard any row. Enrollment of an unrelated
-- env_id is a stutter. A restore may strictly raise authority.
def clear (v : View) (rows : List Row) :=
  ∀ r ∈ rows, r.key.generation < v.generation ∨ r.stop ≤ v.now

theorem noLive (h : clear v rows) (mem : r ∈ rows) : current v r = false := by
  rcases h r mem with staleGen | elapsed
  · simp [current,Nat.ne_of_lt staleGen]
  · simp [current,Nat.not_lt_of_ge elapsed]

inductive WhileHeld : View → List Row → View → List Row → Prop where
  | start (h : v.locked = true) : WhileHeld v xs v xs
  | step (before : WhileHeld a xs b ys) (lock : c.locked = true)
      (clock : b.now ≤ c.now) (gen : b.generation ≤ c.generation)
      (remaining : zs ⊆ ys) : WhileHeld a xs c zs

theorem preserved (pre : clear a xs) (trace : WhileHeld a xs b ys) :
    b.locked = true ∧ clear b ys := by
  induction trace with
  | start h => exact ⟨h,pre⟩
  | step _ lock clock gen subset ih =>
    refine ⟨lock,fun r h => ?_⟩
    exact (ih.2 r (subset h)).imp (fun lt => Nat.lt_of_lt_of_le lt gen)
      (fun le => Nat.le_trans le clock)

theorem noRestart (pre : clear a xs) (trace : WhileHeld a xs b ys) :
    (∀ r ∈ ys, current b r = false) ∧ acquire b old high owner expiry = none := by
  obtain ⟨locked,ok⟩ := preserved pre trace
  exact ⟨fun _ h => noLive ok h, by simp [acquire,gate,locked]⟩

#print axioms accepted
#print axioms live
#print axioms equalDeadline
#print axioms stale
#print axioms expired
#print axioms blocked
#print axioms liveBlocks
#print axioms acquired
#print axioms fresh
#print axioms takeover
#print axioms noLive
#print axioms preserved
#print axioms noRestart
end Wvn.LeaseDrain
