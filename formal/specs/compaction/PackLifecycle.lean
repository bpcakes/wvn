import LogBounds
import LocalNames
import LogReplay

/- PS-MUT-PUB-01 and PS-MUT-GC-01. One incarnation has one lifetime.
   The caller supplies authoritative catalog membership and provider age.
   Reads and pending reservations are modeled as local observations. -/
namespace Wvn.PackLifecycle
open LogBounds
open LogReplay

def ageLimit := 86400000
def lifeLimit := 1800000

def old (created now : Nat) : Bool :=
  decide (created < M ∧ now < M ∧ ageLimit < now - created)

def live (born ends now : Nat) : Bool :=
  decide (born ≤ now ∧ now < ends ∧ ends < M ∧ ends-born ≤ lifeLimit)

theorem strictAge : old a b = true ↔ a + 86400000 < b ∧ b < M := by
  simp only [old,ageLimit,decide_eq_true_eq]
  omega

theorem sessionExclusive (up : live born ends now = true) (order : born ≤ created) :
    old created now = false := by
  simp only [live,decide_eq_true_eq,lifeLimit] at up
  rw [← Bool.not_eq_true, strictAge]
  omega

theorem expiredForever (ended : ends ≤ now) (later : now ≤ t) :
    live born ends t = false := by
  simp only [live, ← Bool.not_eq_true,decide_eq_true_eq]
  omega

inductive Phase where
  | fresh
  | reserved (born expiry : Nat)
  | staged (born expiry modified : Nat)
  | active
  | retired (epoch : Nat)
  | deleting (attempt : Nat)
  | done (attempt : Nat) (outcome : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | reserve (expiry : Nat)
  | put
  | publish
  | retire (epoch : Nat)
  | writeIntent (attempt : Nat) (minPin : Option Nat)
  | provider (attempt outcome : Nat)
  | crash
  deriving DecidableEq, Repr

def drained (retired : Nat) (minPin : Option Nat) : Bool :=
  minPin.all fun pin => decide (retired ≤ pin)

def stepAt (now : Nat) (s : Phase) (e : Event) : Option Phase :=
  match s,e with
  | .fresh,.reserve expiry =>
    if live now expiry now then some (.reserved now expiry) else none
  | .reserved born expiry,.put =>
    if live born expiry now then some (.staged born expiry now) else none
  | .staged born expiry created,.publish =>
    if live born expiry now && decide (created ≤ now) then some .active else none
  | .active,.retire epoch => if 0 < epoch ∧ epoch < M then some (.retired epoch) else none
  | .staged _ expiry created,.writeIntent a _ =>
    if old created now && decide (expiry ≤ now) then some (.deleting a) else none
  | .retired epoch,.writeIntent a pin =>
    if drained epoch pin then some (.deleting a) else none
  | .deleting a,.provider b result =>
    if a = b ∧ result ≤ 1 then some (.done a result) else none
  | _,.crash => some s
  | _,_ => none

def step (s : Phase) (input : Nat × Event) := stepAt input.1 s input.2

theorem registered (ok : stepAt now s .publish = some t) :
    t = .active ∧ ∃ born expiry created, s = .staged born expiry created ∧
      live born expiry now = true ∧ created ≤ now := by
  cases s <;> simp [stepAt] at ok
  obtain ⟨⟨alive,le⟩,eq⟩ := ok
  exact ⟨eq.symm,_,_,_,rfl,alive,le⟩

theorem providerAfterIntent (ok : stepAt now s (.provider a result) = some t) :
    s = .deleting a ∧ result ≤ 1 ∧ t = .done a result := by
  cases s <;> simp [stepAt] at ok
  obtain ⟨⟨rfl,bound⟩,rfl⟩ := ok
  exact ⟨rfl,bound,rfl⟩

theorem orphanFence (ok : stepAt now (.staged b expiry created) (.writeIntent a pin) = some t) :
    created + ageLimit < now ∧ expiry ≤ now ∧ t = .deleting a := by
  simp [stepAt,strictAge] at ok
  exact ⟨ok.1.1.1,ok.1.2,ok.2.symm⟩

theorem readerFence (ok : stepAt now (.retired epoch) (.writeIntent a (some oldest)) = some t) :
    epoch ≤ oldest := by
  simp [stepAt,drained] at ok
  exact ok.1

def sealed : Phase → Bool
  | .deleting _ | .done _ _ => true
  | _ => false

theorem deletingNoPublish (h : sealed s = true) (ok : step s e = some t) : sealed t = true := by
  obtain ⟨now,a⟩ := e
  cases s <;> cases a <;> simp_all [sealed,step,stepAt]
  all_goals first | (obtain ⟨_,rfl⟩ := ok; rfl) | (subst t; rfl)

theorem noRevival (h : sealed s = true) (ok : replay step s xs = some t) :
    t ≠ .active ∧ t ≠ .fresh := by
  induction xs generalizing s with
  | nil => simp [replay] at ok; subst t; cases s <;> simp_all [sealed]
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := committedPrefixes step s t (before := [a]) (after := xs) ok
    exact ih (deletingNoPublish (e := a) (t := m) h first) tail

theorem retryAfterCrash :
    replay step (.deleting 31) [(500,.crash),(600,.provider 31 1)] = some (.done 31 1) ∧
    stepAt 600 (.deleting 31) (.provider 32 1) = none := by decide

def seed (landings bytes : Nat) :=
  decide (100 ≤ landings ∧ 67108864 ≤ bytes ∧ landings < M ∧ bytes < M)

theorem noIdle (h : landings < 100 ∨ bytes < 67108864) : seed landings bytes = false := by
  simp only [seed,← Bool.not_eq_true,decide_eq_true_eq]
  omega

theorem boundaries :
    old 0 86400000 = false ∧ old 0 86400001 = true ∧
    live 0 1800000 1799999 = true ∧ live 0 1800000 1800000 = false ∧
    seed 100 67108864 = true ∧ seed 100 67108863 = false := by decide

-- Blindly trusting an old disposable View would lose the equality between
-- the catalog observed by the reaper and the actual committed prefix.
theorem staleView :
    stepAt 90000000 .active (.writeIntent 1 none) = none ∧
    stepAt 90000000 (.staged 0 1000 1) (.writeIntent 1 none) = some (.deleting 1) := by decide

#print axioms strictAge
#print axioms sessionExclusive
#print axioms expiredForever
#print axioms registered
#print axioms providerAfterIntent
#print axioms orphanFence
#print axioms readerFence
#print axioms deletingNoPublish
#print axioms noRevival
#print axioms retryAfterCrash
#print axioms noIdle
#print axioms boundaries
#print axioms staleView

end Wvn.PackLifecycle
