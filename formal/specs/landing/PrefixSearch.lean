/- §7.2. The bisection evaluates cumulative Trees against one fixed R₀.
   The function below only receives determinate outcomes. Open jobs and
   inconclusive observations do not reduce the interval. -/
namespace Wvn.PrefixSearch

def search (pass : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if hi ≤ lo+1 then lo else
    let mid := (lo+hi)/2
    if pass mid then search pass n mid hi else search pass n lo mid

theorem halve (lo hi n : Nat) (space : lo+1 < hi) (bound : hi-lo ≤ 2^(n+1)) :
    let mid := (lo+hi)/2
    lo < mid ∧ mid < hi ∧ mid-lo ≤ 2^n ∧ hi-mid ≤ 2^n := by
  rw [Nat.pow_succ] at bound
  dsimp
  omega

-- Any budget with k ≤ 2^n suffices. No closure or monotonicity of pass.
theorem adjacent (pass : Nat → Bool) (n lo hi : Nat) (ordered : lo < hi)
    (low : pass lo = true) (high : pass hi = false) (budget : hi-lo ≤ 2^n) :
    let result := search pass n lo hi
    lo ≤ result ∧ result < hi ∧ pass result = true ∧ pass (result+1) = false := by
  induction n generalizing lo hi with
  | zero =>
    have eq : hi = lo+1 := by simp at budget; omega
    subst hi
    exact ⟨Nat.le_refl _,ordered,low,high⟩
  | succ n ih =>
    by_cases stop : hi ≤ lo+1
    · have eq : hi = lo+1 := by omega
      simp only [search,if_pos stop]
      exact ⟨Nat.le_refl _,ordered,low,by rw [←eq]; exact high⟩
    · obtain ⟨left,right,lb,rb⟩ := halve lo hi n (by omega) budget
      simp only [search,if_neg stop]
      cases tested : pass ((lo+hi)/2) with
      | false =>
        obtain ⟨ge,lt,yes,no⟩ := ih lo _ left low tested lb
        exact ⟨ge,Nat.lt_trans lt right,yes,no⟩
      | true =>
        obtain ⟨ge,lt,yes,no⟩ := ih _ hi right tested high rb
        exact ⟨Nat.le_trans (Nat.le_of_lt left) ge,lt,yes,no⟩

inductive Outcome where
  | pass | signedFailure | infraError | uncertain | indeterminate
  deriving DecidableEq

inductive Result where
  | reconcile | baseBranchBroken | retry | recheck | flakeObserved | evict
  deriving DecidableEq

-- The failure used for eviction must be bound to the actual landed
-- predecessor. A pass at retry cannot be counted as a failure.
def decideEviction (lo : Nat) (freshBase actual : Outcome) (remaining : Nat) : Result :=
  if lo = 0 ∧ freshBase ≠ .pass then
    if freshBase = .signedFailure then .baseBranchBroken else .reconcile
  else match actual with
    | .signedFailure => if remaining = 0 then .evict else .retry
    | .pass => .flakeObserved
    | .indeterminate => .recheck
    | .uncertain | .infraError => .reconcile

theorem guarded (ok : decideEviction lo fresh actual remaining = .evict) :
    (lo = 0 → fresh = .pass) ∧ actual = .signedFailure ∧ remaining = 0 := by
  unfold decideEviction at ok
  split at ok
  · split at ok <;> contradiction
  · rename_i h
    cases actual <;> simp_all

theorem broken (actual : Outcome) (n : Nat) :
    decideEviction 0 .signedFailure actual n = .baseBranchBroken := by
  simp [decideEviction]

theorem inconclusive (n lo : Nat) :
    decideEviction lo .pass .uncertain n = .reconcile ∧
    decideEviction lo .pass .infraError n = .reconcile ∧
    decideEviction lo .pass .indeterminate n = .recheck := by
  simp [decideEviction]

theorem flake (n lo : Nat) :
    decideEviction lo .pass .pass n = .flakeObserved := by simp [decideEviction]

-- Two deterministic diff-relative judgments on an identical candidate.
def relative (base candidate : Nat) : Bool := decide (candidate ≤ base+1)

theorem baseMatters :
    search (relative 0) 1 0 2 = 1 ∧ relative 0 1 = true ∧
    relative 0 2 = false ∧ relative 1 2 = true := by decide

theorem notFirst :
    let pass := fun n : Nat => decide (n = 0 ∨ n = 2)
    search pass 2 0 4 = 2 ∧ pass 1 = false ∧ pass 2 = true ∧ pass 3 = false := by decide

#print axioms halve
#print axioms adjacent
#print axioms guarded
#print axioms broken
#print axioms inconclusive
#print axioms flake
#print axioms baseMatters
#print axioms notFirst

end Wvn.PrefixSearch
