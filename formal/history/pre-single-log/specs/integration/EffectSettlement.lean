import JobRecords
/- §§6.4 and 9.4. Compare the Runner attempt and the target effect.
   The Runner-only projection is a negative control. The independent
   pending operation persists through local cleanup under Step 4. -/
namespace Wvn.EffectSettlement
open JobBinding JobRecords JournalProjection TargetRecovery

-- A terminal failure may be observed on either side of target application.
-- Both projections include the same signed job identity and terminal kind.
def failed (q : Request) : SettleJobRecord := ⟨origin q,.failed,none⟩
noncomputable def recovered (db : State) (q : Request) (i j : Nat) :=
  project db [.dispatchJob q i,.settleJob (failed q).origin j ⟨[],[]⟩]

theorem untracked (later : i < j) :
    ¬Recovery.Uncertain (recovered db q i j) q ∧
    (recovered db q i j).deployments = db.deployments :=
  settledGap db q i j later

-- A decision using just these durable data cannot guarantee both
-- an automatic retry on definitive absence and no retry on application.
theorem indistinguishable (db : State) (q : Request) (i j : Nat)
    (retry : State → SettleJobRecord → Bool) :
    ¬∀ state : Remote, (state = .absent ∨ state = .applied 1) →
      (retry (recovered db q i j) (failed q) = true ↔ state = .absent) := by
  intro total
  have yes := (total .absent (.inl rfl)).mpr rfl
  have bad := (total (.applied 1) (.inr rfl)).mp yes
  contradiction

-- Replay an outstanding operation for each authenticated
-- DeployStep dispatch until a later durable decision consumes it. A
-- Runner settlement and an unrelated deployment never consume it.
abbrev Key := EffectRecord.Key

inductive Event where
  | issue (k : Key) (ordinal : Nat)
  | settle (r : SettleJobRecord)
  | decideTarget (k : Key) (ordinal : Nat) (validated : Bool)
  | other

def advance (key : Key) (prior : Option Nat) : Event → Option Nat
  | .issue k i => if k = key then some i else prior
  | .decideTarget k j valid =>
    if k = key ∧ valid = true ∧ prior.any (fun i => decide (i < j)) = true then none else prior
  | _ => prior

def replay (key : Key) (events : List Event) := events.foldl (advance key) none

variable {key : Key}

theorem pendingAfterSettlement :
    replay key [.issue key i,.settle r] = some i := by simp [replay,advance]

theorem cut (before after : List Event) :
    replay key (before ++ after) = after.foldl (advance key) (replay key before) := by
  simp [replay]

theorem consumedIff :
    advance key (some i) (.decideTarget other j ok) = none ↔
      other = key ∧ ok = true ∧ i < j := by simp [advance]

theorem persists (prior : replay key events = some i)
    (suffix : ∀ e ∈ more, advance key (some i) e = some i) :
    replay key (events ++ more) = some i := by
  rw [cut,prior]
  induction more with
  | nil => rfl
  | cons e tail ih =>
    rw [List.foldl_cons,suffix _ (by simp)]
    exact ih fun x hx => suffix x (.tail _ hx)

-- Once stop is established and a retry is not natively idempotent,
-- a settled operation has exactly the same observation requirements.
theorem noBlindRetry (contract : Honest readout state)
    (retry : choose .clean false (reconcile readout) = .retry) :
    state = .absent ∧ readout.excludesLate = true := by
  have answer : reconcile readout = .notApplied := by
    cases seen : reconcile readout <;> simp_all [choose]
  exact ⟨contract.2 (definitive.mp answer).1 (definitive.mp answer).2,(definitive.mp answer).2⟩

theorem stillPending (contract : Honest readout .pending) :
    choose .clean false (reconcile readout) = .haltUnknown := by
  have truth := consistent contract
  cases h : reconcile readout <;> simp_all [Sound,choose]

#print axioms untracked
#print axioms indistinguishable
#print axioms pendingAfterSettlement
#print axioms cut
#print axioms consumedIff
#print axioms persists
#print axioms noBlindRetry
#print axioms stillPending
end Wvn.EffectSettlement
