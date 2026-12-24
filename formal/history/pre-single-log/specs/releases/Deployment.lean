import Environment
import TargetRecovery
/- §9.4. Projection of the authenticated TransitionDeployment log.
   External effects and their acknowledgments can be separated by a crash.
   Lease safety is independent of evidence about an external operation. -/
namespace Wvn.Deployment
open Environment JobBinding

open StateLedger (Fact)

abbrev History := Fact → Prop

def applied (before : History) (f : Fact) : History := fun g => before g ∨ f = g

theorem sticky (xs : List Fact) (prior : h fact) : xs.foldl applied h fact := by
  induction xs generalizing h with
  | nil => exact prior
  | cons _ xs ih => exact ih (h := applied h _) (.inl prior)

def compatible (h : History) (p : Policy) (prior : Nat) :=
  ∀ f, h f → f.repo = p.repo → f.env = p.env → prior < f.ordinal → f.expandOnly = true

def reversible (p : Policy) (h : History) (prior : Nat) :=
  p.residency ≠ .appendOnly ∧ p.recovery = .redeployPrevious ∧ compatible h p prior

theorem rollbackBlocked (recorded : h f) (repo : f.repo = p.repo) (here : f.env = p.env)
    (after : prior < f.ordinal) (incompatible : f.expandOnly = false) :
    ¬reversible p h prior := by
  intro allowed
  exact Bool.false_ne_true (incompatible.symm.trans (allowed.2.2 _ recorded repo here after))

theorem forwardOnly (forward : p.recovery = .haltAndRollForward) : ¬reversible p h prior := by
  rintro ⟨_,reverse,_⟩
  rw [forward] at reverse
  contradiction

theorem noRegistryRollback (permanent : p.residency = .appendOnly) :
    ¬reversible p h prior := fun ok => ok.1 permanent

abbrev Phase := JournalProjection.DeploymentPhase

structure Inputs where
  policy : Policy
  release : Release.Bundle
  store : Release.Ledger
  verification : Release.Verification
  decision : Decision
  provenance : Capabilities.Provenance
  roots : Capabilities.Registry
  generation : Nat
  id : Nat
  state : Rollback.State
  leases : List Resource
  owner : Nat → Option Nat
  job : Request
  origin : JournalProjection.State
  history : History
  previous : Nat
  appliedReceipt : Prop
  externalSubmission : Prop
  authenticatedConfirmation : Prop
  reportedFailure : Prop
  postChecks : Prop
  failedChecks : Prop
  rolloutPercent : Nat
  operatorHalt : Prop
  journaled : Phase → Phase → Prop
  incident : Option TargetRecovery.Incident := none
  irreversible : List Fact := []

def operation (x : Inputs) : ExternalOp :=
  ⟨x.policy.repo,x.id,x.job.operation,x.release.id⟩

def Reconciled (x : Inputs) (outcome : TargetRecovery.Action) :=
  ∃ i, x.incident = some i ∧ i.request = x.job ∧ i.op = operation x ∧
    TargetRecovery.Ready x.origin i ∧ TargetRecovery.action i = outcome

def Confirmed (x : Inputs) (evidence : Prop) :=
  (x.incident = none ∧ evidence) ∨ ∃ obs, Reconciled x (.advance obs)

def IntentVisible (x : Inputs) :=
  ∀ f ∈ x.irreversible, f.expandOnly = false →
    f.repo = x.policy.repo ∧ f.env = x.policy.env ∧ f ∈ x.origin.applied

-- The cut immediately before or atomically with the target mutation.
structure Mutation (x : Inputs) : Prop where
  dispatched : Recovery.Uncertain x.origin x.job
  target : externalBound x.job (operation x)
  beforeEffect : IntentVisible x

theorem protectedIntent (m : Mutation x) (f : Fact) (listed : f ∈ x.irreversible)
    (fixed : f.expandOnly = false) (later : x.previous < f.ordinal) :
    ¬reversible x.policy (fun g => g ∈ x.origin.applied) x.previous := by
  obtain ⟨repo,here,recorded⟩ := m.beforeEffect f listed fixed
  exact rollbackBlocked recorded repo here later fixed

inductive Rule (x : Inputs) : Phase → Phase → Prop where
  | approve (allowed : Promote x.store x.policy x.release x.verification x.decision)
      (byWhom : Sponsor.Admit x.roots ⟨.deployment,x.provenance⟩) : Rule x .planned .approved
  | apply (drain : Drain x.state x.leases x.owner x.policy.env x.id x.decision.now)
      (kind : x.job.kind = .deployStep) (bound : x.job.binding.repo = x.policy.repo)
      (target : x.job.binding.root = x.release.tree) (env : x.job.target = x.policy.env)
      (generation : x.job.authorityGeneration = x.generation)
      (protectedRun : x.job.protectedRun = true) (logged : Recovery.Uncertain x.origin x.job)
      (op : externalBound x.job (operation x)) :
      Rule x .approved .applying
  | submitted (receipt : Confirmed x x.externalSubmission) (intent : IntentVisible x) : Rule x .applying .awaitingExternal
  | sync (receipt : Confirmed x x.appliedReceipt) (intent : IntentVisible x) : Rule x .applying .verifying
  | async (confirmed : x.authenticatedConfirmation) : Rule x .awaitingExternal .verifying
  | rollout (pass : x.postChecks) (lo : 1 ≤ n) (hi : n ≤ 50) : Rule x .verifying (.rollingOut n)
  | advance (increasing : n < m) (bounded : m < 100) : Rule x (.rollingOut n) (.rollingOut m)
  | direct (pass : x.postChecks) (full : x.rolloutPercent = 100) : Rule x .verifying .active
  | complete (pass : x.postChecks) (prior : n < 100) (full : x.rolloutPercent = 100) : Rule x (.rollingOut n) .active
  | halt (requested : x.operatorHalt) : Rule x (.rollingOut n) .halted
  | unknown (held : Reconciled x .haltUnknown) : Rule x .applying .haltedUnknown
  | failed (no : x.reportedFailure) (regular : x.incident = none) : Rule x .applying .failed
  | bad (no : x.failedChecks) : Rule x .verifying .failed
  | rollback (ok : reversible x.policy x.history x.previous) : Rule x .failed .rolledBack

def Step (x : Inputs) (a b : Phase) := x.journaled a b ∧ Rule x a b

theorem dispatched (step : Step x .approved .applying) :
    Recovery.Uncertain x.origin x.job ∧ duplicateAllowed x.job = false ∧
    x.job.target = x.policy.env ∧ x.owner x.policy.env = some x.id := by
  cases step.2 with
  | apply drain kind _ _ target _ _ recorded _ =>
    exact ⟨recorded,sideEffects (.inl (by rw [kind]; decide)),target,drain.exclusive⟩

theorem exactOperation (step : Step x .approved .applying) :
    externalBound x.job (operation x) := by cases step.2; assumption

theorem unresolved (step : Step x .applying .haltedUnknown) :
    Reconciled x .haltUnknown ∧ x.journaled .applying .haltedUnknown := by
  cases step.2
  exact ⟨by assumption,step.1⟩

theorem cannotAdvance (unknown : Reconciled x .haltUnknown) (receipt : Prop) :
    ¬Confirmed x receipt := by
  obtain ⟨i,incident,_,_,_,held⟩ := unknown
  rintro (⟨absent,_⟩ | ⟨obs,j,other,_,_,_,yes⟩)
  · rw [absent] at incident
    contradiction
  · obtain rfl := Option.some.inj (incident.symm.trans other)
    rw [held] at yes
    contradiction

theorem halts (unknown : Reconciled x .haltUnknown) (ok : Step x .applying b) :
    b = .haltedUnknown := by
  cases ok.2 with
  | submitted yes | sync yes => exact False.elim (cannotAdvance unknown _ yes)
  | unknown => rfl
  | failed _ no =>
    obtain ⟨_,incident,_⟩ := unknown
    rw [no] at incident
    contradiction

-- Operator resolution is a separate, authenticated journal action.
-- No automated transition can leave this state.
theorem hold : ¬ Step x .haltedUnknown next := by
  intro step
  cases step.2

theorem authenticated (step : Step x .awaitingExternal .verifying) :
    x.authenticatedConfirmation := by cases step.2; assumption

theorem smoke (step : Step x prior .active) : x.postChecks ∧ x.journaled prior .active := by
  cases step.2 <;> exact ⟨by assumption,step.1⟩

theorem startsPhased (step : Step x .verifying (.rollingOut n)) :
    1 ≤ n ∧ n ≤ 50 := by cases step.2; exact ⟨by assumption,by assumption⟩

theorem active (step : Step x prior .active) :
    x.rolloutPercent = 100 ∧ x.postChecks := by
  cases step.2 <;> exact ⟨by assumption,by assumption⟩

theorem fullRollout (step : Step x (.rollingOut n) .active) :
    x.rolloutPercent = 100 := by cases step.2; assumption

theorem rollback (step : Step x prior .rolledBack) :
    prior = .failed ∧ reversible x.policy x.history x.previous := by
  cases step.2
  exact ⟨rfl,by assumption⟩

-- Runner cleanup alone does not determine whether an external action won.
structure Observation where
  dispatched : Bool
  cleanupVerified : Bool
  resultRecorded : Bool
  deriving DecidableEq

def crashView (_effect : Bool) : Observation := ⟨true,true,false⟩

theorem externalAmbiguity :
    crashView true = crashView false ∧
    ¬∃ retry : Observation → Bool, retry (crashView false) = true ∧ retry (crashView true) = false := by
  refine ⟨rfl,?_⟩
  rintro ⟨retry,yes,no⟩
  exact Bool.false_ne_true (no.symm.trans yes)

-- A RecordIrreversibleState restored from the authority shard remains
-- visible to the rollback decision despite unrelated later events.
theorem afterRestore (s : JournalProjection.State) (f : Fact)
    (later : List JournalProjection.Entry) (p : Policy) (prior : Nat)
    (repo : f.repo = p.repo) (here : f.env = p.env)
    (after : prior < f.ordinal) (incompatible : f.expandOnly = false) :
    let db := JournalProjection.project
      (JournalProjection.step s (.recordIrreversibleState f)) later
    ¬reversible p (fun fact => fact ∈ db.applied) prior :=
  rollbackBlocked (JournalProjection.irreversible s f later) repo here after incompatible

#print axioms sticky
#print axioms rollbackBlocked
#print axioms forwardOnly
#print axioms noRegistryRollback
#print axioms protectedIntent
#print axioms dispatched
#print axioms exactOperation
#print axioms unresolved
#print axioms cannotAdvance
#print axioms halts
#print axioms hold
#print axioms authenticated
#print axioms smoke
#print axioms startsPhased
#print axioms active
#print axioms fullRollout
#print axioms rollback
#print axioms externalAmbiguity
#print axioms afterRestore
end Wvn.Deployment
