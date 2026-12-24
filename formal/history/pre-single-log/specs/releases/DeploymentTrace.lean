import Deployment
/- §9.4. Authenticated transition payloads. A fixed Plan binds one Deployment
   to one Environment, policy and immutable Release. Each event supplies
   a fresh cut of the dynamic inputs. The prior active Release lookup
   and authenticated operation decoder are explicit assumptions. -/
namespace Wvn.DeploymentTrace
open Deployment JournalProjection

structure Plan where
  id : Nat
  policy : Environment.Policy
  bundle : Release.Bundle
  decode : Nat → Option DeploymentTarget
  previous : State → Nat → Nat → Option (Nat × Nat)
  previousActive : Option (Nat × Nat)
  stepName : Nat

def target (p : Plan) : DeploymentTarget :=
  ⟨p.policy.repo,p.policy.env,p.bundle.id,p.id⟩

def sameId (p : Plan) (e : DeploymentTransition) : Bool :=
  e.target.repo == p.policy.repo && e.target.deployment == p.id

def last (p : Plan) (s : State) : Option DeploymentTransition :=
  s.deployments.find? (sameId p)

def Outside (p : Plan) : Entry → Prop
  | .transitionDeployment e => sameId p e = false
  | _ => True

def event (p : Plan) (x : Inputs) (a b : Phase) (previous : Nat) : DeploymentTransition :=
  ⟨target p,a,b,if b = .applying then some x.job.key else none,
    p.previousActive,if b = .rolledBack then some (previous,x.previous) else none⟩

structure Bound (p : Plan) (s : State) (x : Inputs) (a b : Phase) (previous : Nat) : Prop where
  transition : Step x a b
  policy : x.policy = p.policy
  release : x.release = p.bundle
  deployment : x.id = p.id
  roots : x.roots = s.roots
  generation : x.generation = s.generation
  origin : x.origin = s
  ledger : x.history = fun fact => fact ∈ s.applied
  publication : b = .approved → p.bundle ∈ s.published
  dispatch : b = .applying → p.decode x.job.requestHash = some (target p)
  step : b = .applying → x.job.operation = p.stepName
  recoverStep : a = .applying → x.job.operation = p.stepName
  capture : a = .planned → p.previous s p.policy.repo p.policy.env = p.previousActive
  rollbackTo : b = .rolledBack →
    p.previous s p.policy.repo p.policy.env = some (previous,x.previous) ∧
    p.previousActive = some (previous,x.previous)

-- The log is a projection for a single Repository. Unrelated entries
-- may advance the authority generation or update irreversible facts.
inductive Run (p : Plan) (s : State) : List Entry → Phase → Prop where
  | start (fresh : last p s = none) : Run p s [] .planned
  | other {log a e} (past : Run p s log a) (unrelated : Outside p e) :
      Run p s (log ++ [e]) a
  | change {log a b x prev} (past : Run p s log a)
      (ok : Bound p (project s log) x a b prev) :
      Run p s (log ++ [.transitionDeployment (event p x a b prev)]) b

variable {p q : Plan} {s : State} {log : List Entry} {a b : Phase} {x : Inputs}

theorem distinctTargets (first : Bound p s x a .applying i)
    (second : Bound q t y a' .applying j) (decoder : p.decode = q.decode)
    (equal : x.job.requestHash = y.job.requestHash) : target p = target q := by
  have observed := first.dispatch rfl
  rw [decoder,equal,second.dispatch rfl] at observed
  exact (Option.some.inj observed).symm

theorem recordsOrigin (ok : Bound p s x a .applying i) :
    a = .approved ∧ x.job.kind = .deployStep ∧ x.job.protectedRun = true ∧
    Recovery.Uncertain s x.job ∧ JobBinding.duplicateAllowed x.job = false ∧
    x.job.target = p.policy.env ∧ x.owner p.policy.env = some p.id ∧
    x.job.authorityGeneration = s.generation ∧ x.job.binding.root = p.bundle.tree := by
  have step := ok.transition
  cases step.2 with
  | apply _ kind _ tree _ authority tier _ _ =>
    obtain ⟨logged,nodup,target,sole⟩ := dispatched step
    exact ⟨rfl,kind,tier,ok.origin ▸ logged,nodup,ok.policy ▸ target,
      by rw [← ok.policy,← ok.deployment]; exact sole,
      authority.trans ok.generation,ok.release ▸ tree⟩

theorem boundOperation (ok : Bound p s x a .applying i) :
    x.job.external = some ⟨p.policy.repo,p.id,p.stepName,p.bundle.id⟩ := by
  have prior := (recordsOrigin ok).1
  subst a
  have yes := (exactOperation ok.transition).2.1
  unfold operation at yes
  rwa [ok.policy,ok.deployment,ok.step rfl,ok.release] at yes

theorem recordedPrior (ok : Bound p s x .planned .approved i) :
    (event p x .planned .approved i).previousActive = p.previous s p.policy.repo p.policy.env :=
  (ok.capture rfl).symm

theorem exactRollback (ok : Bound p s x a .rolledBack i) :
    (event p x a .rolledBack i).rollbackTo = p.previousActive ∧
    p.previousActive = some (i,x.previous) := by
  have pair := ok.rollbackTo rfl
  exact ⟨pair.2.symm,pair.2⟩

theorem wrongPrevious (different : p.previousActive ≠ some (prior,x.previous)) :
    ¬Bound p s x a .rolledBack prior := fun ok => different (exactRollback ok).2

theorem rollbackCut (ok : Bound p s x a .rolledBack priorRelease) :
    a = .failed ∧ p.previous s p.policy.repo p.policy.env = some (priorRelease,x.previous) ∧
    ∀ f ∈ s.applied, f.repo = p.policy.repo → f.env = p.policy.env →
      x.previous < f.ordinal → f.expandOnly = true := by
  obtain ⟨failed,compatible⟩ := rollback ok.transition
  rw [ok.policy,ok.ledger] at compatible
  exact ⟨failed,(ok.rollbackTo rfl).1,compatible.2.2⟩

theorem outside (s : State) (other : Outside p e) :
    last p (step s e) = last p s := by
  cases e <;> try rfl
  · simp only [step]
    split <;> rfl
  · rename_i e
    simp [last,step,show sameId p e = false from other]

def Corresponds (p : Plan) (s : State) (phase : Phase) : Prop :=
  match last p s with
  | none => phase = DeploymentPhase.planned
  | some e => e.target = target p ∧ e.next = phase ∧ e.previousActive = p.previousActive

theorem replay (h : Run p s log a) : Corresponds p (project s log) a := by
  induction h with
  | start fresh => simp [Corresponds,project,fresh]
  | other _ other ih =>
    rw [← suffix]
    unfold Corresponds
    rw [show ∀ db e, project db [e] = step db e from fun _ _ => rfl,outside _ other]
    exact ih
  | change _ _ _ =>
    rw [← suffix]
    simp [Corresponds,last,project,step,event,sameId,target]

theorem backup (h : Run p s log a) (cursor : Nat) :
    Corresponds p (project (project s (log.take cursor)) (log.drop cursor)) a := by
  rw [cut]
  exact replay h

-- Witnesses range over actual prefixes, rather than a single frozen
-- clock value for the entire rollout.
def Seen (p : Plan) (s : State) (log : List Entry) (a b : Phase) :=
  ∃ before after x prev, log = before ++ .transitionDeployment (event p x a b prev) :: after ∧
    Bound p (project s before) x a b prev

theorem retained (seen : Seen p s log a b) (e : Entry) : Seen p s (log ++ [e]) a b := by
  obtain ⟨before,after,x,prev,eq,h⟩ := seen
  exact ⟨before,after ++ [e],x,prev,by simp [eq],h⟩

theorem latest (h : Bound p (project s log) x a b prev) :
    Seen p s (log ++ [.transitionDeployment (event p x a b prev)]) a b :=
  ⟨log,[],x,prev,rfl,h⟩

theorem provenance (run : Run p s log a) :
    (a ≠ .planned → Seen p s log .planned .approved) ∧
    (a ≠ .planned → a ≠ .approved → Seen p s log .approved .applying) := by
  induction run with
  | start => simp
  | other _ _ ih =>
    exact ⟨fun h => retained (ih.1 h) _,fun h j => retained (ih.2 h j) _⟩
  | change _ ok ih =>
    cases ok.transition.2
    · exact ⟨fun _ => latest ok,fun _ no => False.elim (no rfl)⟩
    · exact ⟨fun _ => retained (ih.1 (by simp)) _,fun _ _ => latest ok⟩
    all_goals exact ⟨fun _ => retained (ih.1 (by simp)) _,
      fun _ _ => retained (ih.2 (by simp) (by simp)) _⟩

def Completed (p : Plan) (s : State) (log : List Entry) :=
  Seen p s log .applying .verifying ∨
  (Seen p s log .applying .awaitingExternal ∧ Seen p s log .awaitingExternal .verifying)

theorem carries (ok : Completed p s log) (e : Entry) : Completed p s (log ++ [e]) := by
  rcases ok with direct | ⟨submitted,confirmed⟩
  · exact .inl (retained direct e)
  · exact .inr ⟨retained submitted e,retained confirmed e⟩

def Purpose (p : Plan) (s : State) (log : List Entry) : Phase → Prop
  | .awaitingExternal => Seen p s log .applying .awaitingExternal
  | .verifying | .rollingOut _ | .active | .halted => Completed p s log
  | _ => True

theorem verified (run : Run p s log a) : Purpose p s log a := by
  induction run with
  | start => trivial
  | @other log a e _ _ ih =>
    cases a <;> try trivial
    · exact retained ih e
    all_goals exact carries ih e
  | change _ ok ih =>
    cases ok.transition.2 <;> try trivial
    · exact latest ok
    · exact .inl (latest ok)
    · exact .inr ⟨retained ih _,latest ok⟩
    all_goals exact carries ih _

theorem stoppedTarget (ok : Bound p s x .applying .haltedUnknown i) :
    ∃ incident, x.incident = some incident ∧ TargetRecovery.Ready s incident ∧
    incident.op = ⟨p.policy.repo,p.id,p.stepName,p.bundle.id⟩ ∧
    incident.localState ≠ .running ∧ TargetRecovery.action incident = .haltUnknown := by
  obtain ⟨incident,someIncident,_,identity,ready,held⟩ := (unresolved ok.transition).1
  refine ⟨incident,someIncident,ok.origin ▸ ready,?_,(TargetRecovery.excluded ready).1,held⟩
  unfold operation at identity
  rwa [ok.policy,ok.deployment,ok.recoverStep rfl,ok.release] at identity

theorem haltedHistory (run : Run p s log a) (final : a = .haltedUnknown) :
    Seen p s log .applying .haltedUnknown := by
  induction run with
  | start => contradiction
  | other _ _ ih => exact retained (ih final) _
  | change _ ok _ =>
    subst_vars
    cases ok.transition.2
    exact latest ok

theorem activation (run : Run p s log a) (final : a = .active) :
    ∃ prior, Seen p s log prior .active := by
  induction run with
  | start => contradiction
  | other _ _ ih =>
    obtain ⟨prior,hit⟩ := ih final
    exact ⟨prior,retained hit _⟩
  | change _ ok _ =>
    subst_vars
    exact ⟨_,latest ok⟩

theorem approvedRelease (ok : Bound p s x .planned .approved i) :
    p.bundle ∈ s.published ∧ Release.Verified x.store p.bundle x.verification ∧
    Evidence.Required x.verification.context (p.policy.checks p.bundle.id) x.verification.receipts ∧
    Sponsor.Admit s.roots ⟨.deployment,x.provenance⟩ ∧
    (∀ role ∈ p.policy.approverRoles, x.decision.authorized role p.policy.env p.bundle.id) := by
  cases ok.transition.2 with
  | approve allowed actor =>
    refine ⟨ok.publication rfl,?_⟩
    rw [← ok.release,← ok.policy,← ok.roots]
    exact ⟨allowed.release,Environment.trackChecks allowed,actor,allowed.roles⟩

theorem activeHistory (run : Run p s log .active) :
    Seen p s log .planned .approved ∧ Seen p s log .approved .applying ∧
    Completed p s log ∧
    ∃ prior x before after prev,
      log = before ++ .transitionDeployment (event p x prior .active prev) :: after ∧
      Bound p (project s before) x prior .active prev ∧ x.postChecks ∧ x.rolloutPercent = 100 := by
  obtain ⟨a,before,after,x,prev,eq,ok⟩ := activation run rfl
  exact ⟨(provenance run).1 (by simp),(provenance run).2 (by simp) (by simp),
    verified run,a,x,before,after,prev,eq,ok,(active ok.transition).2,(active ok.transition).1⟩

theorem blockedAfterRestore (recorded : f ∈ (project s log).applied)
    (repo : f.repo = p.policy.repo) (here : f.env = p.policy.env)
    (later : x.previous < f.ordinal) (fixed : f.expandOnly = false) :
    ¬Bound p (project (project s (log.take cursor)) (log.drop cursor)) x a .rolledBack prev := by
  rw [cut]
  intro allowed
  exact Bool.false_ne_true (fixed.symm.trans ((rollbackCut allowed).2.2 f recorded repo here later))

#print axioms distinctTargets
#print axioms recordsOrigin
#print axioms boundOperation
#print axioms recordedPrior
#print axioms exactRollback
#print axioms wrongPrevious
#print axioms rollbackCut
#print axioms outside
#print axioms replay
#print axioms backup
#print axioms retained
#print axioms latest
#print axioms provenance
#print axioms carries
#print axioms verified
#print axioms stoppedTarget
#print axioms haltedHistory
#print axioms activation
#print axioms approvedRelease
#print axioms activeHistory
#print axioms blockedAfterRestore
end Wvn.DeploymentTrace
