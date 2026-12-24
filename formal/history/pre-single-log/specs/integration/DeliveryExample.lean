import WindowExample
import DeploymentTrace
/- A concrete nonempty interpretation of §§3.3, 6.4 and 9. The winning
   two-Change window supplies Revision 1. Its BuildRelease produces an
   internal artifact with one dictionary. One track Check, an approver,
   a prerequisite Environment and an asynchronous deployment follow.
   Signatures, launch fingerprints and target confirmations are symbolic. -/
namespace Wvn.DeliveryExample
open Release JournalProjection JobBinding QualifiedLanding

noncomputable def landed :=
  let logs := JournalFrame.appendAt (fun _ => []) WindowExample.frame
  ShardedReplay.fold (fun _ => WindowExample.row) logs (.repo 1)

def job : Request where
  kind := .buildRelease
  pureHermetic := false
  duplicateSafe := none
  project := 13
  key := (51,1)
  requestHash := 117
  authorityGeneration := 0
  runner := 31
  signer := 12
  checkId := 11
  operation := 16
  target := 5
  platform := 14
  protectedRun := true
  expectedSource := 19
  binding := Witness.bind

def launch : Launch := ⟨[11],[],9,3,31,44,[],[]⟩
def result := {Witness.receipt 8 with settled := 100}
def outer : Settlement := ⟨.buildRelease,1,51,1,0,117,12,.passed result⟩
def bundle : Bundle := ⟨1,63,1,1,41,8,7,Sponsor.worker,[(2,.internalBlob 34 3 0)]⟩
noncomputable def report : BuildReport :=
  ⟨Recovery.predispatch landed job 1,outer,result,launch,0,true,true,bundle.artifacts,[34,35]⟩

noncomputable def store : EvidenceStore where
  roots := landed.roots
  landed repo rev tree := LandingFrame.Landed landed repo 5 ⟨1,rev,2,tree,true⟩
  origin := fun _ => job
  report := fun _ => report
  outerVerified s := s = outer
  innerVerified id r := id = 41 ∧ r = report
  fingerprint := fun _ => 8
  signed b := b = bundle
  version repo id n := repo = 1 ∧ id = 63 ∧ n = 7
  pinnedUri := fun _ _ => False
  depends a b := a = 34 ∧ b = 35
  settlementMembers o rid b := o = JobBinding.origin job ∧ rid = 41 ∧ (b = 34 ∨ b = 35)
  qualificationMembers _ rid b := rid = 42 ∧ (b = 34 ∨ b = 35)
  active repo b := repo = 1 ∧ (b = 34 ∨ b = 35)

theorem members (m : Nat) : closure store bundle m ↔ m = 34 ∨ m = 35 := by
  constructor
  · rintro ⟨name,root,kind,metadata,present,path⟩
    simp [bundle] at present
    obtain ⟨_,rfl,_,_⟩ := present
    cases path with
    | root => exact .inl rfl
    | edge _ dependency => exact .inr dependency.2
  · rintro (rfl | rfl)
    · exact ⟨2,34,3,0,.head _,.root⟩
    · exact ⟨2,34,3,0,.head _,.edge .root ⟨rfl,rfl⟩⟩

theorem built : Publishable store bundle := by
  refine ⟨WindowExample.projected.2.2.2.2.2.2, Sponsor.autonomous.authorValid.1,
    by simp [ReleaseIdentity.Unique,bundle],rfl,rfl,rfl,rfl,?_,⟨rfl,rfl,rfl⟩,?_,?_⟩
  · refine ⟨?_,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,?_,?_⟩
    · change Recovery.Uncertain (Recovery.predispatch landed job 1) job
      simp [Recovery.Uncertain,Recovery.predispatch,step,show duplicateAllowed job = false from rfl]
    · change ([34,35] : List Nat).Nodup ∧ 2 ≤ 4096
      decide
    · intro m
      change m ∈ [34,35] ↔ _
      simp [members]
  · simp [bundle]
  · exact fun m dependency => ⟨rfl,(members m).mp dependency⟩

def blank : Ledger := ⟨fun _ _ => none,fun _ _ => False⟩
noncomputable def published := Release.publish store blank bundle

theorem retained : Release.History blank published ∧ published.pins 1 34 ∧ published.pins 1 35 := by
  have later : Release.History published published := .start
  exact ⟨.add .start built rfl,(dependencies built ((members 34).mpr (.inl rfl)) later).2,
    (dependencies built ((members 35).mpr (.inr rfl)) later).2⟩

noncomputable def checks : Verification :=
  ⟨registry [pair],1,observed 1,[small],[nResult]⟩

theorem verified : Release.Verified published bundle checks := by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact WindowExample.admitted.tipChecks

-- The pre-existing Landing covers keys 12 and 13 only. Logical
-- publication of the signed bundle by itself cannot recover key 14.
def contents (k : Pack) (m : Nat) := k = (1,14) ∧ (m = 34 ∨ m = 35)
def noRoots (_ : Nat) := False
noncomputable def needed := introduced (fun _ => noRoots) store
def index := repoMember 1 contents

theorem missing :
    ¬CutCoverage.guard index needed landed noRoots (.publishRelease bundle []) := by
  exact missingLocation ((members 35).mpr (.inr rfl))

theorem located :
    CutCoverage.guard index needed landed noRoots (.publishRelease bundle [(1,14)]) := by
  refine ⟨by simp [bundle],?_⟩
  intro m hit
  exact ⟨(1,14),.head _,rfl,rfl,(members m).mp hit⟩

open Deployment DeploymentTrace

def policy : Environment.Policy where
  repo := 1
  env := 5
  residency := .multiActiveTrack
  recovery := .haltAndRollForward
  source := fun branch => branch = 4
  requires := [3]
  approverRoles := [9]
  trigger := .manual
  soak := 5
  track := fun _ => 1
  checks := fun _ => [small]

def decision : Environment.Decision where
  branch := 4
  now := 106
  activeSince env id := if env = 3 ∧ id = 63 then some 101 else none
  verifiedSmoke env id t := env = 3 ∧ id = 63 ∧ t = 1
  authorized role env id := role = 9 ∧ env = 5 ∧ id = 63
  manualRequest := True
  sourceOf repo rev branch := repo = 1 ∧ rev = 1 ∧ branch = 4

theorem promote : Environment.Promote published policy bundle checks decision := by
  refine ⟨verified,⟨rfl,rfl⟩,rfl,⟨⟨rfl,rfl,rfl⟩,rfl⟩,fun _ => trivial,?_,?_⟩
  · intro role member
    exact ⟨List.mem_singleton.mp member,rfl,rfl⟩
  · intro env member
    have same : env = 3 := List.mem_singleton.mp member
    subst env
    exact ⟨101,rfl,⟨rfl,rfl,rfl⟩,by decide⟩

def deploy := {job with kind := .deployStep, key := (16,1), requestHash := 118, external := some ⟨1,72,16,63⟩}
def plan : Plan := ⟨72,policy,bundle,fun hash => if hash = 118 then some ⟨1,5,63,72⟩ else none,
  fun _ _ _ => some (62,3),some (62,3),16⟩
def receiptPacks (rid : Nat) : ReceiptPacks := ⟨[(rid,34),(rid,35)],[(1,14)]⟩
def settlement := Entry.settleJob (origin job) 2 (receiptPacks 41)
noncomputable def initial :=
  step (step report.before settlement) (.publishRelease bundle [(1,14)])

def qualify := Entry.qualifyScope pair (receiptPacks 42)
def custodyLog := [settlement,Entry.publishRelease bundle [(1,14)],qualify]

theorem retainedSettlement :
    CutCoverage.guard index needed report.before noRoots settlement := by
  refine ⟨?_,?_,?_,?_⟩
  · have keyOk : matchesOrigin (step landed (.dispatchJob job 1)) (origin job) 2 := by
      exact ⟨rfl,by change 1 < 2; decide⟩
    exact keyOk
  · intro rid b
    change (rid,b) ∈ [(41,34),(41,35)] ↔ origin job = origin job ∧ rid = 41 ∧ (b = 34 ∨ b = 35)
    simp
    grind
  · intro k h
    change k ∈ [(1,14)] at h
    exact (congrArg Prod.fst (List.mem_singleton.mp h))
  · rintro b ⟨_,_,_,hit⟩
    exact ⟨(1,14),.head _,rfl,rfl,hit⟩

theorem retainedScope (s : State) (before : CutCoverage.Needs) :
    CutCoverage.guard index needed s before qualify := by
  refine ⟨?_,?_,?_⟩
  · intro rid b
    change (rid,b) ∈ [(42,34),(42,35)] ↔ rid = 42 ∧ (b = 34 ∨ b = 35)
    simp
    grind
  · intro k h
    change k ∈ [(1,14)] at h
    exact (congrArg Prod.fst (List.mem_singleton.mp h))
  · rintro b ⟨_,_,hit⟩
    exact ⟨(1,14),.head _,rfl,rfl,hit⟩

theorem custodyChain :
    CutCoverage.Verified index needed report.before noRoots custodyLog :=
  .next retainedSettlement (.next located (.next (retainedScope _ _) .done))

theorem allPins (position : Nat) :
    let db := project (project report.before (custodyLog.take position)) (custodyLog.drop position)
    db.receiptPins 1 41 35 ∧ db.receiptPins 1 42 35 ∧ db.releasePins 1 63 34 ∧
    db.packs (1,14) ∧ db.pending (key job) = none ∧ pair ∈ db.qualified := by
  dsimp only
  rw [cut]
  have first := CutCoverage.settlementReplay (fun _ h => False.elim h) custodyChain
    (rid := 41) (b := 35) ⟨rfl,rfl,.inr rfl⟩
  exact ⟨first.1,.inr ⟨rfl,.tail _ (.head _)⟩,
    .inr ⟨rfl,rfl,2,3,0,.head _⟩,.inr (.head _),
    settleLater landed job 1 2 (receiptPacks 41) (by decide),.head _⟩

noncomputable def inputs (s : State) (a b : Phase) : Inputs where
  policy := policy
  release := bundle
  store := published
  verification := checks
  decision := decision
  provenance := Sponsor.human
  roots := s.roots
  generation := s.generation
  id := 72
  state := ⟨s.generation,Rollback.first,Rollback.first,True⟩
  leases := []
  owner env := if env = 5 then some 72 else none
  job := deploy
  origin := s
  history f := f ∈ s.applied
  previous := 3
  appliedReceipt := False
  externalSubmission := b = .awaitingExternal
  authenticatedConfirmation := a = .awaitingExternal ∧ b = .verifying
  reportedFailure := False
  postChecks := a = .verifying ∨ a = .rollingOut 25
  failedChecks := False
  rolloutPercent := if b = .active then 100 else 25
  operatorHalt := False
  journaled i j := i = a ∧ j = b

noncomputable def send (a b : Phase) := Entry.transitionDeployment (event plan (inputs initial a b) a b 0)

theorem advance {log : List Entry} {a b : Phase}
    (prior : Run plan initial log a) (yes : Rule (inputs (project initial log) a b) a b)
    (visible : b = .approved → bundle ∈ (project initial log).published)
    (forward : b ≠ .rolledBack) : Run plan initial (log ++ [send a b]) b := by
  exact Run.change (x := inputs (project initial log) a b) (prev := 0) prior
    ⟨⟨⟨rfl,rfl⟩,yes⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,visible,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun h => False.elim (forward h)⟩

def effectKey : EffectRecord.Key := ⟨origin deploy,⟨1,72,16,63⟩,5⟩

-- Opaque source references are decoded against an authoritative view
-- by the integrated effect example. Settlement alone cannot set these.
def targetRecord (reply : TargetRecovery.Reply) : EffectRecord.Record :=
  match reply with
  | .applied obs => ⟨effectKey,8,.applied obs,⟨70,none⟩⟩
  | .notApplied => ⟨effectKey,7,.notApplied true true,⟨71,none⟩⟩
  | .unknown => ⟨effectKey,7,.unknown,⟨72,none⟩⟩

def observed (reply : TargetRecovery.Reply) := Entry.decideTargetEffect (targetRecord reply)

noncomputable def approved := [send .planned .approved,Entry.dispatchJob deploy 5]
noncomputable def submitted := approved ++ [send .approved .applying,.settleJob (origin deploy) 7 noArtifacts,
    send .applying .awaitingExternal]
noncomputable def stages := submitted ++ [observed (.applied 70),send .awaitingExternal .verifying,
    send .verifying (.rollingOut 25),send (.rollingOut 25) .active]

theorem dispatched : Run plan initial approved .approved := by
  have begun : Run plan initial [] .planned := .start rfl
  have approved := advance (b := .approved) begun
    (.approve promote Sponsor.autonomous.approverValid.1) (fun _ => .head _) (by decide)
  exact .other (e := Entry.dispatchJob deploy 5) approved trivial

-- Reuse the same nonempty rollout prefix with a lost external reply.
-- Three results exercise advancing, holding and retrying the same step.
def incident (reply : TargetRecovery.Reply) : TargetRecovery.Incident :=
  ⟨deploy,⟨1,72,16,63⟩,⟨[],fun _ _ => [],fun _ _ => False⟩,.clean,
    fun q state => q = deploy ∧ state = .clean,false,
    fun op => if op = ⟨1,72,16,63⟩ then reply else .unknown⟩

noncomputable def lostLog := approved ++ [send .approved .applying]
noncomputable def lost := project initial lostLog

theorem applying : Run plan initial lostLog .applying :=
  advance (b := .applying) dispatched
    (.apply ⟨rfl,fun _ h => False.elim (List.not_mem_nil h)⟩ rfl rfl rfl rfl rfl rfl
      (by change Recovery.Uncertain (step _ (.dispatchJob deploy 5)) deploy
          simp [Recovery.Uncertain,step]) ⟨rfl,rfl,rfl,rfl,rfl⟩) (by simp) (by decide)

theorem stopped (reply : TargetRecovery.Reply) : TargetRecovery.Ready lost (incident reply) := by
  refine ⟨?_,⟨rfl,rfl,rfl,rfl,rfl⟩,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))⟩
  change Recovery.Uncertain (step (step _ (.dispatchJob deploy 5))
    (.transitionDeployment _)) deploy
  simp [Recovery.Uncertain,step]

noncomputable def recovered (reply : TargetRecovery.Reply) (b : Phase) :=
  {inputs (step lost (observed reply)) .applying b with incident := some (incident reply)}

theorem restored (reply : TargetRecovery.Reply) (b : Phase) :
    Reconciled (recovered reply b) (TargetRecovery.action (incident reply)) :=
  ⟨incident reply,rfl,rfl,rfl,
    ⟨(stopped reply).logged,(stopped reply).bound,(stopped reply).stopped⟩,rfl⟩

theorem appliedOnce :
    Rule (recovered (.applied 70) .verifying) .applying .verifying :=
  .sync (.inr ⟨70,restored (.applied 70) _⟩) (fun _ h => False.elim (List.not_mem_nil h))

theorem halted : Run plan initial (lostLog ++ [observed .unknown,send .applying .haltedUnknown]) .haltedUnknown :=
  Run.change (x := recovered .unknown .haltedUnknown) (prev := 0)
    (.other (e := observed .unknown) applying trivial)
    ⟨⟨⟨rfl,rfl⟩,.unknown (restored .unknown _)⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by simp,
      fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,by simp⟩

def retry := {deploy with key := (16,2)}

theorem retryable : TargetRecovery.Replacement lost (incident .notApplied) retry
    (step (step lost (observed .notApplied)) (.dispatchJob retry 8)) :=
  ⟨stopped _,rfl,by decide,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,by simp [Recovery.Uncertain,step]⟩

theorem repeatedRetry : TargetRecovery.Series ⟨1,72,16,63⟩ false retry [2,1] .absent := by
  refine TargetRecovery.Series.retry (i := incident .notApplied)
    (.start ⟨rfl,rfl,rfl,rfl,rfl⟩) rfl rfl (fun _ => rfl) (fun _ _ => rfl) retryable ?_
  decide

theorem haltedCut (cursor : Nat) :
    let log := lostLog ++ [observed .unknown,send .applying .haltedUnknown]
    Corresponds plan (project (project initial (log.take cursor)) (log.drop cursor)) .haltedUnknown ∧
    Seen plan initial log .applying .haltedUnknown :=
  ⟨backup halted cursor,haltedHistory halted rfl⟩

theorem awaiting : Run plan initial submitted .awaitingExternal := by
  have applied := applying
  have settled := Run.other (e := Entry.settleJob (origin deploy) 7 noArtifacts) applied trivial
  exact advance (b := .awaitingExternal) settled (.submitted (.inl ⟨rfl,rfl⟩) (fun _ h => False.elim (List.not_mem_nil h))) (by simp) (by decide)

theorem rollout : Run plan initial stages .active := by
  have recorded := Run.other (e := observed (.applied 70)) awaiting trivial
  have confirmed := advance (b := .verifying) recorded (.async ⟨rfl,rfl⟩) (by simp) (by decide)
  have partialRun := advance (b := .rollingOut 25) confirmed
    (.rollout (.inl rfl) (by decide) (by decide)) (by simp) (by decide)
  exact advance (b := .active) partialRun (.complete (.inr rfl) (by decide) rfl) (by simp) (by decide)

theorem resume (cursor : Nat) :
    Corresponds plan (project (project initial (stages.take cursor)) (stages.drop cursor)) .active ∧
    Seen plan initial stages .approved .applying ∧ Completed plan initial stages :=
  ⟨backup rollout cursor,(activeHistory rollout).2.1,(activeHistory rollout).2.2.1⟩

#print axioms members
#print axioms built
#print axioms retained
#print axioms verified
#print axioms missing
#print axioms located
#print axioms promote
#print axioms retainedSettlement
#print axioms retainedScope
#print axioms custodyChain
#print axioms allPins
#print axioms advance
#print axioms dispatched
#print axioms applying
#print axioms stopped
#print axioms restored
#print axioms appliedOnce
#print axioms halted
#print axioms retryable
#print axioms repeatedRetry
#print axioms haltedCut
#print axioms awaiting
#print axioms rollout
#print axioms resume
end Wvn.DeliveryExample
