import Deployment
/- §9.3. Only authorization facts, typed references and audit projections
   are modeled. No key material or cryptographic operations occur here.
   ExecRedacted assumes a cooperative workload. -/
namespace Wvn.SecretScope
open JobBinding

inductive Tier where
  | none | execRedacted | protectedRunnerOnly
  deriving DecidableEq

inductive Payload where
  | envVar | secretFile | signingKeychain | oidcToken
  deriving DecidableEq

inductive Provider where
  | native (ciphertextRef wrappedDataKeyRef externalKekVersion : Nat)
  | aws | op | oidc
  deriving DecidableEq

structure Binding where
  repo : Nat
  id : Nat
  version : Nat
  target : Nat → Prop
  action : JobKind → Prop
  tier : Tier
  provider : Provider
  payload : Payload
  highTrust : Bool

structure Scope where
  token : Capabilities.Capability
  env : Nat → Prop
  tiers : Tier → Prop
  jobs : JobKind → Prop

structure Attenuates (parent child : Scope) : Prop where
  read : Authority.Delegated parent.token.read child.token.read
  write : Authority.Delegated parent.token.write child.token.write
  sponsor : child.token.read.sponsor = parent.token.read.sponsor
  environments : ∀ i, child.env i → parent.env i
  secretTier : ∀ i, child.tiers i → parent.tiers i
  actions : ∀ i, child.jobs i → parent.jobs i

theorem transitive (ab : Attenuates a b) (bc : Attenuates b c)
    (env : c.env i) (tier : c.tiers t) (kind : c.jobs j) :
    c.token.read.sponsor = a.token.read.sponsor ∧ a.env i ∧ a.tiers t ∧ a.jobs j :=
  ⟨bc.sponsor.trans ab.sponsor,ab.environments _ (bc.environments _ env),
    ab.secretTier _ (bc.secretTier _ tier),ab.actions _ (bc.actions _ kind)⟩

inductive Destination where
  | runner | developmentChild | agent | api | audit
  deriving DecidableEq

structure Workload where
  repo : Nat
  env : Nat
  revision : Nat
  branch : Nat
  job : JobKind
  destination : Destination
  production : Bool
  branchAllowed : Nat → Prop
  authorized : Prop
  enrolled : Prop
  driverPinned : Prop
  protectedRun : Prop
  cooperative : Prop
  outputFilter : Prop
  ephemeralGuest : Prop
  perJobKeychain : Prop
  memory0400 : Prop

def strong (w : Workload) (b : Binding) :=
  w.production = true ∨ b.highTrust = true ∨ b.payload = .signingKeychain

def Trusted (w : Workload) :=
  w.destination = .runner ∧ w.enrolled ∧ w.driverPinned ∧ w.protectedRun ∧
  w.branchAllowed w.branch ∧ (w.job = .buildRelease ∨ w.job = .deployStep)

structure Allow (c : Scope) (w : Workload) (b : Binding) : Prop where
  current : w.authorized
  sameRepo : w.repo = b.repo ∧ c.token.read.repo = b.repo
  scope : b.target w.env ∧ c.env w.env ∧ b.action w.job ∧ c.jobs w.job ∧ c.tiers b.tier
  enabled : b.tier ≠ .none
  mandatory : strong w b → b.tier = .protectedRunnerOnly
  protectedOnly : b.tier = .protectedRunnerOnly → Trusted w
  dev : b.tier = .execRedacted → w.destination = .developmentChild ∧ w.cooperative
  scrub : w.outputFilter
  mount : b.payload = .secretFile → w.memory0400
  signing : b.payload = .signingKeychain → w.ephemeralGuest ∧ w.perJobKeychain

theorem noPlaintext (ok : Allow c w b) :
    w.destination ≠ .agent ∧ w.destination ≠ .api ∧ w.destination ≠ .audit := by
  cases h : b.tier with
  | none => exact False.elim (ok.enabled h)
  | execRedacted => simp [(ok.dev h).1]
  | protectedRunnerOnly => simp [(ok.protectedOnly h).1]

theorem highTrust (ok : Allow c w b) (required : strong w b) :
    b.tier = .protectedRunnerOnly ∧ Trusted w :=
  ⟨ok.mandatory required,ok.protectedOnly (ok.mandatory required)⟩

theorem noCheck (check : w.job = .check ∨ w.job = .regenerate)
    (required : strong w b) : ¬Allow c w b := by
  intro allowed
  have kinds := (highTrust allowed required).2.2.2.2.2.2
  rcases check with h|h <;> simp [h] at kinds

theorem nonAdversarial (ok : Allow c w b) (dev : b.tier = .execRedacted) :
    w.production = false ∧ b.highTrust = false ∧ w.cooperative ∧ w.outputFilter := by
  have low : ¬strong w b := fun h => by
    have := ok.mandatory h
    rw [dev] at this
    contradiction
  simp [strong] at low
  exact ⟨low.1,low.2.1,(ok.dev dev).2,ok.scrub⟩

theorem keychain (ok : Allow c w b) (signing : b.payload = .signingKeychain) :
    Trusted w ∧ w.ephemeralGuest ∧ w.perJobKeychain :=
  ⟨(highTrust ok (.inr (.inr signing))).2,ok.signing signing⟩

def subject (w : Workload) := (w.repo,w.env,w.job,w.revision)

theorem oidcBound (a b : Workload) : subject a = subject b ↔
    a.repo = b.repo ∧ a.env = b.env ∧ a.job = b.job ∧ a.revision = b.revision := by
  simp [subject]

-- Only identifiers enter this projection. A restore must independently
-- resolve the exact version through a retained native or external provider.
def audit (b : Binding) := (b.repo,b.id,b.version)

theorem auditOnly (b : Binding) (other : Provider) :
    audit {b with provider := other} = audit b := rfl

def Resolved (b : Binding) (lookup : Nat → Nat → Nat → Option Provider) :=
  lookup b.repo b.id b.version = some b.provider

theorem auditGap (b : Binding) (other : Provider) (diff : b.provider ≠ other) :
    audit {b with provider := other} = audit b ∧
    ¬∃ lookup, Resolved b lookup ∧ Resolved {b with provider := other} lookup := by
  refine ⟨rfl,?_⟩
  rintro ⟨lookup,first,second⟩
  exact diff (Option.some.inj (first.symm.trans second))

-- Bind the abstract decision to the exact job, not just its class.
-- The launch audit carries version references only.
structure AuthorizedLaunch (c : Scope) (w : Workload) (b : Binding) (q : Request)
    (launch : Launch) : Prop where
  allowed : Allow c w b
  repository : w.repo = q.binding.repo
  job : w.job = q.kind
  tier : w.protectedRun ↔ q.protectedRun = true
  version : (b.id,b.version) ∈ launch.secretAudit

theorem protectedJob (useAt : AuthorizedLaunch c w b q launch) (high : strong w b) :
    q.protectedRun = true ∧ (q.kind = .buildRelease ∨ q.kind = .deployStep) ∧
    q.binding.repo = b.repo ∧ (b.id,b.version) ∈ launch.secretAudit := by
  obtain ⟨_,_,_,protectedRun,_,kind⟩ := (highTrust useAt.allowed high).2
  rw [useAt.job] at kind
  exact ⟨useAt.tier.mp protectedRun,kind,useAt.repository.symm.trans useAt.allowed.sameRepo.1,
    useAt.version⟩

theorem signedBuild (publish : Release.Publishable e rel)
    (useAt : AuthorizedLaunch c w b (e.origin rel.buildReceipt) (e.report rel.buildReceipt).launch)
    (rev : w.revision = rel.revision) (signing : b.payload = .signingKeychain) :
    let report := e.report rel.buildReceipt
    w.repo = rel.repo ∧ w.job = .buildRelease ∧ w.revision = rel.revision ∧
    report.inner.protectedRun = true ∧ w.ephemeralGuest ∧ w.perJobKeychain ∧
    (b.id,b.version) ∈ report.launch.secretAudit := by
  have required := protectedJob useAt (.inr (.inr signing))
  have tier := publish.verified.executed.2.2.2.2.2.1
  obtain ⟨_,ephemeral,separate⟩ := keychain useAt.allowed signing
  exact ⟨useAt.repository.trans publish.repo,useAt.job.trans publish.build,rev,
    tier.trans required.1,ephemeral,separate,useAt.version⟩

theorem missingAudit (missing : (b.id,b.version) ∉ launch.secretAudit) :
    ¬AuthorizedLaunch c w b q launch := fun ok => missing ok.version

open JournalProjection

-- The journal retains the authenticated envelope for every version. A
-- rotation audit is a separate control entry and cannot create an envelope.
theorem retained (s : State) (repo : Nat) (e : EncryptedSecretEnvelope)
    (tail : List Entry) (present : (repo,e) ∈ s.bindings) :
    (repo,e) ∈ (project s tail).bindings := by
  induction tail generalizing s with
  | nil => exact present
  | cons event rest ih =>
    apply ih (step s event)
    cases event <;> try exact present
    · simp only [step]
      split <;> exact present
    · exact List.mem_cons_of_mem _ present

theorem rotated (s : State) (before after : List Entry) (repo : Nat)
    (e : EncryptedSecretEnvelope) :
    (repo,e) ∈ (project s (before ++ .secretBinding repo e :: after)).bindings := by
  rw [← suffix]
  exact retained (step (project s before) (.secretBinding repo e)) repo e after
    (List.mem_cons_self ..)

theorem auditCannotRestore (s : State) (repo : Nat) (e : EncryptedSecretEnvelope)
    (absent : (repo,e) ∉ s.bindings) :
    (repo,e) ∉ (step s (.rotateKek e.kek)).bindings := absent

-- Scope and audit IDs are the authenticated values computed for this
-- precise binding by the decoder. Availability is external to restore.
structure Sources where
  scopeId : Binding → Nat
  auditId : Binding → Nat
  kekAvailable : Nat → Prop
  providerVersion : Nat → Nat → Nat → Option Provider

def encoded (sources : Sources) (b : Binding) (cipher wrapped kek : Nat) :
    EncryptedSecretEnvelope :=
  ⟨b.id,b.version,kek,wrapped,cipher,sources.scopeId b,sources.auditId b⟩

def ready (s : State) (sources : Sources) (b : Binding) : Prop :=
  match b.provider with
  | .native cipher wrapped kek =>
      (b.repo,encoded sources b cipher wrapped kek) ∈ s.bindings ∧ sources.kekAvailable kek
  | _ => Resolved b sources.providerVersion

inductive Resolution where
  | exactVersion (repo id version : Nat)
  | secretVersionUnavailable
  deriving DecidableEq

open Classical in
noncomputable def resolve (s : State) (sources : Sources) (b : Binding) : Resolution :=
  if ready s sources b then .exactVersion b.repo b.id b.version else .secretVersionUnavailable

theorem postBackup (s : State) (before after : List Entry) (sources : Sources) (b : Binding)
    (native : b.provider = .native cipher wrapped kek) (available : sources.kekAvailable kek) :
    let e := encoded sources b cipher wrapped kek
    resolve (project s (before ++ .secretBinding b.repo e :: after)) sources b =
      .exactVersion b.repo b.id b.version := by
  dsimp only
  unfold resolve
  rw [if_pos]
  unfold ready
  rw [native]
  exact ⟨rotated ..,available⟩

theorem missingKek (native : b.provider = .native cipher wrapped kek)
    (gone : ¬sources.kekAvailable kek) :
    resolve s sources b = .secretVersionUnavailable := by
  simp [resolve,ready,native,gone]

theorem missingEnvelope (native : b.provider = .native cipher wrapped kek)
    (gone : (b.repo,encoded sources b cipher wrapped kek) ∉ s.bindings) :
    resolve s sources b = .secretVersionUnavailable := by
  simp [resolve,ready,native,gone]

theorem missingExternal (external : b.provider = .aws ∨ b.provider = .op)
    (gone : sources.providerVersion b.repo b.id b.version ≠ some b.provider) :
    resolve s sources b = .secretVersionUnavailable := by
  rcases external with h|h <;> simp [resolve,ready,h,Resolved] at gone ⊢ <;> exact gone

#print axioms transitive
#print axioms noPlaintext
#print axioms highTrust
#print axioms noCheck
#print axioms nonAdversarial
#print axioms keychain
#print axioms oidcBound
#print axioms auditOnly
#print axioms auditGap
#print axioms protectedJob
#print axioms signedBuild
#print axioms missingAudit
#print axioms retained
#print axioms rotated
#print axioms auditCannotRestore
#print axioms postBackup
#print axioms missingKek
#print axioms missingEnvelope
#print axioms missingExternal
end Wvn.SecretScope
