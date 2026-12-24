import Release
import ResourceFence
/- §9.2. A promotion is evaluated on one immutable Release and one
   Environment policy. The Verified prerequisite includes a smoke
   Receipt from the same Release, active since the recorded start. -/
namespace Wvn.Environment
open Release

inductive Residency where
  | singleActive | multiActiveTrack | appendOnly
  deriving DecidableEq

inductive RecoveryMode where
  | redeployPrevious | haltAndRollForward
  deriving DecidableEq

inductive Trigger where
  | auto | manual
  deriving DecidableEq

structure Policy where
  repo : Nat
  env : Nat
  residency : Residency
  recovery : RecoveryMode
  source : Nat → Prop
  requires : List Nat
  approverRoles : List Nat
  trigger : Trigger
  soak : Nat
  -- Pinned upstream track configuration for the immutable Release id.
  track : Nat → Nat
  checks : Nat → List Evidence.Check

structure Decision where
  branch : Nat
  now : Nat
  activeSince : Nat → Nat → Option Nat
  verifiedSmoke : Nat → Nat → Nat → Prop
  authorized : Nat → Nat → Nat → Prop
  manualRequest : Prop
  sourceOf : Nat → Nat → Nat → Prop

structure Promote (s : Ledger) (p : Policy) (b : Bundle) (v : Verification)
    (d : Decision) : Prop where
  release : Verified s b v
  config : v.policy = p.track b.id ∧ v.checks = p.checks b.id
  repo : b.repo = p.repo
  source : d.sourceOf b.repo b.revision d.branch ∧ p.source d.branch
  request : p.trigger = .manual → d.manualRequest
  roles : ∀ role ∈ p.approverRoles, d.authorized role p.env b.id
  required : ∀ env ∈ p.requires, ∃ start, d.activeSince env b.id = some start ∧
    d.verifiedSmoke env b.id b.tree ∧ start+p.soak ≤ d.now

theorem trackChecks (ok : Promote s p b v d) :
    Evidence.Required v.context (p.checks b.id) v.receipts := by
  rw [← ok.config.2]
  exact (checked ok.release).2.2

theorem omittedCheck (required : c ∈ p.checks b.id) (omitted : c ∉ v.checks) :
    ¬Promote s p b v d := by
  intro allowed
  exact omitted (allowed.config.2.symm ▸ required)

theorem sameRelease (ok : Promote s p b v d) (prereq : env ∈ p.requires) :
    s.published p.repo b.id = some b ∧ d.verifiedSmoke env b.id b.tree ∧
    ∃ t, d.activeSince env b.id = some t ∧ t+p.soak ≤ d.now := by
  obtain ⟨t,active,smoke,ready⟩ := ok.required _ prereq
  exact ⟨by rw [←ok.repo]; exact ok.release.1,smoke,t,active,ready⟩

theorem noEarlyPromotion (prereq : env ∈ p.requires) (active : d.activeSince env b.id = some t)
    (early : d.now < t+p.soak) : ¬Promote s p b v d := by
  intro allowed
  obtain ⟨_,_,a,hit,done⟩ := sameRelease allowed prereq
  obtain rfl := Option.some.inj (active.symm.trans hit)
  exact Nat.not_lt_of_ge done early

theorem missingRole (needed : role ∈ p.approverRoles) (missing : ¬d.authorized role p.env b.id) :
    ¬Promote s p b v d := fun ok => missing (ok.roles _ needed)

structure Running where
  active : Nat → Prop
  registry : Nat → Option Nat
  yanked : Nat → Prop

def update (r : Running) (releaseId version : Nat) : Residency → Running
  | .singleActive => {r with active := fun x => x = releaseId}
  | .multiActiveTrack => {r with active := fun x => r.active x ∨ x = releaseId}
  | .appendOnly => {r with registry := fun v =>
      if v = version ∧ (r.registry v).isNone then some releaseId else r.registry v}

def yank (r : Running) (version : Nat) :=
  {r with yanked := fun i => r.yanked i ∨ i = version}

def retire (r : Running) (releaseId : Nat) :=
  {r with active := fun i => r.active i ∧ i ≠ releaseId}

theorem unique (r : Running) (b v : Nat) (live : (update r b v .singleActive).active i) :
    i = b := live

theorem retained (r : Running) (b v : Nat) (live : r.active i) :
    (update r b v .multiActiveTrack).active i := .inl live

theorem retired (r : Running) (id : Nat) (other : i ≠ id) :
    (retire r id).active i ↔ r.active i := by simp [retire,other]

theorem permanent (r : Running) (b v k : Nat) (known : r.registry k = some old) :
    (update r b v .appendOnly).registry k = some old ∧
    (yank (update r b v .appendOnly) k).registry k = some old := by
  simp [update,yank,known]

theorem newVersion (r : Running) (absent : r.registry v = none) :
    (update r b v .appendOnly).registry v = some b := by simp [update,absent]

structure Resource where
  env : Option Nat
  acquired : Nat
  current : ResourceFence.Reservation

def Live (s : Rollback.State) (r : Resource) (t : Nat) :=
  r.acquired ≤ t ∧ ResourceFence.permitted s r.current r.current.token t

structure Drain (s : Rollback.State) (leases : List Resource) (owner : Nat → Option Nat)
    (env dep now : Nat) : Prop where
  exclusive : owner env = some dep
  clear : ∀ r ∈ leases, r.env = some env → ¬Live s r now

theorem oneAtATime (first : Drain s leases owner env a now)
    (second : Drain s leases owner env b now) : a = b :=
  Option.some.inj (first.exclusive.symm.trans second.exclusive)

theorem noFixture (useNow : Live s r now) (bound : r.env = some env) (listed : r ∈ leases) :
    ¬ Drain s leases owner env dep now := fun ok => ok.clear r listed bound useNow

#print axioms trackChecks
#print axioms omittedCheck
#print axioms sameRelease
#print axioms noEarlyPromotion
#print axioms missingRole
#print axioms unique
#print axioms retained
#print axioms retired
#print axioms permanent
#print axioms newVersion
#print axioms oneAtATime
#print axioms noFixture
end Wvn.Environment
