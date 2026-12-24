import ReleaseIdentity
import StateLedger
import QualifiedLanding
import Sponsor
import EffectRecord
import ClockCeiling
/- Effect algebra over decoded facts in a verified shard prefix. See
   ShardedReplay for JournalFrame boundaries and per-shard vector cuts.
   revokeSigner denotes the effect of SyncControl. barrier is a local
   installation fact after verification of the full barrier map.
   This is the journal-derived projection only. The local unlanded Evolog,
   backup Reader pins and a staged installation are outside this algebra.
   IDs represent authenticated complete identities. Admission, successful
   conditional creation and absence of duplicate logical decisions are
   independent obligations. -/
namespace Wvn.JournalProjection

abbrev Attempt := Nat × JobBinding.JobKind × Nat × Nat
abbrev Branch := Nat × Nat
abbrev Pack := Nat × Nat
abbrev TaskId := Nat × Nat

-- An authenticated Revision id also binds the remaining opaque Evolog
-- metadata. These projections are the fields checked by the window.
structure LandedRevision where
  change : Nat
  revision : Nat
  base : Nat
  tree : Nat
  isBatchTip : Bool

structure Commit where
  id : Nat
  authorityGeneration : Nat
  decidedAt : Nat
  branch : Branch
  final : Nat
  revisions : List LandedRevision
  delta : List Pack
  affected : Nat → Prop
  policyOverride : Option Nat

def Commit.lineage (c : Commit) := c.revisions.map LandedRevision.revision

inductive DeploymentPhase where
  | planned | approved | applying | awaitingExternal | verifying
  | rollingOut (pct : Nat) | active | halted | haltedUnknown | failed | rolledBack
  deriving DecidableEq

-- Decoded TransitionDeployment fields. A Release id is
-- immutable within a Repository. The operation must bind the target,
-- even when two Releases have identical source Trees.
structure DeploymentTarget where
  repo : Nat
  env : Nat
  release : Nat
  deployment : Nat
  deriving DecidableEq

structure DeploymentTransition where
  target : DeploymentTarget
  prior : DeploymentPhase
  next : DeploymentPhase
  job : Option (Nat × Nat)
  previousActive : Option (Nat × Nat) -- immutable at every transition
  rollbackTo : Option (Nat × Nat) -- Release and prior activation ordinal
  deriving DecidableEq

-- CatalogedPackMeta is represented by a stable Repository / physical
-- identity pair. The verified decoder and index assign its members.
structure ReceiptPacks where
  refs : List (Nat × Nat) -- receipt_id, member
  keys : List Pack
  deriving DecidableEq

def noArtifacts : ReceiptPacks := ⟨[],[]⟩

-- Opaque authenticated identities only. No unwrapped key or plaintext
-- appears in this state. Repository and policy are included in scope.
structure EncryptedSecretEnvelope where
  secret : Nat
  version : Nat
  kek : Nat
  wrappedDek : Nat
  ciphertext : Nat
  scope : Nat
  audit : Nat
  deriving DecidableEq

inductive Entry where
  | commitLanding (c : Commit)
  | abortLanding (id : Nat)
  | replacePacks (retired fresh : List Pack)
  | clockCeiling (limit : Nat)
  | issue (request : Nat)
  | take (task : TaskId) (key actor event : Nat)
  | release (task : TaskId) (identity : Coordination.Claim)
  | forceRelease (task : TaskId) (identity : Coordination.Claim) (token reason : Nat)
  | sealBackup (identity : Nat)
  | dispatchJob (q : JobBinding.Request) (ordinal : Nat)
  | settleJob (origin : JobBinding.Origin) (ordinal : Nat) (pins : ReceiptPacks)
  | decideTargetEffect (record : EffectRecord.Record)
  | qualifyScope (p : QualifiedLanding.Pair) (pins : ReceiptPacks)
  | setGitAuthority (repo : Nat) (native : Bool)
  | root (id : Nat) (kind : Option Capabilities.PrincipalKind)
  | role (id role : Nat) (member : Bool)
  | signer (repo platform : Nat) (protectedTier : Bool) (signer : Nat) (enrolled : Bool)
  | revokeSigner (repo signer : Nat)
  | barrier (generation ceiling : Nat)
  | createRepository (repo : Nat)
  | revokeSponsor (root : Nat)
  | fenceRunner (runner : Nat)
  -- The authenticated pinned_pack_keys supply the physical locations.
  | publishRelease (bundle : ReleaseIdentity.Bundle) (resolved : List Pack)
  | transitionDeployment (transition : DeploymentTransition)
  | recordIrreversibleState (fact : StateLedger.Fact)
  | secretBinding (repo : Nat) (value : EncryptedSecretEnvelope)
  | rotateKek (version : Nat)

structure State where
  roster : List Nat := []
  inactiveSponsors : List Nat := []
  fencedRunners : List Nat := []
  published : List ReleaseIdentity.Bundle := []
  deployments : List DeploymentTransition := []
  applied : List StateLedger.Fact := []
  bindings : List (Nat × EncryptedSecretEnvelope) := []
  releasePins : Nat → Nat → Nat → Prop := fun _ _ _ => False
  receiptPins : Nat → Nat → Nat → Prop := fun _ _ _ => False
  issuedAt : Attempt → Nat := fun _ => 0
  rotations : List Nat := []
  tips : Branch → Option Nat := fun _ => none
  commits : List Commit := []
  aborted : List Nat := []
  packs : Pack → Prop := fun _ => False
  scopes : Taint.Generation := fun _ _ => 0
  generation : Nat := 0
  ceiling : Nat := 0
  allocator : Coordination.Counter := Coordination.initial
  active : TaskId → Coordination.Task := fun _ => ⟨none,0,0⟩
  invalid : Nat → Prop := fun _ => False
  forced : List (TaskId × Coordination.Claim × Nat × Nat) := []
  tasks : TaskId → Option Nat := fun _ => none
  claims : List (TaskId × Nat × Nat) := []
  releases : List (TaskId × Coordination.Claim × Bool) := []
  sealed : List Nat := []
  targets : Option EffectRecord.Table := some (fun _ => none)
  pending : Attempt → Option JobBinding.Request := fun _ => none
  qualified : List QualifiedLanding.Pair := []
  native : Nat → Bool := fun _ => false
  roots : Capabilities.Registry := fun _ => none
  roles : Nat → Nat → Bool := fun _ _ => false
  signers : Nat → Nat → Bool → Nat → Prop := fun _ _ _ _ => False
  revoked : Nat → Nat → Prop := fun _ _ => False

def key (q : JobBinding.Request) : Attempt := (q.binding.repo,q.kind,q.key)

def originKey (o : JobBinding.Origin) : Attempt := (o.repo,o.kind,o.job,o.attempt)

def matchesOrigin (s : State) (o : JobBinding.Origin) (ordinal : Nat) :=
  (s.pending (originKey o)).map JobBinding.origin = some o ∧ s.issuedAt (originKey o) < ordinal

open Classical in
noncomputable def step (s : State) : Entry → State
  | .commitLanding c =>
      {s with tips := fun b => if b = c.branch then some c.final else s.tips b
              commits := c :: s.commits
              packs := fun k => s.packs k ∨ k ∈ c.delta
              scopes := Taint.revert s.scopes c.branch.1 c.affected}
  | .abortLanding i => {s with aborted := i :: s.aborted}
  | .replacePacks drop add =>
      {s with packs := fun k => (s.packs k ∨ k ∈ add) ∧ k ∉ drop}
  | .clockCeiling n => {s with ceiling := max s.ceiling n}
  | .issue i => {s with allocator := (Coordination.issue s.allocator i).1}
  | .take t k a e =>
      {s with tasks := fun x => if x = t then some k else s.tasks x
              active := fun x => if x = t then Coordination.take (s.active x) a e true
                                 else s.active x
              claims := (t,a,e) :: s.claims}
  | .release t c =>
      {s with releases := (t,c,false) :: s.releases
              active := fun x => if x = t then Coordination.release (s.active x) c
                                 else s.active x}
  | .forceRelease t c token reason =>
      if (s.active t).current = some c then
        {s with releases := (t,c,true) :: s.releases
                forced := (t,c,token,reason) :: s.forced
                invalid := fun x => s.invalid x ∨ x = token
                active := fun x => if x = t then
                  {(s.active x) with current := none, high := (s.active x).high + 1}
                  else s.active x}
      else s
  | .sealBackup i => {s with sealed := i :: s.sealed}
  | .dispatchJob q n =>
      {s with pending := fun x => if x = key q then some q else s.pending x
              issuedAt := fun x => if x = key q then n else s.issuedAt x
              targets := EffectRecord.dispatch s.targets q n}
  | .decideTargetEffect record => {s with targets := EffectRecord.resolve s.targets record}
  | .settleJob o n pins =>
      {s with pending := fun x =>
          if x = originKey o ∧ matchesOrigin s o n then none else s.pending x
              packs := fun k => s.packs k ∨ (matchesOrigin s o n ∧ k ∈ pins.keys)
              receiptPins := fun r id b => s.receiptPins r id b ∨
                (matchesOrigin s o n ∧ r = o.repo ∧ (id,b) ∈ pins.refs)}
  | .qualifyScope p pins =>
      {s with qualified := p :: s.qualified
              packs := fun k => s.packs k ∨ k ∈ pins.keys
              receiptPins := fun r id b => s.receiptPins r id b ∨
                (r = p.version.repo ∧ (id,b) ∈ pins.refs)}
  | .setGitAuthority r n => {s with native := fun x => if x = r then n else s.native x}
  -- Revoked identities
  -- cannot be reused by an enrollment. A new principal gets a fresh ID.
  | .root id k => {s with roots := fun x =>
      if x = id then (if id ∈ s.inactiveSponsors then none else k) else s.roots x}
  | .role id k m => {s with roles := fun x a => if x = id ∧ a = k then m else s.roles x a}
  | .signer r p tier k on =>
      {s with signers := fun x b t a =>
        if x = r ∧ b = p ∧ t = tier ∧ a = k then on = true else s.signers x b t a}
  | .revokeSigner r k => {s with revoked := fun x a => s.revoked x a ∨ (x = r ∧ a = k)}
  | .createRepository r => {s with roster := r :: s.roster}
  | .revokeSponsor id =>
      {s with inactiveSponsors := id :: s.inactiveSponsors
              roots := fun x => if x = id then none else s.roots x}
  | .fenceRunner id => {s with fencedRunners := id :: s.fencedRunners}
  | .publishRelease b resolved =>
      {s with published := b :: s.published
              packs := fun k => s.packs k ∨ k ∈ resolved
              releasePins := fun r id blob => s.releasePins r id blob ∨
                (r = b.repo ∧ id = b.id ∧ ReleaseIdentity.Internal b blob)}
  | .transitionDeployment event => {s with deployments := event :: s.deployments}
  | .recordIrreversibleState state => {s with applied := state :: s.applied}
  | .secretBinding r envelope => {s with bindings := (r,envelope) :: s.bindings}
  | .rotateKek v => {s with rotations := v :: s.rotations}
  | .barrier g high => {s with generation := g, ceiling := max s.ceiling high}

noncomputable def project (s : State) (entries : List Entry) := entries.foldl step s

theorem suffix (s : State) (before after : List Entry) :
    project (project s before) after = project s (before ++ after) :=
  (List.foldl_append ..).symm

-- This lemma counts decoded entries. SQLite counts frames. Only complete
-- frames contribute entries to the cut in ShardedReplay.vectorCut.
theorem cut (s : State) (entries : List Entry) (applied : Nat) :
    project (project s (entries.take applied)) (entries.drop applied) = project s entries := by
  rw [suffix,List.take_append_drop]

theorem remoteTipSkips (s : State) (c : Commit) (fresh : s.tips c.branch ≠ some c.final) :
    project s [Entry.commitLanding c] ≠ project s [] := by
  intro eq
  have bad := congrArg (fun after => after.tips c.branch) eq
  simp [project,step] at bad
  exact fresh bad.symm

theorem invertTogether (s : State) (c : Commit) (scope : Nat) (inRange : c.affected scope) :
    let next := step s (.commitLanding c)
    next.tips c.branch = some c.final ∧ c ∈ next.commits ∧
    next.scopes c.branch.1 scope = s.scopes c.branch.1 scope + 1 := by
  simp [step,Taint.revert,inRange]

theorem abortNeutral (s : State) (id : Nat) :
    let after := step s (.abortLanding id)
    after.tips = s.tips ∧ after.scopes = s.scopes ∧ after.commits = s.commits ∧
      after.packs = s.packs := ⟨rfl,rfl,rfl,rfl⟩

theorem monotoneCeiling (s : State) (entries : List Entry) :
    s.ceiling ≤ (project s entries).ceiling := by
  induction entries generalizing s with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    apply Nat.le_trans _ (ih (step s e))
    cases e <;> simp [step] <;> try omega
    split <;> exact Nat.le_refl _

theorem restoredTime (s : State) (entries : List Entry) {now : Nat} (ok : now ≤ s.ceiling)
    (system backup clock : Nat) :
    now ≤ ClockCeiling.restore system backup clock (project s entries).ceiling :=
  ClockCeiling.dominates (Nat.le_trans ok (monotoneCeiling s entries))

theorem dispatchRestored (s : State) (q : JobBinding.Request) (n g high : Nat) :
    let db := project s [.dispatchJob q n,.barrier g high]
    db.pending (key q) = some q ∧ db.issuedAt (key q) = n := by
  simp [project,step]

theorem settleOther (s : State) (q : JobBinding.Request) (o : JobBinding.Origin)
    (n j : Nat) (other : JobBinding.origin q ≠ o) (pins : ReceiptPacks) :
    (project s [.dispatchJob q n,.settleJob o j pins]).pending (key q) = some q := by
  by_cases same : key q = originKey o
  · simp [project,step,matchesOrigin,←same,other]
  · simp [project,step,same]

theorem settleEarly (s : State) (q : JobBinding.Request) (n j : Nat) (pins : ReceiptPacks)
    (early : j ≤ n) :
    (project s [.dispatchJob q n,.settleJob (JobBinding.origin q) j pins]).pending (key q) =
      some q := by
  simp [project,step,matchesOrigin,originKey,key,JobBinding.origin,Nat.not_lt_of_ge early]

theorem neverPreclosed (s : State) (q : JobBinding.Request) (n j : Nat) (pins : ReceiptPacks) :
    (project s [.settleJob (JobBinding.origin q) j pins,.dispatchJob q n]).pending (key q) =
      some q := by
  simp [project,step]

theorem settleLater (s : State) (q : JobBinding.Request) (n j : Nat) (pins : ReceiptPacks)
    (later : n < j) :
    (project s [.dispatchJob q n,.settleJob (JobBinding.origin q) j pins]).pending (key q) =
      none := by
  simp [project,step,matchesOrigin,originKey,key,JobBinding.origin,later]

theorem exactOrigin {s : State} {q : JobBinding.Request} {o : JobBinding.Origin}
    (openJob : s.pending (key q) = some q)
    (closed : (step s (.settleJob o n pins)).pending (key q) = none) :
    o = JobBinding.origin q ∧ s.issuedAt (key q) < n := by
  simp only [step] at closed
  split at closed
  · rename_i h
    obtain ⟨same,matchKey,later⟩ := h
    rw [← same,openJob] at matchKey
    exact ⟨(Option.some.inj matchKey).symm,same.symm ▸ later⟩
  · rw [openJob] at closed
    contradiction

theorem bootstrap (s : State) (t : TaskId) (k a e g high : Nat) :
    let restored := project s [.take t k a e,.barrier g high]
    restored.tasks t = some k ∧ (t,a,e) ∈ restored.claims := by
  simp [project,step]

theorem recoveredClaim (s : State) (t : TaskId) (k a e g high : Nat)
    (free : (s.active t).current = none) :
    let restored := project s [.take t k a e,.barrier g high]
    (restored.active t).current =
      some ⟨a,e,(s.active t).high+1,(s.active t).nextFence⟩ ∧ restored.generation = g := by
  simp [project,step,Coordination.take,free]

theorem forcedRelease (s : State) (t : TaskId) (c : Coordination.Claim)
    (token reason g high : Nat) (live : (s.active t).current = some c) :
    let restored := project s [.forceRelease t c token reason,.barrier g high]
    (restored.active t).current = none ∧ (restored.active t).high = (s.active t).high+1 ∧
    restored.invalid token ∧ restored.claims = s.claims ∧
    (t,c,token,reason) ∈ restored.forced := by
  simp [project,step,live]

theorem staleForce (s : State) (t : TaskId) (c : Coordination.Claim)
    (token reason : Nat) (stale : (s.active t).current ≠ some c) :
    step s (.forceRelease t c token reason) = s := by simp [step,stale]

theorem tokenStaysRevoked (s : State) (entries : List Entry) (id : Nat) (old : s.invalid id) :
    (project s entries).invalid id := by
  induction entries generalizing s with
  | nil => exact old
  | cons e rest ih =>
    apply ih (step s e)
    cases e <;> try exact old
    simp only [step]
    split
    · exact .inl old
    · exact old

theorem allocationStable (s : State) (entries : List Entry) (k n : Nat)
    (old : s.allocator.assigned k = some n) :
    (project s entries).allocator.assigned k = some n := by
  induction entries generalizing s with
  | nil => exact old
  | cons e rest ih =>
    apply ih (step s e)
    cases e <;> try exact old
    · exact Coordination.stable old _
    · simp only [step]
      split <;> exact old

theorem rollbackAuthority (s : State) (r g high : Nat) :
    (project s [.setGitAuthority r true,.setGitAuthority r false,.barrier g high]).native r = false := by
  simp [project,step]

theorem revocation (s : State) (id g high : Nat) (kind : Capabilities.PrincipalKind) :
    (project s [.root id (some kind),.root id none,.barrier g high]).roots id = none := by
  simp [project,step]

theorem revokedSponsor (s : State) (id : Nat) (later : List Entry) :
    (project (step s (.revokeSponsor id)) later).roots id = none := by
  suffices keep : ∀ t : State, id ∈ t.inactiveSponsors → t.roots id = none →
      (project t later).roots id = none from
    keep _ (.head _) (by simp [step])
  induction later with
  | nil => exact fun _ _ h => h
  | cons e rest ih =>
    intro t dead missing
    apply ih (step t e)
    · cases e <;> try exact dead
      · simp only [step]
        split <;> exact dead
      · exact .tail _ dead
    · cases e <;> try exact missing
      · simp only [step]
        split <;> exact missing
      · simp only [step]
        split
        next h => rw [← h]; simp [dead]
        next => exact missing
      · simp [step,missing]

theorem retainedParity (s : State) (p : QualifiedLanding.Pair) (pins : ReceiptPacks) (g high : Nat) :
    p ∈ (project s [.qualifyScope p pins,.barrier g high]).qualified := by
  simp [project,step]

-- Apply this premise for every supported cut, including older roots.
theorem replaceCovers (s : State) (drop add : List Pack) (inside : Pack → Nat → Prop)
    (needs : Nat → Prop)
    (before : ∀ b, needs b → ∃ k, s.packs k ∧ inside k b)
    (distinct : ∀ k ∈ add, k ∉ drop)
    (replacement : ∀ b, needs b → (∃ k, s.packs k ∧ inside k b) →
       (∀ k, s.packs k → inside k b → k ∈ drop) →
       ∃ k ∈ add, inside k b) :
    ∀ b, needs b → ∃ k, (step s (.replacePacks drop add)).packs k ∧ inside k b := by
  intro b live
  by_cases outside : ∃ k, s.packs k ∧ inside k b ∧ k ∉ drop
  · obtain ⟨k,old,hit,kept⟩ := outside
    exact ⟨k,⟨.inl old,kept⟩,hit⟩
  have all : ∀ k, s.packs k → inside k b → k ∈ drop := by
    intro k old hit
    exact Classical.byContradiction fun free => outside ⟨k,old,hit,free⟩
  obtain ⟨k,new,hit⟩ := replacement b live (before b live) all
  exact ⟨k,⟨.inr new,distinct _ new⟩,hit⟩

theorem releaseHistory (s : State) (rel : ReleaseIdentity.Bundle) (g high : Nat)
    (event : DeploymentTransition) (fact : StateLedger.Fact) (locations : List Pack) :
    let restored := project s [.publishRelease rel locations, .transitionDeployment event,
      .recordIrreversibleState fact, .barrier g high]
    rel ∈ restored.published ∧ event ∈ restored.deployments ∧
      fact ∈ restored.applied := by
  simp [project,step]

theorem vaultHistory (s : State) (repo g high : Nat) (e : EncryptedSecretEnvelope) :
    let restored := project s [.rotateKek e.kek, .secretBinding repo e, .barrier g high]
    e.kek ∈ restored.rotations ∧ (repo,e) ∈ restored.bindings := by
  simp [project,step]

-- A logical artifact identity by itself does not recover the physical Pack.
theorem artifactGap (s : State) (rel : ReleaseIdentity.Bundle) (key : Pack) (new : ¬s.packs key) :
    let restored := project s [.publishRelease rel []]
    rel ∈ restored.published ∧ ¬restored.packs key := by
  simp [project,step,new]

theorem irreversible (s : State) (fact : StateLedger.Fact) (later : List Entry) :
    fact ∈ (project (step s (.recordIrreversibleState fact)) later).applied := by
  suffices keep : ∀ t : State, fact ∈ t.applied → fact ∈ (project t later).applied from
    keep _ (.head _)
  induction later with
  | nil => exact fun _ h => h
  | cons e xs ih =>
    intro t h
    apply ih (step t e)
    cases e <;> try exact h
    · simp only [step]
      split <;> exact h
    · exact .tail _ h

#print axioms suffix
#print axioms cut
#print axioms remoteTipSkips
#print axioms invertTogether
#print axioms abortNeutral
#print axioms monotoneCeiling
#print axioms restoredTime
#print axioms dispatchRestored
#print axioms settleOther
#print axioms settleEarly
#print axioms neverPreclosed
#print axioms settleLater
#print axioms exactOrigin
#print axioms bootstrap
#print axioms recoveredClaim
#print axioms forcedRelease
#print axioms staleForce
#print axioms tokenStaysRevoked
#print axioms allocationStable
#print axioms rollbackAuthority
#print axioms revocation
#print axioms revokedSponsor
#print axioms retainedParity
#print axioms replaceCovers
#print axioms releaseHistory
#print axioms vaultHistory
#print axioms artifactGap
#print axioms irreversible
end Wvn.JournalProjection
