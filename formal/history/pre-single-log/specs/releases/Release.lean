import CutCoverage
import Recovery
import QualifiedLanding
/- §9.1. Names, digests and evidence identities are exact authenticated
   identifiers. Closed internal custody includes every chunk, manifest
   and dictionary. External availability is a separate assumption. -/
namespace Wvn.Release
open JobBinding Evidence

abbrev ArtifactDescriptor := ReleaseIdentity.ArtifactDescriptor
abbrev Bundle := ReleaseIdentity.Bundle

-- The origin is the full authenticated dispatch at settlement time.
-- Both signatures and the hash of the actual launch record are abstract.
structure BuildReport where
  before : JournalProjection.State
  outer : Settlement
  inner : Receipt
  launch : Launch
  exitCode : Nat
  cleaned : Bool
  complete : Bool
  artifacts : List (Nat × ArtifactDescriptor)
  members : List Nat

structure EvidenceStore where
  roots : Capabilities.Registry
  landed : Nat → Nat → Nat → Prop
  origin : Nat → Request
  report : Nat → BuildReport
  outerVerified : Settlement → Prop
  innerVerified : Nat → BuildReport → Prop
  fingerprint : Launch → Nat
  signed : Bundle → Prop
  version : Nat → Nat → Nat → Prop
  pinnedUri : Nat → Nat → Prop
  depends : Nat → Nat → Prop
  active : Nat → Nat → Prop
  settlementMembers : JobBinding.Origin → CutCoverage.ReceiptNeeds
  qualificationMembers : QualifiedLanding.Pair → CutCoverage.ReceiptNeeds

def closure (e : EvidenceStore) (b : Bundle) (member : Nat) :=
  ∃ name root kind metadata, (name,ReleaseIdentity.ArtifactDescriptor.internalBlob root kind metadata) ∈ b.artifacts ∧
    Graph.Reach e.depends root member

structure Built (e : EvidenceStore) (b : Bundle) (q : Request) (r : BuildReport) : Prop where
  dispatched : Recovery.Uncertain r.before q
  signed : e.outerVerified r.outer ∧ e.innerVerified b.buildReceipt r
  origin : boundTo q r.outer
  outcome : r.outer.outcome = .passed r.inner
  signer : r.inner.signer = r.outer.signer
  executed : settled q r.launch e.fingerprint r.inner
  success : r.exitCode = 0 ∧ r.cleaned = true ∧ r.complete = true
  environment : b.envFingerprint = e.fingerprint r.launch
  artifacts : b.artifacts = r.artifacts
  counted : r.members.Nodup ∧ r.members.length ≤ 4096
  members : ∀ m, m ∈ r.members ↔ closure e b m

structure Publishable (e : EvidenceStore) (b : Bundle) : Prop where
  source : e.landed b.repo b.revision b.tree
  attribution : Sponsor.Admit e.roots ⟨.release,b.provenance⟩
  names : ReleaseIdentity.Unique b
  signature : e.signed b
  build : (e.origin b.buildReceipt).kind = .buildRelease
  repo : (e.origin b.buildReceipt).binding.repo = b.repo
  exact : (e.origin b.buildReceipt).binding.root = b.tree
  verified : Built e b (e.origin b.buildReceipt) (e.report b.buildReceipt)
  sequence : e.version b.repo b.id b.versionMeta
  external : ∀ n u d kind metadata, (n,ReleaseIdentity.ArtifactDescriptor.externalDigestUri u d kind metadata) ∈ b.artifacts →
    e.pinnedUri u d
  internal : ∀ m, closure e b m → e.active b.repo m

structure Ledger where
  published : Nat → Nat → Option Bundle
  pins : Nat → Nat → Prop

def publish (e : EvidenceStore) (s : Ledger) (b : Bundle) : Ledger :=
  ⟨fun repo id => if repo = b.repo ∧ id = b.id then some b else s.published repo id,
   fun repo m => s.pins repo m ∨ (repo = b.repo ∧ closure e b m)⟩

inductive History (s : Ledger) : Ledger → Prop where
  | start : History s s
  | add {t e b} (before : History s t) (ok : Publishable e b)
      (fresh : t.published b.repo b.id = none) : History s (publish e t b)

variable {s t : Ledger} {b : Bundle} {e : EvidenceStore}

theorem immutable (run : History s t) (known : s.published r i = some b) :
    t.published r i = some b := by
  induction run with
  | start => exact known
  | @add _ _ other _ _ fresh ih =>
    by_cases same : r = other.repo ∧ i = other.id
    · obtain ⟨rfl,rfl⟩ := same
      rw [fresh] at ih
      contradiction
    · simpa [publish,same] using ih

theorem monotonic (run : History s t) (prior : s.pins r m) : t.pins r m := by
  induction run with
  | start => exact prior
  | add _ _ _ ih => exact .inl ih

theorem dependencies (ok : Publishable e b) (required : closure e b m)
    (later : History (publish e s b) t) : e.active b.repo m ∧ t.pins b.repo m :=
  ⟨ok.internal m required,monotonic later (.inr ⟨rfl,required⟩)⟩

theorem bound (ok : Publishable e b) :
    let q := e.origin b.buildReceipt
    q.binding.repo = b.repo ∧ q.binding.root = b.tree ∧
    duplicateAllowed q = false ∧ Built e b q (e.report b.buildReceipt) :=
  ⟨ok.repo,ok.exact,sideEffects (.inl (by rw [ok.build]; decide)),ok.verified⟩

theorem buildSettlement (ok : Publishable e b) :
    let q := e.origin b.buildReceipt
    let r := e.report b.buildReceipt
    Recovery.Uncertain r.before q ∧ r.outer.kind = .buildRelease ∧
      (r.outer.job,r.outer.attempt) = q.key ∧ r.outer.requestHash = q.requestHash ∧
      r.outer.generation = q.authorityGeneration ∧ r.inner.signer = q.signer ∧
      r.inner.env = some b.envFingerprint ∧ r.inner.binding = some q.binding ∧
      b.artifacts = r.artifacts ∧ r.exitCode = 0 ∧ r.cleaned = true ∧ r.complete = true := by
  have built := ok.verified
  obtain ⟨_,job,gen,request,signer,kind⟩ := built.origin
  obtain ⟨binding,_,_,_,_,_,_,env⟩ := built.executed
  exact ⟨built.dispatched,kind.trans ok.build,job,request,gen,built.signer.trans signer,
    env.trans (congrArg some built.environment.symm),binding,built.artifacts,built.success⟩

theorem noFailure (failure : (e.report b.buildReceipt).outer.outcome = .failed code log clean full) :
    ¬Publishable e b := by
  intro allowed
  have outcome := allowed.verified.outcome
  rw [failure] at outcome
  contradiction

theorem sameBuild (first : Publishable e b) (second : Publishable e other)
    (same : b.buildReceipt = other.buildReceipt) :
    b.repo = other.repo ∧ b.tree = other.tree ∧ b.envFingerprint = other.envFingerprint ∧
    b.artifacts = other.artifacts := by
  rw [← first.repo,← first.exact,first.verified.environment,first.verified.artifacts,
      ← second.repo,← second.exact,second.verified.environment,second.verified.artifacts,same]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem countedDependencies (ok : Publishable e b) :
    ∃ ms : List Nat, ms.Nodup ∧ ms.length ≤ 4096 ∧
      ∀ m, (m ∈ ms ↔ closure e b m) ∧ (m ∈ ms → e.active b.repo m) := by
  have verified := ok.verified
  exact ⟨_,verified.counted.1,verified.counted.2,fun m =>
    ⟨verified.members m,fun hit => ok.internal m ((verified.members m).mp hit)⟩⟩

structure Verification where
  registry : QualifiedLanding.Registry
  policy : Nat
  context : Context
  checks : List Check
  receipts : List Receipt

def Verified (s : Ledger) (b : Bundle) (v : Verification) :=
  s.published b.repo b.id = some b ∧ v.context.repo = b.repo ∧ v.context.candidate = b.tree ∧
    QualifiedLanding.requirements v.registry v.policy v.context v.checks v.receipts

theorem checked (ok : Verified s b v) :
    s.published b.repo b.id = some b ∧ v.context.candidate = b.tree ∧
    Required v.context v.checks v.receipts :=
  ⟨ok.1,ok.2.2.1,QualifiedLanding.required ok.2.2.2⟩

theorem unverified (missing : c ∈ v.checks)
    (noPass : ∀ receipt ∈ v.receipts, ¬Accepts v.context c receipt) : ¬ Verified s b v := by
  intro allowed
  obtain ⟨r,present,pass⟩ := (checked allowed).2.2 c missing
  exact noPass r present pass

-- The physical reference is a required replay witness, not something
-- that can be reconstructed from the logical ID alone.
def Recoverable (e : EvidenceStore) (b : Bundle) (packs : JournalProjection.Pack → Prop)
    (inside : JournalProjection.Pack → Nat → Prop) :=
  ∀ m, closure e b m → ∃ p, packs p ∧ inside p m

theorem packDelta {base : JournalProjection.Pack → Prop}
    {inside : JournalProjection.Pack → Nat → Prop} (delta : List JournalProjection.Pack)
    (found : ∀ m, closure e b m →
      (∃ p, base p ∧ inside p m) ∨ ∃ p ∈ delta, inside p m) :
    Recoverable e b (fun p => base p ∨ p ∈ delta) inside := by
  intro m needed
  rcases found m needed with ⟨p,h,hit⟩ | ⟨p,h,hit⟩
  · exact ⟨p,.inl h,hit⟩
  · exact ⟨p,.inr h,hit⟩

-- One Repository. Membership includes the physical Repository component.
-- The authenticated pinned_pack_keys must cover the whole dependency graph.
-- An ID-only post-cut publication fails when any dependency is missing.
def repoMember (repo : Nat) (inside : CutCoverage.Contents) : CutCoverage.Contents :=
  fun k b => k.1 = repo ∧ inside k b

def introduced (landing : JournalProjection.Commit → CutCoverage.Needs) (e : EvidenceStore) :
    CutCoverage.Introduced := ⟨landing,closure e,e.settlementMembers,e.qualificationMembers⟩

theorem missingLocation {before : JournalProjection.State}
    {inside : CutCoverage.Contents} (pack : closure e b m) :
    ¬CutCoverage.guard (repoMember b.repo inside) (introduced landing e) before need
      (.publishRelease b []) := by
  intro checked
  obtain ⟨_,empty,_⟩ := checked.2 _ pack
  contradiction

theorem releasePin (root : ReleaseIdentity.Internal b m)
    (s : JournalProjection.State) (locations : List JournalProjection.Pack)
    (later : List JournalProjection.Entry) :
    (JournalProjection.project s (.publishRelease b locations :: later)).releasePins b.repo b.id m := by
  apply CutCoverage.releaseRetained (s := JournalProjection.step s (.publishRelease b locations))
  exact .inr ⟨rfl,rfl,root⟩

theorem replayClosure {before : JournalProjection.State} {inside : CutCoverage.Contents}
    {later : List JournalProjection.Entry} {resolved : List JournalProjection.Pack}
    (initial : CutCoverage.sufficient (repoMember b.repo inside) need before)
    (checked : CutCoverage.Verified (repoMember b.repo inside) (introduced landing e)
      before need (.publishRelease b resolved :: later)) :
    let db := JournalProjection.project before (.publishRelease b resolved :: later)
    Recoverable e b db.packs (repoMember b.repo inside) ∧
    (∀ m, need m → Index.Has (repoMember b.repo inside) db.packs m) := by
  have final := CutCoverage.replay initial checked
  refine ⟨?_,fun m old => final _ (CutCoverage.retained _ old _)⟩
  intro m dependency
  have fresh : CutCoverage.extend (introduced landing e) need
      (.publishRelease b resolved) m := .inr dependency
  exact final m (CutCoverage.retained _ fresh _)

theorem orderedArtifact (ok : Publishable e b)
    (first : (name,x) ∈ b.artifacts) (second : (name,y) ∈ b.artifacts) : x = y :=
  ReleaseIdentity.singleName ok.names first second

#print axioms immutable
#print axioms monotonic
#print axioms dependencies
#print axioms bound
#print axioms buildSettlement
#print axioms noFailure
#print axioms sameBuild
#print axioms countedDependencies
#print axioms checked
#print axioms unverified
#print axioms packDelta
#print axioms missingLocation
#print axioms releasePin
#print axioms replayClosure
#print axioms orderedArtifact
end Wvn.Release
