import Lockfile
/- §7.1. Finite facts from the complete direct residual diff and the
   parsed lockfiles. Node identities include version, exact source and
   pin. Edge identities include both endpoints. Required is reachability
   from the current base roots, not all nodes ever present in the base. -/
namespace Wvn.ApprovalDecision
open Approval

structure LockGraph where
  changed : List Nat
  declared : List Nat
  oldRegular : List Nat
  newRegular : List Nat
  localNodes : List Nat
  manifests : List Nat
  pinnedSources : List Nat
  edges : List Nat
  base : List Nat
  approved : List Nat
  beforeApproval : List Nat
  required : List Nat
  output : List Nat

def facts (l : LockGraph) : Locks where
  changed p := p ∈ l.changed
  declaredNonExecutableFile p := p ∈ l.declared ∧ p ∈ l.oldRegular ∧ p ∈ l.newRegular
  localPackage i := i ∈ l.output ∧ i ∈ l.localNodes
  unmodifiedManifest i := i ∈ l.manifests
  externalOrEdge i := i ∈ l.output ∧ i ∉ l.localNodes
  pinnedOrEdge i := i ∈ l.pinnedSources ∨ i ∈ l.edges
  base i := i ∈ l.base
  approved i := i ∈ l.approved
  approvedBase i := i ∈ l.beforeApproval
  requiredByBase i := i ∈ l.required
  output i := i ∈ l.output

def tierTwo (l : LockGraph) :=
  (l.changed.all fun p => decide (p ∈ l.declared ∧ p ∈ l.oldRegular ∧ p ∈ l.newRegular)) &&
  (l.output.all fun i => decide (i ∈ l.localNodes → i ∈ l.manifests ∧ (i ∈ l.base ∨ i ∈ l.approved))) &&
  (l.output.all fun i => decide (i ∉ l.localNodes →
    (i ∈ l.pinnedSources ∨ i ∈ l.edges) ∧ (i ∈ l.base ∨ i ∈ l.approved))) &&
  (l.approved.all fun i => decide (i ∉ l.beforeApproval → i ∈ l.output)) &&
  (l.beforeApproval.all fun i => decide (i ∉ l.approved → i ∉ l.required → i ∉ l.output))

theorem locksIff : tierTwo l = true ↔ TierTwo (facts l) := by
  simp only [tierTwo,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨files,localOk⟩,external⟩,add⟩,drop⟩ =>
    ⟨files,fun i h => localOk i h.1 h.2,fun i h => external i h.1 h.2,add,drop⟩,
    fun valid => ⟨⟨⟨⟨valid.confinement,fun i out loc => valid.packages i ⟨out,loc⟩⟩,
      fun i out ext => valid.origin i ⟨out,ext⟩⟩,valid.additions⟩,valid.removals⟩⟩

theorem decodedLock (decoded : facts l = Lockfile.locks cut) :
    tierTwo l = true ↔ TierTwo (Lockfile.locks cut) := by rw [locksIff,decoded]

structure Delta where
  site : ChangeSite
  enabled : Bool
  protectedOffline : Bool
  receiptBound : Bool
  pinned : Bool
  confined : Bool
  tierOneChecks : Bool
  graph : LockGraph

def output (d : Delta) : Output :=
  ⟨d.enabled = true,d.protectedOffline = true,d.receiptBound = true,d.pinned = true,
    d.confined = true,d.tierOneChecks = true,facts d.graph⟩

def permittedSite (prose : Bool) (d : Delta) :=
  (prose && decide (d.site.region = .prose ∧ d.site.standaloneMarkdown = true ∧
    d.site.protectedPath = false ∧ d.site.executable = false ∧ d.site.syntaxVerified = true)) ||
  (d.enabled && d.protectedOffline && d.receiptBound && d.pinned && d.confined &&
    (decide (d.site.region = .metadata ∧ d.tierOneChecks = true) ||
     (decide (d.site.region = .lockfile ∧ d.site.executable = false) && tierTwo d.graph)))

theorem siteIff : permittedSite opt d = true ↔
    (opt = true ∧ Prose d.site) ∨ VerifiedRegenerator d.site (output d) := by
  simp only [permittedSite,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,locksIff,
    Prose,VerifiedRegenerator,output,and_assoc]

structure Identity where
  repo : Nat
  change : Nat
  revision : Nat
  tree : Nat
  baseTree : Nat
  deriving DecidableEq

structure Candidate where
  signed : Identity
  source : Identity
  known : Bool
  verified : Bool
  final : Nat
  approvedBase : Nat
  target : Nat
  direct : Option Nat
  metadata : Bool
  protectedChecks : Bool
  allowProse : Bool
  residual : List Delta

def projection (q : Candidate) :=
  if q.approvedBase = q.target then some q.source.tree else q.direct

def approve (q : Candidate) :=
  q.known && q.verified && decide (q.signed = q.source) &&
  decide (q.source.revision = q.final → q.approvedBase = q.target) &&
  (decide (q.source.revision = q.final) ||
    (q.metadata && q.protectedChecks && (projection q).isSome &&
     q.residual.all (permittedSite q.allowProse)))

def Review (q : Candidate) :=
  q.known = true ∧ q.verified = true ∧ q.signed = q.source

def Covered (q : Candidate) :=
  ∀ d ∈ q.residual, (q.allowProse = true ∧ Prose d.site) ∨ VerifiedRegenerator d.site (output d)

theorem approveIff : approve q = true ↔ Review q ∧ (q.source.revision = q.final → q.approvedBase = q.target) ∧
    (q.source.revision = q.final ∨
     (q.metadata = true ∧ q.protectedChecks = true ∧ (projection q).isSome = true ∧ Covered q)) := by
  simp only [approve,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Review,Covered,
    List.all_eq_true,siteIff,and_assoc]

theorem unchanged (ok : approve q = true) (same : q.source.revision = q.final) :
    q.approvedBase = q.target := (approveIff.mp ok).2.1 same

theorem wrongBase (same : q.source.revision = q.final) (different : q.approvedBase ≠ q.target) :
    approve q = false := Bool.eq_false_iff.mpr (fun ok => different (unchanged ok same))

-- Link the bytes-to-facts decoder's obligations to the existing
-- declarative witness. Coverage is bidirectional, so a dropped or
-- invented region is not a valid refinement of this input.
def At (f : Facts) (q : Candidate) (t p : Nat) (d : Delta) :=
  f.content t p ≠ f.content (f.tree q.final) p ∧
  d.site = f.site t (f.tree q.final) p ∧
  output d = f.output q.source.revision t q.final p

structure Decoded (q : Candidate) (f : Facts) : Prop where
  sourceBase : q.approvedBase = f.base q.source.revision
  position : q.target = f.base q.final
  review : Review q ↔ Reviewed f q.source.revision
  metadata : q.metadata = true ↔ f.sameMetadata q.source.revision q.final
  checks : q.protectedChecks = true ↔ f.protectedChecks f.windowTip
  direct : projection q = projected f q.source.revision (f.base q.final)
  prose : q.allowProse = true ↔ f.allowProse
  exact : ∀ t, projection q = some t → ∀ d ∈ q.residual, ∃ p, At f q t p d
  complete : ∀ t, projection q = some t → ∀ p, f.content t p ≠ f.content (f.tree q.final) p →
    ∃ d ∈ q.residual, At f q t p d

theorem coverage (input : Decoded q f) (proj : projection q = some t) :
    Covered q ↔ Residual f q.source.revision t q.final := by
  constructor
  · intro ok p diff
    obtain ⟨d,h,_,site,out⟩ := input.complete t proj p diff
    have result := ok d h
    rw [site,out,input.prose] at result
    exact result
  · intro ok d h
    obtain ⟨p,diff,site,out⟩ := input.exact t proj d h
    rw [site,out,input.prose]
    exact ok p diff

theorem directApproval (input : Decoded q f) :
    approve q = true ↔ Reviewed f q.source.revision ∧ Path f q.source.revision q.final := by
  have sameBase : q.source.revision = q.final → q.approvedBase = q.target := by
    intro same
    rw [input.sourceBase,input.position,same]
  rw [approveIff,iff_true_intro sameBase,true_and,input.review,input.metadata,input.checks,Path,←input.direct]
  cases h : projection q with
  | none => simp
  | some t => simp [coverage input h]

theorem authorization (input : Decoded q f) (ok : approve q = true) : Authorized f q.final :=
  ⟨q.source.revision,(directApproval input).mp ok⟩

#print axioms locksIff
#print axioms decodedLock
#print axioms siteIff
#print axioms approveIff
#print axioms unchanged
#print axioms wrongBase
#print axioms coverage
#print axioms directApproval
#print axioms authorization

end Wvn.ApprovalDecision
