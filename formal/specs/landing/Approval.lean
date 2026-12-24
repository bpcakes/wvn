import Evolog
/- §7.1. Only a direct projection of the approved Tree onto the actual
   predecessor can justify a residual. Evolog reachability is derived
   separately from single-head history. Regions range over the complete
   decoded diff, including modes and entry kinds. -/
namespace Wvn.Approval
open Graph

-- Lock items include dependency edges and their endpoint identities.
-- The decoder distinguishes local packages from immutable external IDs.
structure Locks where
  changed : Nat → Prop
  declaredNonExecutableFile : Nat → Prop
  localPackage : Nat → Prop
  unmodifiedManifest : Nat → Prop
  externalOrEdge : Nat → Prop
  pinnedOrEdge : Nat → Prop
  base : Nat → Prop
  approved : Nat → Prop
  approvedBase : Nat → Prop
  requiredByBase : Nat → Prop
  output : Nat → Prop

structure TierTwo (l : Locks) : Prop where
  confinement : ∀ p, l.changed p → l.declaredNonExecutableFile p
  packages : ∀ p, l.localPackage p → l.unmodifiedManifest p ∧ (l.base p ∨ l.approved p)
  origin : ∀ i, l.externalOrEdge i → l.pinnedOrEdge i ∧ (l.base i ∨ l.approved i)
  additions : ∀ i, l.approved i → ¬l.approvedBase i → l.output i
  removals : ∀ i, l.approvedBase i → ¬l.approved i → ¬l.requiredByBase i → ¬l.output i

inductive Region where
  | prose | test | assertion | directive | doctest | checkedFence | code
  | policy | driver | metadata | lockfile | irreversible | unknown
  deriving DecidableEq

structure ChangeSite where
  region : Region
  standaloneMarkdown : Bool
  protectedPath : Bool
  executable : Bool
  syntaxVerified : Bool

def Prose (s : ChangeSite) :=
  s.region = .prose ∧ s.standaloneMarkdown = true ∧ s.protectedPath = false ∧
  s.executable = false ∧ s.syntaxVerified = true

structure Output where
  enabled : Prop
  protectedOffline : Prop
  receiptBound : Prop
  internalPinned : Prop
  confined : Prop
  tierOneChecks : Prop
  locks : Locks

def VerifiedRegenerator (s : ChangeSite) (o : Output) :=
  o.enabled ∧ o.protectedOffline ∧ o.receiptBound ∧ o.internalPinned ∧ o.confined ∧
  ((s.region = .metadata ∧ o.tierOneChecks) ∨
    (s.region = .lockfile ∧ s.executable = false ∧ TierTwo o.locks))

structure Facts where
  repo : Nat
  change : Nat
  log : Evolog.Log Nat
  tree : Nat → Nat
  base : Nat → Nat
  review : Nat → Nat → Nat → Nat → Nat → Prop
  -- Partial function. A conflict has no result.
  cleanRebase : Nat → Nat → Nat → Option Nat
  sameMetadata : Nat → Nat → Prop
  -- A region value includes absence, spelling, kind, mode and exact bytes.
  content : Nat → Nat → Option Nat
  site : Nat → Nat → Nat → ChangeSite
  allowProse : Prop
  -- Indexed by approval, projected Tree, candidate Revision and region.
  output : Nat → Nat → Nat → Nat → Output
  protectedChecks : Nat → Prop
  windowTip : Nat

def Reviewed (f : Facts) (a : Nat) :=
  f.log.known a ∧ f.review f.repo f.change a (f.tree a) (f.tree (f.base a))

def projected (f : Facts) (a target : Nat) :=
  if f.base a = target then some (f.tree a)
  else f.cleanRebase (f.tree (f.base a)) (f.tree a) (f.tree target)

def permitted (f : Facts) (a t final p : Nat) :=
  let site := f.site t (f.tree final) p
  (f.allowProse ∧ Prose site) ∨ VerifiedRegenerator site (f.output a t final p)

def Residual (f : Facts) (a t final : Nat) :=
  ∀ p, f.content t p ≠ f.content (f.tree final) p → permitted f a t final p

def Path (f : Facts) (a final : Nat) :=
  a = final ∨ (f.sameMetadata a final ∧ f.protectedChecks f.windowTip ∧
    ∃ t, projected f a (f.base final) = some t ∧ Residual f a t final)

def Authorized (f : Facts) (final : Nat) :=
  ∃ a, Reviewed f a ∧ Path f a final

structure Audit (f : Facts) (a final : Nat) : Prop where
  bound : Reviewed f a
  direct : Path f a final

variable {f : Facts} {a final t p : Nat}

theorem lineage (ok : Authorized f final) : ∃ start, Audit f start final := by
  obtain ⟨start,review,proof⟩ := ok
  exact ⟨start,review,proof⟩

theorem auditSound (audit : Audit f a final) : Reviewed f a ∧ Path f a final :=
  ⟨audit.bound,audit.direct⟩

theorem parentHistory (safe : Evolog.Safe f.log) (single : ∀ h, f.log.head h ↔ h = final)
    (review : Reviewed f a) : Reach f.log.parent final a := by
  obtain ⟨h,head,chain⟩ := safe.visible a review.1
  rwa [← (single h).mp head]

theorem directOnly (path : Path f a final) (changed : f.base a ≠ f.base final) :
    ∃ t, f.cleanRebase (f.tree (f.base a)) (f.tree a) (f.tree (f.base final)) = some t ∧
      Residual f a t final := by
  rcases path with same | ⟨_,_,t,hit,rest⟩
  · exact False.elim (changed (congrArg f.base same))
  · exact ⟨t,by simpa [projected,changed] using hit,rest⟩

theorem sameTip (path : Path f a final) (same : f.base a = f.base final) :
    Residual f a (f.tree a) final := by
  rcases path with rfl | ⟨_,_,t,hit,rest⟩
  · exact fun _ diff => False.elim (diff rfl)
  · simp [projected,same] at hit
    exact hit.symm ▸ rest

theorem exactReview (review : Reviewed f final) : Authorized f final :=
  ⟨final,review,.inl rfl⟩

theorem residualBound (ok : Residual f a t final)
    (diff : f.content t p ≠ f.content (f.tree final) p) :
    let site := f.site t (f.tree final) p
    (site.region = .prose ∧ f.allowProse ∧ Prose site) ∨
    ((site.region = .metadata ∨ site.region = .lockfile) ∧
      VerifiedRegenerator site (f.output a t final p)) := by
  rcases ok p diff with h | h
  · exact .inl ⟨h.2.1,h⟩
  · exact .inr ⟨h.2.2.2.2.2.imp And.left And.left,h⟩

theorem forbidden (ok : Residual f a t final)
    (deny : (f.site t (f.tree final) p).region ∉ [.prose,.metadata,.lockfile]) :
    f.content t p = f.content (f.tree final) p := by
  apply Classical.byContradiction
  intro diff
  rcases residualBound ok diff with h | h
  · exact deny (by simp [h.1])
  · apply deny
    rcases h.1 with h | h <;> simp [h]

theorem signedAndPinned (ok : Residual f a t final)
    (diff : f.content t p ≠ f.content (f.tree final) p)
    (generated : (f.site t (f.tree final) p).region ≠ .prose) :
    let o := f.output a t final p
    o.protectedOffline ∧ o.receiptBound ∧ o.internalPinned := by
  obtain ⟨_,_,h⟩ := (residualBound ok diff).resolve_left (fun h => generated h.1)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem lockIntent {l : Locks} (ok : TierTwo l) (i : Nat)
    (removed : l.approvedBase i ∧ ¬ l.approved i) (back : l.output i) : l.requiredByBase i :=
  Classical.byContradiction fun free => ok.removals i removed.1 removed.2 free back

#print axioms lineage
#print axioms auditSound
#print axioms parentHistory
#print axioms directOnly
#print axioms sameTip
#print axioms exactReview
#print axioms residualBound
#print axioms forbidden
#print axioms signedAndPinned
#print axioms lockIntent

end Wvn.Approval
