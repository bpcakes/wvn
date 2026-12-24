import ProseGuard
import PrincipalKeys
/- PS-WIRE-POL-01. Authentication and the direct projection must
   agree on the exact signed identity. No admission result is read from
   a client cache. Live role and key sets are from the decision prefix. -/
namespace Wvn.LandingApproval
open ApprovalDecision

structure Actor where
  id : Nat
  sponsor : Nat
  kind : PrincipalKeys.Kind
  thread : Nat
  deriving DecidableEq

structure Authorization where
  owner : Actor
  holder : Nat
  repos : List Nat
  fromMs : Nat
  untilMs : Nat
  approveVerb : Bool
  chainLive : Bool
  verified : Bool

inductive Auth where
  | direct
  | delegated (claims : Authorization)

structure Signed where
  revision : Identity
  reviewer : Actor
  approvedAt : Nat
  signer : Nat
  auth : Auth
  validSignature : Bool

structure Facts where
  now : Nat
  author : Actor
  roles : List Nat
  principals : List (Nat × PrincipalKeys.Kind)
  keys : List (Nat × Nat)
  revoked : List Nat

def resolved (c : Facts) (s : Signed) : Bool :=
  match s.auth with
  | .direct => decide ((s.reviewer.sponsor,s.signer) ∈ c.keys)
  | .delegated a =>
    a.verified && a.chainLive && a.approveVerb &&
    decide (s.reviewer = a.owner ∧ s.signer = a.holder ∧ s.revision.repo ∈ a.repos ∧
      a.fromMs ≤ s.approvedAt ∧ c.now < a.untilMs)

def authorizes (c : Facts) (s : Signed) :=
  s.validSignature && resolved c s &&
  decide (s.reviewer.id ≠ c.author.id ∧ s.reviewer.thread ≠ c.author.thread ∧
    s.approvedAt ≤ c.now ∧ s.signer ∉ c.revoked ∧ s.reviewer.sponsor ∈ c.roles ∧
    (s.reviewer.sponsor,s.reviewer.kind) ∈ c.principals)

def covers (c : Facts) (s : Signed) (q : Candidate) (tierThree : Bool) :=
  authorizes c s && decide (s.revision = q.signed) && approve q &&
    (decide (q.source.revision = q.final) || !tierThree)

theorem binding (hit : covers c s q tier = true) :
    authorizes c s = true ∧ s.revision = q.source ∧ approve q = true ∧
      (q.source.revision = q.final ∨ tier = false) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at hit
  obtain ⟨⟨⟨auth,eq⟩,ok⟩,tier⟩ := hit
  exact ⟨auth,eq.trans (approveIff.mp ok).1.2.2,ok,tier⟩

theorem independent (ok : authorizes c s = true) :
    s.reviewer.id ≠ c.author.id ∧ s.reviewer.thread ≠ c.author.thread ∧
    s.signer ∉ c.revoked ∧ s.reviewer.sponsor ∈ c.roles := by
  simp only [authorizes,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.2.1,ok.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩

theorem delegated (ok : authorizes c s = true) (auth : s.auth = .delegated a) :
    a.chainLive = true ∧ a.approveVerb = true ∧ s.reviewer = a.owner ∧ s.signer = a.holder ∧
    s.revision.repo ∈ a.repos ∧ a.fromMs ≤ s.approvedAt ∧ c.now < a.untilMs := by
  have res := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [resolved,auth,Bool.and_eq_true,decide_eq_true_eq] at res
  exact ⟨res.1.1.2,res.1.2,res.2⟩

theorem fromApproved (hit : covers c s q tier = true) (old : q.source.revision ≠ q.final) :
    tier = false ∧ q.metadata = true ∧ q.protectedChecks = true ∧
      (projection q).isSome = true ∧ Covered q := by
  obtain ⟨_,_,accepted,level⟩ := binding hit
  exact ⟨level.resolve_left old,(approveIff.mp accepted).2.2.resolve_left old⟩

theorem projected (decoded : Decoded q f) (hit : covers c s q tier = true) :
    Approval.Authorized f q.final := authorization decoded (binding hit).2.2.1

theorem lockConfinement (hit : covers c s q tier = true)
    (diff : q.source.revision ≠ q.final) (member : d ∈ q.residual)
    (site : d.site.region = .lockfile) :
    d.protectedOffline = true ∧ d.receiptBound = true ∧ d.pinned = true ∧ tierTwo d.graph = true := by
  have cov := (fromApproved hit diff).2.2.2.2 d member
  rw [← siteIff] at cov
  simp [permittedSite,site] at cov
  exact ⟨cov.1.1.1.1.2,cov.1.1.1.2,cov.1.1.2,cov.2.2⟩

#print axioms binding
#print axioms independent
#print axioms delegated
#print axioms fromApproved
#print axioms projected
#print axioms lockConfinement

end Wvn.LandingApproval
