import JournalProjection
/- L1 admission. The journal state gives a single decision view.
   Roles, exact signatures, the policy decoder, affected paths, durable
   exclusive locks and Pack acquisition are separate assumptions. -/
namespace Wvn.Reservation
open JournalProjection QualifiedLanding PolicyCut Evidence

structure Override where
  id : Nat
  repo : Nat
  branch : Nat
  base : Nat
  candidate : Nat
  waived : List Nat
  voters : List Nat
  reason : List Nat

structure Request where
  d : Land.Decision
  branch : Nat
  generation : Nat
  base : Policy
  candidate : Policy
  digest : Nat
  approvals : Signoff
  scopes : Registry
  rules : Sponsor.Rules
  provenance : Nat → Capabilities.Provenance
  reviewer : Capabilities.Provenance
  signedReview : Nat → Capabilities.Provenance → Prop
  exception : Option Override
  quorum : Nat
  outOfBand : Override → Nat → Prop
  unrunnable : Check → Prop

def Justified (s : State) (q : Request) (o : Override) :=
  o.repo = q.d.facts.repo ∧ o.branch = q.branch ∧ o.base = q.d.expected ∧
  o.candidate = q.d.final ∧ o.reason ≠ [] ∧ o.waived ≠ [] ∧
  Sponsor.PolicyQuorum s.roots q.base.owners q.quorum (q.outOfBand o) o.voters ∧
  ∀ i ∈ o.waived, ∃ c ∈ q.base.landing, c.id = i ∧ q.unrunnable c

def Reviewed (s : State) (q : Request) :=
  ∃ a, Approval.Reviewed q.d.facts a ∧ Approval.Path q.d.facts a q.d.final ∧
    q.signedReview a q.reviewer ∧
    Sponsor.IndependentReview s.roots q.rules (q.provenance a) q.reviewer ∧
    Sponsor.IndependentReview s.roots q.rules (q.provenance q.d.final) q.reviewer

structure Allowed (s : State) (q : Request) : Prop where
  tip : s.tips (q.d.facts.repo,q.branch) = some q.d.expected
  native : s.native q.d.facts.repo = true
  generation : q.generation = s.generation
  ceiling : q.d.ctx.now ≤ s.ceiling
  taint : q.d.ctx.taintGen = s.scopes
  enrolled : q.d.ctx.enrolled = s.signers
  signer : q.d.ctx.taintedSigner = s.revoked
  parity : q.scopes.retained = s.qualified
  current : Land.Current q.d q.d.expected
  review : Reviewed s q
  active : q.base.digest = q.digest
  base : q.d.policy q.d.expected = q.base.landing
  candidate : q.d.policy q.d.final = q.candidate.landing
  owners : noWeaker q.base q.candidate ∨
    q.approvals q.base.owners q.d.facts.repo q.d.facts.change q.d.final
  overrideValid : ∀ o, q.exception = some o → Justified s q o
  baseChecks : ∀ c ∈ q.base.landing,
    (∃ r ∈ q.d.receipts, selected q.scopes q.d.expected q.d.ctx c r) ∨
    (∃ o, q.exception = some o ∧ c.id ∈ o.waived ∧ q.unrunnable c)
  candidateChecks : requirements q.scopes q.d.final q.d.ctx q.candidate.landing q.d.receipts
  introduced : Transitions q.scopes q.d q.candidate

variable {s : State} {q : Request} {c : Check}

theorem ordinary (ok : Allowed s q) (normal : q.exception = none) :
    Admission q.scopes q.d q.d.expected q.digest q.base q.candidate q.approvals := by
  obtain ⟨a,review,path,_⟩ := ok.review
  refine ⟨ok.current,⟨a,review,path⟩,ok.active,ok.base,ok.candidate,ok.owners,?_,
    ok.candidateChecks,ok.introduced⟩
  intro rule required
  rcases ok.baseChecks rule required with checked | ⟨_,contrary,_⟩
  · exact checked
  · rw [normal] at contrary
    contradiction

theorem noCandidateWaiver (ok : Allowed s q) (needed : c ∈ q.candidate.landing) :
    ∃ r ∈ q.d.receipts, selected q.scopes q.d.final q.d.ctx c r :=
  ok.candidateChecks c needed

theorem unchangedFailure (needed : c ∈ q.candidate.landing)
    (fails : ∀ r ∈ q.d.receipts, ¬Accepts q.d.ctx c r) : ¬Allowed s q := by
  intro ok
  obtain ⟨r,hit,pass⟩ := noCandidateWaiver ok needed
  exact fails r hit (evidence pass)

theorem waiverBound (ok : Allowed s q) (needed : c ∈ q.base.landing)
    (fails : ∀ r ∈ q.d.receipts, ¬Accepts q.d.ctx c r) :
    ∃ o, q.exception = some o ∧ Justified s q o ∧ c.id ∈ o.waived ∧ q.unrunnable c := by
  rcases ok.baseChecks c needed with ⟨r,h,e⟩ | ⟨o,h,listed,broken⟩
  · exact False.elim (fails r h (evidence e))
  · exact ⟨o,h,ok.overrideValid o h,listed,broken⟩

theorem humanWaiver (ok : Allowed s q) (declared : q.exception = some o)
    (owner : a ∈ q.base.owners) (live : s.roots a = some .Human) :
    ∃ h ∈ o.voters, s.roots h = some .Human := by
  obtain ⟨_,_,_,_,_,_,quorum,_⟩ := ok.overrideValid o declared
  exact quorum.human ⟨a,owner,live⟩

theorem noSelf (same : (q.provenance q.d.final).actor = q.reviewer.actor ∨
    (q.provenance q.d.final).thread = q.reviewer.thread) : ¬Allowed s q := by
  intro ok
  obtain ⟨_,_,_,_,_,independent⟩ := ok.review
  exact Sponsor.noSelf same.symm independent

theorem staleGeneration (moved : s.generation ≠ q.generation) :
    ¬ Allowed s q := fun ok => moved ok.generation.symm

theorem qualifiedReuse (ok : Allowed s q) (needed : c ∈ q.candidate.landing)
    (other : ∀ r ∈ q.d.receipts, ∀ w, r.binding = some w → w.root ≠ q.d.ctx.candidate) :
    ∃ p ∈ s.qualified, Passed q.scopes (q.scopes.configuration q.d.final c) p := by
  obtain ⟨r,hit,satisfied⟩ := ok.candidateChecks c needed
  obtain ⟨w,m⟩ := evidence satisfied
  obtain ⟨_,p,passed,_⟩ := crossing satisfied m.bound.1 (other r hit w m.bound.1)
  exact ⟨p,ok.parity ▸ passed.retained,passed⟩

def sampleState : State :=
  {tips := fun _ => some 0, roots := Sponsor.enrolled, qualified := [pair], ceiling := 100
   native := fun repo => repo == 1, signers := Witness.ctx.enrolled}
noncomputable def sample : Request where
  d := decision
  branch := 7
  generation := 0
  base := rules
  candidate := rules
  digest := 31
  approvals := owner
  scopes := registry [pair]
  rules := ⟨false,true⟩
  provenance _ := Sponsor.worker
  reviewer := Sponsor.human
  signedReview a p := a = 1 ∧ p = Sponsor.human
  exception := none
  quorum := 1
  outOfBand _ _ := False
  unrunnable _ := False

theorem admitted : Allowed sampleState sample := by
  refine ⟨rfl,rfl,rfl,by change (100:Nat) ≤ 100; decide,rfl,rfl,rfl,rfl,granted.current,?_,
    granted.active,granted.base,granted.candidate,granted.owners,?_,?_,
    granted.candidateChecks,granted.introduced⟩
  · exact ⟨1,⟨.inr rfl,rfl,rfl,rfl,rfl,rfl⟩,.inl rfl,
      ⟨rfl,rfl⟩,Sponsor.autonomous,Sponsor.autonomous⟩
  · intro o bad
    cases bad
  · exact fun rule mem => .inl (granted.baseChecks rule mem)

theorem restoredRejects :
    ¬Allowed (step sampleState (.barrier 1 60100)) sample :=
  staleGeneration (by decide)

#print axioms ordinary
#print axioms noCandidateWaiver
#print axioms unchangedFailure
#print axioms waiverBound
#print axioms humanWaiver
#print axioms noSelf
#print axioms staleGeneration
#print axioms qualifiedReuse
#print axioms admitted
#print axioms restoredRejects
end Wvn.Reservation
