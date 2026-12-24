import ShardedReplay
import LandingCommit
import RecoveryBudget
/- §§3.3, 7.2. The two check lists apply to the cumulative transition.
   No intermediate Revision is assumed to have passed a protected Check.
   All candidates share one Repository, Tree lookup and authority cut. -/
namespace Wvn.Window
open JournalProjection QualifiedLanding Evidence PolicyCut

structure Candidate where
  facts : Approval.Facts
  revision : Nat
  isBatchTip : Bool
  policyEdit : Bool
  revert : Bool
  parentChange : Option Nat
  conflict : Prop
  approval : Nat
  reviewer : Capabilities.Provenance
  attested : Nat → Capabilities.Provenance → Prop
  author : Nat → Capabilities.Provenance
  rules : Sponsor.Rules

def change (c : Candidate) := c.facts.change

def chain : Nat → List Candidate → Nat → Prop
  | start, [], finish => start = finish
  | start, c :: cs, finish =>
    c.facts.base c.revision = start ∧ c.isBatchTip = cs.isEmpty ∧ chain c.revision cs finish

def ordered : List Nat → List Candidate → Prop
  | _, [] => True
  | done, c :: cs =>
    (∀ parent, c.parentChange = some parent → parent ∈ done) ∧ ordered (change c :: done) cs

abbrev ConsumerKey := Nat × Nat

structure ConsumerView where
  repo : Nat
  branch : Nat
  revision : Option Nat
  checkedOrdinal : Nat
  deriving DecidableEq

structure Request where
  repo : Nat
  branch : Nat
  first : Nat
  last : Nat
  maxBatch : Nat
  items : List Candidate
  tree : Nat → Nat
  policy : Nat → Policy
  context : Context
  receipts : List Receipt
  irreversible : StateLedger.Policy
  scopes : Registry
  generation : Nat
  landingId : Nat
  maxReservationMs : Nat
  checked : Nat
  pinned : List Pack
  retract : Candidate → Nat → Prop
  ownerSignoff : Nat → Nat → Prop
  requiredConsumers : ConsumerKey → Prop
  observed : ConsumerKey → ConsumerView
  checkedTip : Nat → ConsumerKey → ConsumerView -- sample at local decision time
  grantExpiry : Nat
  authorized : Prop
  changesFree : Prop
  branchFree : Prop

def Compatible (s : State) (w : Request) (c : Candidate) :=
  StateLedger.Compatible w.irreversible s.applied w.repo (change c)
    (c.facts.base c.revision) c.revision

structure Eligible (s : State) (w : Request) (c : Candidate) : Prop where
  repo : c.facts.repo = w.repo
  trees : c.facts.tree = w.tree
  tip : c.facts.windowTip = w.tree w.last
  sole : ∀ h, c.facts.log.head h ↔ h = c.revision
  history : Evolog.Safe c.facts.log
  attestation : c.attested c.approval c.reviewer
  clean : ¬c.conflict
  irreversible : Compatible s w c
  review : Approval.Reviewed c.facts c.approval
  path : Approval.Path c.facts c.approval c.revision
  signed : Sponsor.IndependentReview s.roots c.rules (c.author c.approval) c.reviewer
  independent : Sponsor.IndependentReview s.roots c.rules (c.author c.revision) c.reviewer
  solo : c.policyEdit = true ∨ c.revert = true → w.items.length = 1
  policy : c.policyEdit = false → w.policy c.revision = w.policy w.first

structure Admitted (s : State) (v : JournalFrame.View) (w : Request) : Prop where
  current : s.tips (w.repo,w.branch) = some w.first
  native : s.native w.repo = true
  authority : w.authorized
  exclusive : w.changesFree ∧ w.branchFree
  generation : w.generation = s.generation ∧ s.generation = v.generation
  owned : ∀ k ∈ w.pinned, k.1 = w.repo
  prefixLen : w.checked = v.cursor (.repo w.repo)
  clock : w.context.now ≤ s.ceiling
  nonempty : 1 ≤ w.items.length
  bounded : w.items.length ≤ w.maxBatch
  distinctBase : w.first ∉ w.items.map Candidate.revision
  unique : (w.items.map change).Nodup ∧ (w.items.map Candidate.revision).Nodup
  exactChain : chain w.first w.items w.last
  stack : ordered [] w.items
  each : ∀ c ∈ w.items, Eligible s w c
  both : w.context.repo = w.repo ∧ w.context.base = w.tree w.first ∧
    w.context.candidate = w.tree w.last
  roles : w.context.enrolled = s.signers ∧ w.context.taintedSigner = s.revoked
  taint : w.context.taintGen = s.scopes
  parity : w.scopes.retained = s.qualified
  consumers : ∀ r, w.requiredConsumers r → w.observed r = w.checkedTip w.context.now r
  live : w.context.now < w.grantExpiry
  writable : RecoveryBudget.repo w.checked = true
  deadline : JournalFrame.CanAdd w.context.now w.maxReservationMs
  owners : noWeaker (w.policy w.first) (w.policy w.last) ∨ w.ownerSignoff w.first w.last
  baseChecks : requirements w.scopes w.first w.context (w.policy w.first).landing w.receipts
  tipChecks : requirements w.scopes w.last w.context (w.policy w.last).landing w.receipts
  introduced : ∀ c ∈ (w.policy w.last).definitions, w.scopes.introduced w.last c →
    ∃ p, Passed w.scopes (w.scopes.configuration w.last c) p ∧
      w.scopes.tree w.repo (w.scopes.configuration w.last c).revision = w.tree w.last ∧
      (w.scopes.configuration w.last c).repo = w.repo ∧
      (w.scopes.configuration w.last c).spec = c.spec ∧
      w.scopes.scopeRun (w.scopes.configuration w.last c) = c

variable {w : Request} {s : State} {v : JournalFrame.View}

theorem multi (ok : Admitted s v w) (burst : 1 < w.items.length) (mem : c ∈ w.items) :
    w.policy c.revision = w.policy w.first ∧ c.revert = false ∧ c.policyEdit = false := by
  have item := ok.each _ mem
  have no : ¬(c.policyEdit = true ∨ c.revert = true) :=
    fun h => (Nat.ne_of_gt burst) (item.solo h)
  simp at no
  exact ⟨item.policy no.1,no.2,no.1⟩

theorem reviewed (ok : Admitted s v w) (mem : c ∈ w.items) :
    Approval.Authorized c.facts c.revision ∧ Compatible s w c ∧ ¬c.conflict := by
  have item := ok.each _ mem
  exact ⟨⟨c.approval,item.review,item.path⟩,item.irreversible,item.clean⟩

theorem ancestry (ok : Admitted s v w) (mem : c ∈ w.items) :
    Graph.Reach c.facts.log.parent c.revision c.approval ∧
    c.attested c.approval c.reviewer := by
  have item := ok.each _ mem
  obtain ⟨h,head,path⟩ := item.history.visible _ item.review.1
  rw [(item.sole h).mp head] at path
  exact ⟨path,item.attestation⟩

theorem noRevokedSponsor (s : State) (later : List Entry) (mem : c ∈ w.items) :
    ¬ Admitted (project (step s (.revokeSponsor c.reviewer.sponsor)) later) v w := by
  intro ok
  obtain ⟨_,live,_⟩ := (ok.each c mem).signed.approverValid.1
  rw [revokedSponsor] at live
  contradiction

theorem tipOnly (ok : chain start xs finish) (mem : c ∈ xs) (unique : (xs.map Candidate.revision).Nodup) :
    c.isBatchTip = true ↔ c.revision = finish := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨_,flag,tail⟩ := ok
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | later
    · cases rest with
      | nil =>
        change c.revision = finish at tail
        simp [flag,tail]
      | cons b ls =>
        have last : ∀ (start : Nat) (xs : List Candidate),
            chain start xs finish → xs ≠ [] → finish ∈ xs.map Candidate.revision := by
          intro start xs
          induction xs generalizing start with
          | nil => simp
          | cons x more inv =>
            rintro ⟨_,_,suffix⟩ _
            by_cases empty : more = []
            · subst more
              change x.revision = finish at suffix
              simp [suffix]
            · exact List.mem_cons_of_mem _ (inv _ suffix empty)
        have ne : c.revision ≠ finish := fun eq => absent (eq.symm ▸ last _ _ tail (by simp))
        simp [flag,ne]
    · exact ih tail later nodup

theorem bothPolicies (ok : Admitted s v w) :
    Required w.context (w.policy w.first).landing w.receipts ∧
    Required w.context (w.policy w.last).landing w.receipts :=
  ⟨required ok.baseChecks,required ok.tipChecks⟩

theorem crossTree (ok : Admitted s v w) (needed : c ∈ (w.policy w.last).landing)
    (foreign : ∀ r ∈ w.receipts, ∀ b, r.binding = some b → b.root ≠ w.context.candidate) :
    c.strict = true ∧ ∃ p, Passed w.scopes (w.scopes.configuration w.last c) p := by
  obtain ⟨r,mem,selected⟩ := ok.tipChecks _ needed
  obtain ⟨b,matchR⟩ := evidence selected
  obtain ⟨strict,p,pass,_⟩ := crossing selected matchR.bound.1 (foreign r mem _ matchR.bound.1)
  exact ⟨strict,p,pass⟩

def landed (i : Candidate) : LandedRevision :=
  ⟨change i,i.revision,i.facts.base i.revision,i.facts.tree i.revision,i.isBatchTip⟩

-- The ordinary window, with both policy lists satisfied. Held in
-- LandingCommit covers the separate solo PolicyOverride case.
structure Record (w : Request) (c : Commit) : Prop where
  id : c.id = w.landingId
  target : c.branch = (w.repo,w.branch)
  gen : c.authorityGeneration = w.generation
  time : c.decidedAt = w.context.now
  tip : c.final = w.last
  rows : c.revisions = w.items.map landed
  pins : c.delta = w.pinned
  ordinary : c.policyOverride = none
  coupled : ∀ scope, c.affected scope ↔
    ∃ item ∈ w.items, item.revert = true ∧ w.retract item scope

-- Passing time or an independent downstream PUT cannot move the
-- authoritative instant of a successful L1. A retry is a new admission.
theorem decisionSnapshot (ok : Admitted s v w) (binding : Record w c) :
    c.decidedAt < w.grantExpiry ∧ c.decidedAt ≤ s.ceiling ∧
    (∀ r, w.requiredConsumers r → w.observed r = w.checkedTip c.decidedAt r) ∧
    JournalFrame.CanAppend w.checked := by
  rw [binding.time]
  have room := RecoveryBudget.repoExact.mp ok.writable
  exact ⟨ok.live,ok.clock,ok.consumers,by unfold JournalFrame.CanAppend; omega⟩

def expires (w : Request) := w.context.now + w.maxReservationMs

theorem protectedBudget (ok : Admitted s v w) :
    w.checked + RecoveryBudget.maxOpen + 2 + RecoveryBudget.retryMargin < JournalFrame.maxSQL ∧
    expires w < JournalFrame.maxSQL := by
  have room := RecoveryBudget.repoExact.mp ok.writable
  exact ⟨by omega,(JournalFrame.checkedAdd _ _).mp ok.deadline⟩

theorem refuseExhaustion {w : Request} (blocked : RecoveryBudget.normalMaxRepoOrdinal ≤ w.checked) :
    ¬ Admitted s v w :=
  fun ok => Nat.not_lt_of_ge blocked (RecoveryBudget.ordinal.mp ok.writable)

theorem mustResample (retry : Admitted s v w) (needed : w.requiredConsumers r)
    (changed : old ≠ w.checkedTip w.context.now r) : w.observed r ≠ old :=
  fun stale => changed (stale.symm.trans (retry.consumers r needed))

theorem retryExpired (late : w.grantExpiry ≤ w.context.now) : ¬ Admitted s v w :=
  fun admitted => Nat.not_lt_of_ge late admitted.live

theorem lostPrefix (wonElsewhere : w.checked < v.cursor (.repo w.repo)) : ¬ Admitted s v w :=
  fun admitted => (Nat.ne_of_lt wonElsewhere) admitted.prefixLen

theorem revisionOrder (binding : Record w c) :
    c.lineage = w.items.map Candidate.revision := by
  rw [Commit.lineage,binding.rows,List.map_map]
  rfl

theorem coupledSolo (ok : Admitted s v w) (binding : Record w c) (affects : c.affected scope) :
    w.items.length = 1 := by
  obtain ⟨item,mem,rev,_⟩ := (binding.coupled scope).mp affects
  exact (ok.each item mem).solo (.inr rev)

theorem oneRecord (before : State) (binding : Record w c) :
    let after := step before (.commitLanding c)
    after.tips (w.repo,w.branch) = some w.last ∧
    c ∈ after.commits ∧ c.lineage.length = w.items.length ∧
    ∀ x ∈ w.items, x.revision ∈ c.lineage := by
  simp [step,binding.target,binding.tip,revisionOrder binding]
  exact fun x h => ⟨x,h,rfl⟩

theorem checkedOrdinal (ok : Admitted s v w) {f : JournalFrame.Frame Entry}
    (valid : JournalFrame.Valid v f admits) (repo : f.shard = .repo w.repo)
    (e : JournalFrame.Entry Entry) (mem : e ∈ f.entries) (payload : e.payload = .commitLanding c) :
    f.ordinal = w.checked ∧ e.checked = w.checked ∧ admits (.commitLanding c) := by
  obtain ⟨_,same,checked⟩ := valid.checked e mem
  have slot := valid.contiguous.trans ((congrArg v.cursor repo).trans ok.prefixLen.symm)
  exact ⟨slot,same.trans slot,payload ▸ checked⟩

theorem appliedState (ok : Admitted s v w) (mem : c ∈ w.items)
    (fact : StateLedger.Fact) (recorded : fact ∈ s.applied) (repo : fact.repo = w.repo)
    (shared : w.irreversible.shared w.repo fact.env) :
    w.irreversible.image (c.facts.base c.revision) fact.domain fact.key =
      w.irreversible.image c.revision fact.domain fact.key :=
  StateLedger.protectedKey (ok.each c mem).irreversible recorded repo shared

theorem afterReplay (s : State) (fact : StateLedger.Fact) (events : List Entry)
    (ok : Admitted (project (step s (.recordIrreversibleState fact)) events) v w)
    (mem : c ∈ w.items) (repo : fact.repo = w.repo)
    (shared : w.irreversible.shared w.repo fact.env) :
    w.irreversible.image (c.facts.base c.revision) fact.domain fact.key =
      w.irreversible.image c.revision fact.domain fact.key :=
  appliedState ok mem fact (irreversible s fact events) repo shared

#print axioms multi
#print axioms reviewed
#print axioms ancestry
#print axioms noRevokedSponsor
#print axioms tipOnly
#print axioms bothPolicies
#print axioms crossTree
#print axioms decisionSnapshot
#print axioms protectedBudget
#print axioms refuseExhaustion
#print axioms mustResample
#print axioms retryExpired
#print axioms lostPrefix
#print axioms revisionOrder
#print axioms coupledSolo
#print axioms oneRecord
#print axioms checkedOrdinal
#print axioms appliedState
#print axioms afterReplay
end Wvn.Window
