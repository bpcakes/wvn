import FrameAssembly
import AuthorityLog
/- §§6.3–6.4 and 7.2. One enrolled Runner with an immutable ledger
   keyed by Repository and (job_key, attempt_id). Signed settlement
   refers to the original dispatch even after a generation change.
   Authentication and the effective launch vector are trusted inputs. -/
namespace Wvn.JobBinding
open Evidence

inductive Peer where
  | legacy | native (enrolled : Bool)

inductive Caller where
  | authority | guest | other
  deriving DecidableEq

inductive JobKind where
  | check | regenerate | buildRelease | deployStep
  deriving DecidableEq

-- The eight origin fields copied by both journal records. The
-- external operation is an additional dispatch field for DeployStep.
structure JobOriginKey where
  repo : Nat
  kind : JobKind
  job : Nat
  attempt : Nat
  runner : Nat
  signer : Nat
  requestHash : Nat
  generation : Nat
  deriving DecidableEq

abbrev Origin := JobOriginKey

-- The authenticated identity represents the encoded tuple. It has no
-- attempt, Runner or local authority generation component.
structure ExternalOp where
  repo : Nat
  deployment : Nat
  stepName : Nat
  release : Nat
  deriving DecidableEq

structure Request where
  kind : JobKind
  pureHermetic : Bool
  duplicateSafe : Option Bool
  project : Nat
  key : Nat × Nat
  requestHash : Nat
  authorityGeneration : Nat
  runner : Nat
  -- Key enrolled to this origin at dispatch, distinct from its Runner ID.
  signer : Nat
  checkId : Nat
  operation : Nat
  target : Nat
  platform : Nat
  protectedRun : Bool
  expectedSource : Nat
  binding : Binding
  external : Option ExternalOp := none

abbrev Jobs := Nat → (Nat × Nat) → Option Request
inductive Answer where
  | denied | conflict | unavailable | created | replay

def localCaller (who : Caller) := who = .authority

open Classical in
noncomputable def submit (jobs : Jobs) (who : Caller) (q : Request) (now deadline : Nat)
    (validated : Prop) : Jobs × Answer :=
  if localCaller who then
    match jobs q.binding.repo q.key with
    | some old => (jobs,if old = q then .replay else .conflict)
    | none => if now < deadline ∧ validated then
        (fun p k => if p = q.binding.repo ∧ k = q.key then some q else jobs p k,.created)
      else (jobs,.unavailable)
  else (jobs,.denied)

def destination (peer : Peer) (origin offer : Request) :=
  peer = .native true ∧ origin = offer

structure Launch where
  argv : List Nat
  expandedEnv : List (Nat × Nat)
  toolchain : Nat
  engine : Nat
  worker : Nat
  guestImage : Nat
  fixtures : List Nat
  secretAudit : List (Nat × Nat)

def settled (q : Request) (record : Launch) (env : Launch → Nat) (r : Receipt) :=
  r.binding = some q.binding ∧ r.project = q.project ∧ r.operation = some q.operation ∧
  r.source = q.expectedSource ∧ r.platform = q.platform ∧ r.protectedRun = q.protectedRun ∧
  r.checkId = q.checkId ∧ r.env = some (env record)

variable {j : Jobs} {who : Caller} {q other : Request} {now expiry : Nat} {checked : Prop}
variable {r : Receipt} {c : Check} {ctx : Context} {record : Launch} {env : Launch → Nat}

inductive Outcome where
  | passed (result : Receipt)
  | failed (exit log : Nat) (clean full : Bool)
  | cancelled (clean : Bool)

structure Settlement where
  kind : JobKind
  repo : Nat
  job : Nat
  attempt : Nat
  generation : Nat
  requestHash : Nat
  signer : Nat
  outcome : Outcome

def boundTo (q : Request) (s : Settlement) :=
  s.repo = q.binding.repo ∧ (s.job,s.attempt) = q.key ∧
  s.generation = q.authorityGeneration ∧ s.requestHash = q.requestHash ∧ s.signer = q.signer ∧ s.kind = q.kind

-- Only a verified outer settlement and an independently eligible inner
-- Receipt can supply a Check result. Failure reports and cancellations
-- do not discharge that obligation.
def usable (signed : Settlement → Prop) (q : Request) (s : Settlement)
    (record : Launch) (env : Launch → Nat) (ctx : Context) (c : Check) (r : Receipt) :=
  signed s ∧ boundTo q s ∧ s.outcome = .passed r ∧ r.signer = s.signer ∧
    settled q record env r ∧ Accepts ctx c r

variable {s : Settlement} {auth : Settlement → Prop}

theorem attemptBound (ok : usable auth q s record env ctx c r) :
    (s.job,s.attempt) = q.key ∧ s.requestHash = q.requestHash ∧
    s.generation = q.authorityGeneration ∧ r.signer = q.signer ∧ r.checkId = q.checkId := by
  obtain ⟨_,⟨_,pair,gen,request,runner,_⟩,_,signer,inner,_⟩ := ok
  exact ⟨pair,request,gen,signer.trans runner,inner.2.2.2.2.2.2.1⟩

theorem wrongSigner (conflict : s.signer ≠ q.signer) :
    ¬ usable auth q s record env ctx c r :=
  fun ok => conflict ok.2.1.2.2.2.2.1

theorem wrongAttempt (conflict : s.attempt ≠ q.key.2) : ¬ usable auth q s record env ctx c r :=
  fun ok => conflict (congrArg Prod.snd (attemptBound ok).1)

theorem failed {exit log : Nat} {clean full : Bool} (h : s.outcome = .failed exit log clean full) :
    ¬ usable auth q s record env ctx c r := by
  rintro ⟨_,_,accepted,_⟩
  rw [h] at accepted
  contradiction

theorem cancelled {clean : Bool} (h : s.outcome = .cancelled clean) :
    ¬ usable auth q s record env ctx c r := by
  rintro ⟨_,_,accepted,_⟩
  rw [h] at accepted
  contradiction

theorem guest (j : Jobs) (q : Request) (now expiry : Nat) (checked : Prop) :
    submit j .guest q now expiry checked = (j,.denied) := by simp [submit,localCaller]

theorem durableHit (ok : localCaller who) (logged : j q.binding.repo q.key = some q) :
    submit j who q now expiry checked = (j,.replay) := by simp [submit,ok,logged]

theorem mismatch (ok : localCaller who) (logged : j q.binding.repo q.key = some other)
    (different : other ≠ q) :
    submit j who q now expiry checked = (j,.conflict) := by simp [submit,ok,logged,different]

theorem generationMismatch (ok : localCaller who) (logged : j q.binding.repo q.key = some other)
    (different : other.binding.taintGen ≠ q.binding.taintGen) :
    submit j who q now expiry checked = (j,.conflict) :=
  mismatch ok logged fun same => different (same ▸ rfl)

theorem expiryIndependent (ok : localCaller who) (missing : j q.binding.repo q.key = none)
    (late : expiry ≤ now) : submit j who q now expiry checked = (j,.unavailable) :=
  by simp [submit,ok,missing,Nat.not_lt_of_ge late]

theorem missingChunk {B : Type} {size index : Nat} {s : FrameAssembly.Staging B}
    (inside : index < size) (gap : s index = none)
    (ok : localCaller who) (missing : j q.binding.repo q.key = none) :
    submit j who q now expiry (FrameAssembly.Full size s ∧ checked) = (j,.unavailable) := by
  simp [submit,ok,missing,FrameAssembly.incomplete index inside gap]

theorem creates (ok : localCaller who) (missing : j q.binding.repo q.key = none)
    (live : now < expiry) (valid : checked) :
    let done := submit j who q now expiry checked
    done.2 = .created ∧ done.1 q.binding.repo q.key = some q ∧
    ∀ p k, p ≠ q.binding.repo ∨ k ≠ q.key → done.1 p k = j p k := by
  simp only [submit,if_pos ok,missing,if_pos (And.intro live valid)]
  exact ⟨trivial,by simp,fun _ _ h => if_neg (by grind)⟩

theorem retained (p : Nat) (k : Nat × Nat) (recorded : j p k = some other) :
    (submit j who q now expiry checked).1 p k = some other := by
  unfold submit
  split
  · split
    · exact recorded
    · rename_i missing
      split
      · simp only
        split
        · rename_i same
          obtain ⟨rfl,rfl⟩ := same
          rw [missing] at recorded
          contradiction
        · exact recorded
      · exact recorded
  · exact recorded

theorem acrossRetries (ps : List Request) (p : Nat) (k : Nat × Nat) (recorded : j p k = some other) :
    (ps.foldl (fun jobs req => (submit jobs who req now expiry checked).1) j) p k = some other := by
  induction ps generalizing j with
  | nil => exact recorded
  | cons q qs ih => exact ih (retained p k recorded)

theorem rejectsLegacy (origin offer : Request) : ¬ destination .legacy origin offer ∧
    ¬ destination (.native false) origin offer := by simp [destination]

theorem sourceBinding {peer : Peer} (sent : destination peer q other)
    (returned : settled other record env r) (approved : Accepts ctx c r) :
    peer = .native true ∧ r.binding = some q.binding ∧ q.binding.repo = ctx.repo ∧
    q.binding.scope = ctx.digest ctx.candidate c.scope ∧
    q.binding.taintGen = ctx.taintGen ctx.repo q.binding.scope ∧
    c.approvedEnvs (env record) ∧ r.settled ≤ ctx.now := by
  have same := sent.2
  subst other
  obtain ⟨repo,scope,gen⟩ := generation approved returned.1
  have time := noFuture approved
  obtain ⟨_,m⟩ := approved
  obtain ⟨fp,eq,ok⟩ := m.env
  have fpEq := Option.some.inj (eq.symm.trans returned.2.2.2.2.2.2.2)
  exact ⟨sent.1,returned.1,repo,scope,gen,fpEq ▸ ok,time⟩

theorem inflightRevert (ops more : List AuthorityLog.Op) (affected : Nat → Prop)
    (returned : settled q record env r) (hit : affected q.binding.scope)
    (admission : q.binding.taintGen = (AuthorityLog.replay ops).scopes
        q.binding.repo q.binding.scope) :
    ¬Accepts (AuthorityLog.current
      (AuthorityLog.replay (ops ++ .retract q.binding.repo affected :: more)) ctx) c r :=
  AuthorityLog.noOldReceipt ops more ctx returned.1 hit (Nat.le_of_eq admission)

theorem kindBound (ok : usable auth q s record env ctx c r) : s.kind = q.kind :=
  ok.2.1.2.2.2.2.2

theorem wrongKind (ok : localCaller who) (logged : j q.binding.repo q.key = some other)
    (different : other.kind ≠ q.kind) : submit j who q now expiry checked = (j,.conflict) :=
  mismatch ok logged fun same => different (same ▸ rfl)

def duplicateAllowed (q : Request) : Bool :=
  q.kind == .check && q.binding.strict && q.pureHermetic && q.duplicateSafe.getD true

theorem onlyPure (q : Request) : duplicateAllowed q = true ↔
    q.kind = .check ∧ q.binding.strict = true ∧ q.pureHermetic = true ∧
      q.duplicateSafe.getD true = true := by
  simp [duplicateAllowed,and_assoc]

theorem defaultCheck (kind : q.kind = .check) (strict : q.binding.strict = true)
    (pureJob : q.pureHermetic = true) (implicit : q.duplicateSafe = none) :
    duplicateAllowed q = true := by simp [duplicateAllowed,kind,strict,pureJob,implicit]

theorem sideEffects (no : q.kind ≠ .check ∨ q.binding.strict = false ∨
    q.pureHermetic = false ∨ q.duplicateSafe = some false) : duplicateAllowed q = false := by
  rcases no with a | b | c | d
  · simp [duplicateAllowed,a]
  · simp [duplicateAllowed,b]
  · simp [duplicateAllowed,c]
  · simp [duplicateAllowed,d]

def origin (q : Request) : Origin :=
  ⟨q.binding.repo,q.kind,q.key.1,q.key.2,q.runner,q.signer,q.requestHash,q.authorityGeneration⟩

def externalBound (q : Request) (op : ExternalOp) :=
  q.kind = .deployStep ∧ q.external = some op ∧ op.repo = q.binding.repo ∧
  q.operation = op.stepName ∧ q.key.1 = op.stepName

theorem originExact (q k : Request) : origin q = origin k ↔
    q.binding.repo = k.binding.repo ∧ q.kind = k.kind ∧ q.key.1 = k.key.1 ∧
    q.key.2 = k.key.2 ∧ q.runner = k.runner ∧ q.signer = k.signer ∧
    q.requestHash = k.requestHash ∧ q.authorityGeneration = k.authorityGeneration := by
  simp [origin]

theorem sameOperation {other : ExternalOp} (h : externalBound q op) (k : externalBound q other) :
    op = other := Option.some.inj (h.2.1.symm.trans k.2.1)

theorem regenerated (kind : q.kind = .regenerate) : duplicateAllowed q = false :=
  sideEffects (.inl (by rw [kind]; decide))

theorem deploymentLogged (h : externalBound q op) : duplicateAllowed q = false :=
  sideEffects (.inl (by rw [h.1]; decide))

#print axioms attemptBound
#print axioms wrongSigner
#print axioms wrongAttempt
#print axioms failed
#print axioms cancelled
#print axioms guest
#print axioms durableHit
#print axioms mismatch
#print axioms generationMismatch
#print axioms expiryIndependent
#print axioms missingChunk
#print axioms creates
#print axioms retained
#print axioms acrossRetries
#print axioms rejectsLegacy
#print axioms sourceBinding
#print axioms inflightRevert
#print axioms kindBound
#print axioms wrongKind
#print axioms onlyPure
#print axioms defaultCheck
#print axioms sideEffects
#print axioms originExact
#print axioms sameOperation
#print axioms regenerated
#print axioms deploymentLogged
end Wvn.JobBinding
