/-
§§6.1–6.3, 7.3. IDs stand for exact identities established by trusted
decoders. Signatures, enrollment, execution results, canonical scope and
sibling projection computations are external relations. No cryptographic primitive is
modeled. Evaluate both policies against one immutable decision context.
-/
namespace Wvn.Evidence

structure Binding where
  repo : Nat
  strict : Bool
  spec : Nat
  scope : Nat
  root : Nat
  baseScope : Option Nat
  taintGen : Nat

-- Normalized verified row. The launch operation, recipe and source
-- projection are derived relational facts, not extra wire fields.
structure Receipt where
  signer : Nat
  project : Nat
  protectedRun : Bool
  platform : Nat
  variant : Nat
  operation : Option Nat
  recipe : Nat
  binding : Option Binding
  source : Nat
  env : Option Nat
  settled : Nat
  checkId : Nat
  discovered : Nat

structure Check where
  id : Nat
  project : Nat
  platform : Nat
  variants : Nat → Prop
  operation : Nat
  recipe : Nat
  strict : Bool
  spec : Nat
  diffRelative : Bool
  scope : Nat
  approvedEnvs : Nat → Prop
  maxAge : Option Nat
  protectedRun : Bool
  minimum : Option Nat

structure Context where
  repo : Nat
  candidate : Nat
  base : Nat
  now : Nat
  verified : Receipt → Prop
  enrolled : Nat → Nat → Bool → Nat → Prop
  successful : Receipt → Prop
  digest : Nat → Nat → Nat
  staging : Check → Nat → Nat → Nat
  taintGen : Nat → Nat → Nat
  taintedSigner : Nat → Nat → Prop

def OriginalAge (now settled : Nat) : Option Nat → Prop
  | none => True
  | some max => settled ≤ now ∧ now - settled ≤ max

def Timely (now settled : Nat) (age : Option Nat) :=
  settled ≤ now ∧ ∀ max, age = some max → now - settled ≤ max

theorem futureInOriginal : OriginalAge 1 2 none ∧ ¬Timely 1 2 none :=
  ⟨True.intro, fun h => (by decide : ¬2 ≤ 1) h.1⟩

theorem ageAgreement {now settled : Nat} (past : settled ≤ now) (age : Option Nat) :
    OriginalAge now settled age ↔ Timely now settled age := by
  cases age <;> simp [OriginalAge, Timely, past]

-- The abstract execution context carries verified launch facts. The final
-- cross-Tree qualification check is in QualifiedLanding.selected. Future times
-- are rejected independently of the optional maximum. Generation is part
-- of the verified binding. Signer revocation is independent of scope.
structure Matches (ctx : Context) (c : Check) (r : Receipt) (w : Binding) : Prop where
  signed : ctx.verified r
  signer : ctx.enrolled ctx.repo c.platform c.protectedRun r.signer ∧ r.project = c.project
  execution : ctx.successful r
  platform : r.protectedRun = c.protectedRun ∧ r.platform = c.platform ∧ c.variants r.variant
  recipe : r.operation = some c.operation ∧ r.recipe = c.recipe
  bound : r.binding = some w ∧ w.repo = ctx.repo ∧ w.strict = c.strict ∧ w.spec = c.spec ∧
          w.taintGen = ctx.taintGen ctx.repo w.scope
  scope : w.scope = ctx.digest ctx.candidate c.scope
  full : c.strict = false → w.root = ctx.candidate
  base : w.baseScope = if c.diffRelative then some (ctx.digest ctx.base c.scope) else none
  source : r.source = ctx.staging c ctx.candidate ctx.base
  env : ∃ f, r.env = some f ∧ c.approvedEnvs f
  timely : Timely ctx.now r.settled c.maxAge ∧
    ¬ ctx.taintedSigner ctx.repo r.signer
  native : r.checkId = c.id ∧ ∀ n, c.minimum = some n → n ≤ r.discovered

def Accepts (ctx : Context) (c : Check) (r : Receipt) := ∃ w, Matches ctx c r w

def Required (ctx : Context) (policy : List Check) (rs : List Receipt) :=
  ∀ c, c ∈ policy → ∃ r, r ∈ rs ∧ Accepts ctx c r

open Classical in
noncomputable def evaluate (ctx : Context) (base candidate : List Check) (rs : List Receipt) :=
  (base ++ candidate).all fun c => rs.any fun r => decide (Accepts ctx c r)

theorem exactDecision (ctx : Context) (base candidate : List Check) (rs : List Receipt) :
    evaluate ctx base candidate rs = true ↔ Required ctx base rs ∧ Required ctx candidate rs := by
  simp only [evaluate, List.all_append, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Required]

variable {ctx : Context} {c : Check} {r : Receipt} {w : Binding}

theorem changedBase {other : Context} (a : Matches ctx c r w) (diff : c.diffRelative = true)
    (changed : ctx.digest ctx.base c.scope ≠ other.digest other.base c.scope) :
    ¬ Accepts other c r := by
  rintro ⟨w', b⟩
  have eq := Option.some.inj (a.bound.1.symm.trans b.bound.1)
  subst w'
  have compare := a.base.symm.trans b.base
  simp [diff, changed] at compare

theorem wholeTree {other : Context} (a : Matches ctx c r w) (full : c.strict = false)
    (changed : ctx.candidate ≠ other.candidate) : ¬ Accepts other c r := by
  rintro ⟨w', b⟩
  have eq := Option.some.inj (a.bound.1.symm.trans b.bound.1)
  subst w'
  exact changed ((a.full full).symm.trans (b.full full))

theorem freshness {max : Nat} (a : Matches ctx c r w) (limit : c.maxAge = some max) :
    r.settled ≤ ctx.now ∧ ctx.now - r.settled ≤ max :=
  ⟨a.timely.1.1, a.timely.1.2 max limit⟩

theorem taintBlocks (bad : ctx.taintedSigner ctx.repo r.signer) :
    ¬ Accepts ctx c r := fun ⟨_,m⟩ => m.timely.2 bad

theorem noFuture (admitted : Accepts ctx c r) : r.settled ≤ ctx.now :=
  let ⟨_,m⟩ := admitted
  m.timely.1.1

theorem generation (admitted : Accepts ctx c r) (binding : r.binding = some w) :
    w.repo = ctx.repo ∧ w.scope = ctx.digest ctx.candidate c.scope ∧
    w.taintGen = ctx.taintGen ctx.repo w.scope := by
  obtain ⟨v,m⟩ := admitted
  have same := Option.some.inj (m.bound.1.symm.trans binding)
  subst v
  exact ⟨m.bound.2.1,m.scope,m.bound.2.2.2.2⟩

theorem discovery (pass : Accepts ctx c r) {n : Nat} (configured : c.minimum = some n) :
    n ≤ r.discovered := by
  obtain ⟨_,m⟩ := pass
  exact m.native.2 _ configured

theorem wrongCheck (wrong : r.checkId ≠ c.id) : ¬Accepts ctx c r :=
  fun ⟨_,m⟩ => wrong m.native.1

theorem tierBound (accepted : Accepts ctx c r) :
    r.protectedRun = c.protectedRun ∧ ctx.enrolled ctx.repo c.platform c.protectedRun r.signer := by
  obtain ⟨_,m⟩ := accepted
  exact ⟨m.platform.1,m.signer.1⟩

#print axioms futureInOriginal
#print axioms ageAgreement
#print axioms exactDecision
#print axioms changedBase
#print axioms wholeTree
#print axioms freshness
#print axioms taintBlocks
#print axioms noFuture
#print axioms generation
#print axioms discovery
#print axioms wrongCheck
#print axioms tierBound

end Wvn.Evidence
