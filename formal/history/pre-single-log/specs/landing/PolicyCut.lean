import VerifiedCut
import ScopeInputs
/- §7.3. Covers proves implication between Receipt predicates. Sign-off
   uses a separate, closed grammar of permitted policy edits below. -/
namespace Wvn.PolicyCut
open Evidence

def tighter (new old : Option Nat) :=
  ∀ bound, old = some bound → ∃ n, new = some n ∧ n ≤ bound

structure Covers (ctx : Context) (old new : Check) : Prop where
  identity : new.id = old.id ∧ new.spec = old.spec
  project : new.project = old.project
  platform : new.platform = old.platform
  variants : ∀ i, new.variants i → old.variants i
  operation : new.operation = old.operation
  recipe : new.recipe = old.recipe
  strict : new.strict = old.strict
  relative : new.diffRelative = old.diffRelative
  scope : new.scope = old.scope
  staging : ctx.staging new ctx.candidate ctx.base = ctx.staging old ctx.candidate ctx.base
  envs : ∀ i, new.approvedEnvs i → old.approvedEnvs i
  age : tighter new.maxAge old.maxAge
  assurance : new.protectedRun = old.protectedRun
  discovery : new.minimum = old.minimum

variable {ctx : Context} {old new : Check} {r : Receipt}

theorem impliesReceipt (h : Covers ctx old new) (allowed : Accepts ctx new r) :
    Accepts ctx old r := by
  obtain ⟨w,m⟩ := allowed
  obtain ⟨sig,⟨enrolled,project⟩,success,⟨protectedRun,platform,variants⟩,⟨op,recipe⟩,
    ⟨binding,repo,strict,spec,taint⟩,scope,full,base,source,⟨fp,env,good⟩,
    ⟨⟨settled,age⟩,signer⟩,⟨checked,count⟩⟩ := m
  rw [h.platform] at enrolled platform
  rw [h.assurance] at enrolled
  rw [h.relative,h.scope] at base
  rw [h.operation] at op
  rw [h.strict] at full
  refine ⟨w,sig,⟨enrolled,project.trans h.project⟩,success,
    ⟨protectedRun.trans h.assurance,platform,h.variants _ variants⟩,⟨op,recipe.trans h.recipe⟩,
    ⟨binding,repo,strict.trans h.strict,spec.trans h.identity.2,taint⟩,?_,full,base,
    source.trans h.staging,⟨fp,env,h.envs _ good⟩,⟨⟨settled,?_⟩,signer⟩,
    ⟨checked.trans h.identity.1,fun n eq => count n (h.discovery.trans eq)⟩⟩
  · rw [← h.scope,scope]
  · intro limit assigned
    obtain ⟨bound,equal,le⟩ := h.age limit assigned
    exact Nat.le_trans (age bound equal) le

structure Policy where
  digest : Nat
  owners : List Nat
  autonomy : Nat
  drivers : Nat
  ready : List Check
  landing : List Check
  advisory : List Check
  definitions : List Check
  -- Canonical identity of every other setting, including other branches,
  -- Sponsor constraints, Regenerator rules, slots, triggers and export.
  other : Nat

def kept (ctx : Context) (a b : List Check) :=
  ∀ c, c ∈ a → ∃ c', c' ∈ b ∧ Covers ctx c c'

-- The decoder supplies canonical lists with unique IDs. An added ID
-- references an existing unchanged definition. Unrelated changes and
-- combinations of edits require explicit sign-off. The digest is derived.
def InsertId (defs before after : List Check) :=
  ∃ c left right, c ∈ defs ∧ (∀ item ∈ before, item.id ≠ c.id) ∧
    before = left ++ right ∧ after = left ++ c :: right

def lower (id age : Nat) (c : Check) : Check :=
  if c.id = id then { c with maxAge := some age } else c

def LowerAge (a b : Policy) :=
  ∃ c ∈ a.definitions, ∃ old age, c.maxAge = some old ∧ age < old ∧
    b.definitions = a.definitions.map (lower c.id age) ∧
    b.ready = a.ready.map (lower c.id age) ∧
    b.landing = a.landing.map (lower c.id age) ∧
    b.advisory = a.advisory.map (lower c.id age)

def Lists (a b : Policy) :=
  (a.definitions = b.definitions ∧
    ((a.ready = b.ready ∧ a.landing = b.landing ∧
      (a.advisory = b.advisory ∨ InsertId a.definitions a.advisory b.advisory)) ∨
     (a.ready = b.ready ∧ InsertId a.definitions a.landing b.landing ∧ a.advisory = b.advisory) ∨
     (InsertId a.definitions a.ready b.ready ∧ a.landing = b.landing ∧ a.advisory = b.advisory))) ∨
  LowerAge a b

def noWeaker (a b : Policy) :=
  a.owners = b.owners ∧ a.autonomy = b.autonomy ∧ a.drivers = b.drivers ∧
  a.other = b.other ∧ Lists a b

theorem preservesChecks {a b : List Check} {rs : List Receipt}
    (proof : kept ctx a b) (success : Required ctx b rs) : Required ctx a rs := by
  intro c needed
  obtain ⟨other,hit,covers⟩ := proof c needed
  obtain ⟨r,present,ok⟩ := success other hit
  exact ⟨r,present,impliesReceipt covers ok⟩

abbrev Signoff := List Nat → Nat → Nat → Nat → Prop
structure Guarded (d : Land.Decision) (tip activeDigest : Nat)
    (base candidate : Policy) (approve : Signoff) : Prop where
  digest : base.digest = activeDigest
  oldRules : d.policy tip = base.landing
  newRules : d.policy d.final = candidate.landing
  owners : noWeaker base candidate ∨
    approve base.owners d.facts.repo d.facts.change d.final
  allowed : Land.Allows d tip

variable {d : Land.Decision} {tip digest : Nat} {a b : Policy} {sign : Signoff}

theorem independent (pass : Guarded d tip digest a b sign) :
    Required d.ctx a.landing d.receipts ∧ Required d.ctx b.landing d.receipts := by
  have checked := (Land.exact _ _).mp pass.allowed
  rw [← pass.oldRules,← pass.newRules]
  exact ⟨checked.baseChecks,checked.candidateChecks⟩

theorem ownerRequired (pass : Guarded d tip digest a b sign) (risk : ¬noWeaker a b) :
    sign a.owners d.facts.repo d.facts.change d.final := pass.owners.resolve_left risk

theorem stalePolicy (different : digest ≠ a.digest) : ¬ Guarded d tip digest a b sign :=
  fun pass => different pass.digest.symm

theorem policyEdit (diff : a.owners ≠ b.owners ∨ a.autonomy ≠ b.autonomy ∨ a.drivers ≠ b.drivers) :
    ¬noWeaker a b := by
  rintro ⟨owner,branch,driver,_⟩
  exact diff.elim (fun h => h owner) (fun h => h.elim (fun x => x branch) (fun x => x driver))

theorem unchanged (a : Policy) : noWeaker a a :=
  ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,.inl ⟨rfl,rfl,.inl rfl⟩⟩⟩

theorem otherEdit (h : a.other ≠ b.other) : ¬noWeaker a b :=
  fun ok => h ok.2.2.2.1

-- The old Check must survive under the same ID and exact environment
-- set even if a different Check was inserted or the age bound changed.
theorem environmentFixed (ok : noWeaker a b) (was : old ∈ a.landing) :
    ∃ c ∈ b.landing, c.id = old.id ∧ c.approvedEnvs = old.approvedEnvs ∧
      c.minimum = old.minimum ∧ c.variants = old.variants := by
  rcases ok.2.2.2.2 with ⟨_,(⟨_,same,_⟩ | ⟨_,added,_⟩ | ⟨_,same,_⟩)⟩ |
    ⟨c,_,_,age,_,_,_,_,mapped,_⟩
  · exact ⟨old,same ▸ was,rfl,rfl,rfl,rfl⟩
  · obtain ⟨fresh,l,r,_,_,before,after⟩ := added
    rw [before,List.mem_append] at was
    rw [after]
    exact ⟨old,List.mem_append.mpr (was.imp_right (List.mem_cons_of_mem fresh)),rfl,rfl,rfl,rfl⟩
  · exact ⟨old,same ▸ was,rfl,rfl,rfl,rfl⟩
  · rw [mapped]
    refine ⟨lower c.id age old,List.mem_map.mpr ⟨_,was,rfl⟩,?_⟩
    unfold lower
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem removal (was : old ∈ a.landing)
    (absent : ∀ check, check ∈ b.landing → check.id ≠ old.id) : ¬noWeaker a b := by
  intro ok
  obtain ⟨item,present,h,_⟩ := environmentFixed ok was
  exact absent _ present h

theorem rotation (was : old ∈ a.landing) {fp : Nat} (valid : old.approvedEnvs fp)
    (gone : ∀ c ∈ b.landing, c.id = old.id → ¬ c.approvedEnvs fp) : ¬noWeaker a b := by
  intro ok
  obtain ⟨item,member,same,env,_⟩ := environmentFixed ok was
  exact gone _ member same (env.symm ▸ valid)

theorem expansion {f : Nat} (added : new.approvedEnvs f) (excluded : ¬old.approvedEnvs f) :
    ¬Covers ctx old new := fun cover => excluded (cover.envs f added)

theorem ageTransition :
    tighter (some 3600000) (some 86400000) ∧ ¬tighter (some 86400000) (some 3600000) ∧
    ¬tighter none (some 3600000) ∧ Timely 7200000 0 (some 86400000) ∧
    ¬Timely 7200000 0 (some 3600000) := by
  simp [tighter,Timely]

#print axioms impliesReceipt
#print axioms preservesChecks
#print axioms independent
#print axioms ownerRequired
#print axioms stalePolicy
#print axioms policyEdit
#print axioms unchanged
#print axioms otherEdit
#print axioms environmentFixed
#print axioms rotation
#print axioms removal
#print axioms expansion
#print axioms ageTransition
end Wvn.PolicyCut
