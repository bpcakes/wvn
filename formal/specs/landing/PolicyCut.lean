import Evidence
/- PS-MUT-LAND-01. Coverage implies the corresponding Receipt
   duty. PolicyDecision checks the separate grammar for owner consent. -/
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

def kept (ctx : Context) (a b : List Check) :=
  ∀ c, c ∈ a → ∃ c', c' ∈ b ∧ Covers ctx c c'

theorem preservesChecks {a b : List Check} {rs : List Receipt}
    (proof : kept ctx a b) (success : Required ctx b rs) : Required ctx a rs := by
  intro c needed
  obtain ⟨other,hit,covers⟩ := proof c needed
  obtain ⟨r,present,ok⟩ := success other hit
  exact ⟨r,present,impliesReceipt covers ok⟩

#print axioms impliesReceipt
#print axioms preservesChecks

end Wvn.PolicyCut
