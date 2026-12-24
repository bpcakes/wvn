/- §§7.1, 8, 9.2. A key ever seen on main or applied to a shared
   Environment is immutable at Landing. This criterion is deliberately
   different from the per-Environment binary rollback decision. -/
namespace Wvn.StateLedger

inductive Domain where
  | dbMigration | publicContract | mobileSchema | packageVersion
  deriving DecidableEq

structure Fact where
  repo : Nat
  env : Nat
  domain : Domain
  key : Nat
  digest : Nat
  -- The origin ordinal and compatibility classification are additional
  -- authenticated facts needed for an interval-based rollback decision.
  ordinal : Nat
  expandOnly : Bool
  deriving DecidableEq

abbrev Image := Domain → Nat → Option Nat

structure Policy where
  everMain : Nat → Domain → Nat → Prop
  shared : Nat → Nat → Prop
  image : Nat → Image
  reviewed : Nat → Nat → Nat → Nat → Domain → Nat → Option Nat → Option Nat → Prop

def Fixed (p : Policy) (history : List Fact) (repo : Nat) (d : Domain) (k : Nat) :=
  p.everMain repo d k ∨ ∃ f ∈ history,
    f.repo = repo ∧ f.domain = d ∧ f.key = k ∧ p.shared repo f.env

-- Re-numbering is represented by removal from the old key and insertion
-- at a new key. The before/after images include the absence of a value.
def Compatible (p : Policy) (history : List Fact) (repo change base rev : Nat) :=
  ∀ d k, p.image base d k ≠ p.image rev d k →
    ¬ Fixed p history repo d k ∧
    p.reviewed repo change base rev d k (p.image base d k) (p.image rev d k)

theorem main (ok : Compatible p history repo change base rev) (seen : p.everMain repo d k) :
    p.image base d k = p.image rev d k :=
  Classical.byContradiction fun diff => (ok _ _ diff).1 (.inl seen)

theorem protectedKey (ok : Compatible p history repo change base rev)
    (present : f ∈ history) (same : f.repo = repo) (shared : p.shared repo f.env) :
    p.image base f.domain f.key = p.image rev f.domain f.key :=
  Classical.byContradiction fun diff =>
    (ok _ _ diff).1 (.inr ⟨f,present,same,rfl,rfl,shared⟩)

theorem noRemoval (ok : Compatible p history repo change base rev)
    (present : f ∈ history) (same : f.repo = repo) (shared : p.shared repo f.env)
    (old : p.image base f.domain f.key = some value) :
    p.image rev f.domain f.key = some value :=
  (protectedKey ok present same shared).symm.trans old

theorem deltaApproval (ok : Compatible p history repo change base rev)
    (edit : p.image base d k ≠ p.image rev d k) :
    p.reviewed repo change base rev d k (p.image base d k) (p.image rev d k) :=
  (ok d k edit).2

theorem retained (prior : Fixed p history repo d k) (more : List Fact) :
    Fixed p (more ++ history) repo d k := by
  rcases prior with main | ⟨f,old,details⟩
  · exact .inl main
  · exact .inr ⟨f,List.mem_append_right _ old,details⟩

theorem unmodified (p : Policy) (history : List Fact) (repo change base rev : Nat)
    (same : p.image base = p.image rev) :
    Compatible p history repo change base rev := by
  intro d k different
  exact False.elim (different (by rw [same]))

#print axioms main
#print axioms protectedKey
#print axioms noRemoval
#print axioms deltaApproval
#print axioms retained
#print axioms unmodified
end Wvn.StateLedger
