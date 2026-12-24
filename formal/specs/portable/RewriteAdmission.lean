import InventoryPlan
import InventoryBounds
import RedactionAuthority

/- PS-MUT-GC-01. The supplier must make this decision before reserving
   transfer work. Command sizes are cmd_cbor lengths, excluding the
   signature. Frame costs include all signatures and repeated payloads.
   Preflight is run again on a different pre-frame state. -/
namespace Wvn.RewriteAdmission
open ProjectionBudget (allFit Cell)
open MetaBudget (Costs)

inductive Rewrite where
  | redact (targets : Nat) (commands : List Nat)
  | consolidate

structure Offer where
  kind : Rewrite
  replacements : Nat
  retirements : Nat
  fixed : Nat
  digestWidth : Nat
  entrySize : Nat
  repository : String

def legal (p : Offer) := match p.kind with
  | .redact targets commands =>
    decide (0 < targets ∧ targets ≤ 256 ∧
      0 < p.replacements ∧ p.replacements ≤ 64 ∧
      0 < p.retirements ∧ p.retirements ≤ 256 ∧
      0 < commands.length ∧ commands.length ≤ 64 ∧
      ∀ n ∈ commands, 0 < n ∧ n ≤ 262144)
  | .consolidate => decide (p.replacements ≤ 128 ∧ p.retirements ≤ 256)

-- ConsolidatePacks can appear with siblings. RedactContent is singleton.
def cells (p : Offer) (others : List Cell) :=
  Cell.mk (some p.repository) p.entrySize :: others

def ready (p : Offer) (others : List Cell) (repos : List String)
    (plan : Option String → List Costs) :=
  legal p && decide (p.repository ∈ repos ∧ others.length < 64 ∧
    (p.digestWidth = 32 ∨ p.digestWidth = 48 ∨ p.digestWidth = 64)) &&
    (match p.kind with | .redact _ _ => others.isEmpty | .consolidate => true) &&
    allFit p.fixed p.digestWidth (cells p others) && InventoryPlan.allScopes repos plan

theorem beforeUpload (h : ready p rest repos plan = true) :
    legal p = true ∧ p.repository ∈ repos ∧
    (∀ q, ProjectionBudget.size p.fixed p.digestWidth (cells p rest) q ≤ 16777216) ∧
    InventoryPlan.accepted (plan none) = true ∧
    ∀ r ∈ repos, InventoryPlan.accepted (plan (some r)) = true := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2.1,ProjectionBudget.complete.mp h.1.2,
    InventoryPlan.required.mp h.2⟩

theorem command (h : ready p rest repos plan = true) (red : p.kind = .redact t cs) :
    rest = [] ∧ WireCapacity.upper t p.replacements p.retirements ≤ 162992 ∧
    ∀ n ∈ cs, 0 < n ∧ n ≤ 262144 := by
  have x := (beforeUpload h).1
  simp only [legal,red,decide_eq_true_eq] at x
  simp only [ready,Bool.and_eq_true,red,List.isEmpty_iff] at h
  exact ⟨h.1.1.2,WireCapacity.commandBound x.2.1 x.2.2.2.1 x.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2⟩

theorem insufficient (bad : InventoryPlan.accepted (plan (some r)) = false) (known : r ∈ repos) :
    ready p others repos plan = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have := (beforeUpload ok).2.2.2.2 r known
  simp [bad] at this

#print axioms beforeUpload
#print axioms command
#print axioms insufficient

end Wvn.RewriteAdmission
