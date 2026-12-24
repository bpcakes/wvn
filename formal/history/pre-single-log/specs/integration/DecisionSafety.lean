import PublicationSafety
import LandingProof
/- Connect the three views at the same serialized decision. A Repository
   and Change projection must originate in the durable publication log.
   Mapping immutable Revision IDs to Trees is shared, including the base.
-/
namespace Wvn.Decision
open Store Graph Land Evidence

variable {P : Type} {edge : Nat → Nat → Prop} {inside : P → Nat → Prop}
variable {s : World Nat P} {db : Publication.DB} {d : Land.Decision} {tip : Nat}

structure AtCut (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (s : World Nat P) (db : Publication.DB) (d : Land.Decision) (tip : Nat) : Prop where
  published : Joint.Run edge inside d.facts.tree s db
  history : Evolog.History d.facts.log
  projection : ∀ r, d.facts.log.known r → ∃ k, (k,r) ∈ db.log
  branch : ∃ k, (k,tip) ∈ db.log
  heads : db.heads d.facts.repo d.facts.change = d.facts.log.head

def Bytes (edge : Nat → Nat → Prop) (inside : P → Nat → Prop)
    (s : World Nat P) (tree : Nat) := ∀ b, Reach edge tree b → ReadableAt inside s b

theorem landing (cut : AtCut edge inside s db d tip) (allowed : Allows d tip) :
    (∀ h, db.heads d.facts.repo d.facts.change h ↔ h = d.final) ∧
    Bytes edge inside s d.ctx.candidate ∧ Bytes edge inside s d.ctx.base ∧
    (∃ start, Approval.Reviewed d.facts start ∧ Reach d.facts.log.parent d.final start ∧
      Bytes edge inside s (d.facts.tree start)) ∧
    Required d.ctx (d.policy tip) d.receipts ∧ Required d.ctx (d.policy d.final) d.receipts := by
  have inv := Joint.joint cut.published
  have readableRev : ∀ r, (∃ k, (k,r) ∈ db.log) → Bytes edge inside s (d.facts.tree r) := by
    rintro r ⟨k,logged⟩ b path
    exact readable inv.history (.inl ⟨_,inv.roots k r logged,path⟩)
  have j := (Land.exact _ _).mp allowed
  obtain ⟨_,_,single,_,_,candidate,base,_⟩ := j.current
  obtain ⟨start,path⟩ := j.review
  obtain ⟨review,_⟩ := Approval.auditSound path
  have parents := Approval.parentHistory (Evolog.allHistories cut.history) single review
  have head := (single d.final).mpr rfl
  have known := ((Evolog.allHistories cut.history).frontier d.final).mp head
  rw [cut.heads, candidate, base]
  exact ⟨single, readableRev _ (cut.projection _ known.1), readableRev _ cut.branch,
    ⟨start,review,parents,readableRev _ (cut.projection _ review.1)⟩,
    j.baseChecks,j.candidateChecks⟩

#print axioms landing
end Wvn.Decision
