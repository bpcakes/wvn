import Release
/- PS-MUT-REL-01. A check name links a job to a track but does
   not identify the candidate. Keep both tests observable. A failed
   settlement for a different Tree can have exactly the same CheckId. -/
namespace Wvn.FailureOrigin
open EvidenceClosure (Reader)
open SignatureBinding (Verify)
open ReleasePublication (Bundle)
open ReleasePromotion (Job Context)
open NegativeControl (Report Target)
open ReceiptRule (Policy)
open SequenceWire (Digest)

def byName (b : Bundle) (repo name : String) := decide (repo = b.repo ∧ name ∈ b.checks)

def byInput (b : Bundle) (k : ReceiptRule.Identity) (a : Report) :=
  byName b k.repo k.checkId && decide (a.root = b.root ∧ a.spec = k.spec)

theorem incomplete (member : byName b key.repo key.checkId = true)
    (diff : a.root ≠ b.root ∨ a.spec ≠ key.spec) :
    byName b key.repo key.checkId = true ∧ byInput b key a = false := by
  refine ⟨member,?_⟩
  simp only [byInput,member,Bool.true_and,decide_eq_false_iff_not]
  exact fun eq => diff.elim (fun h => h eq.1) (fun h => h eq.2)

variable {v : Verify}

theorem failure (ok : ReleasePromotion.failing r v b c sid x = true) :
    x.1.repo = b.repo ∧ x.1.checkId ∈ b.checks ∧
    ∃ p a slot, PolicyConfiguration.policyAt r b.repo b.policy x.1.checkId = some p ∧
      NegativeControl.slot x.2 = some slot ∧
      NegativeControl.resolve r v ⟨p.key,sid,b.root,""⟩ x.2 c.live = some a ∧
      slot.sid = sid ∧ a.root = b.root ∧ a.spec = p.key.spec := by
  simp only [ReleasePromotion.failing,ReleasePromotion.shared,Bool.and_eq_true,decide_eq_true_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨repo,_,policy,_⟩,_,id'⟩,p,declared,_,_,report,checked,_⟩ := ok
  obtain ⟨s,_,_,_,slot,_,_,_,_,_,_,_,bound,_⟩ := NegativeControl.authenticated checked
  obtain ⟨_,_,settled,tree,spec,_⟩ := NegativeControl.compatible bound
  rw [policy] at declared
  exact ⟨repo,id',p,report,s,declared,slot,checked,settled.symm,tree.symm,spec.symm⟩

theorem guarded (ok : Release.decideAt r v b n time f = some d) (fail : d.verified = false)
    (m : (sid,x) ∈ d.ids.zip f.jobs) :
    ∃ p a, PolicyConfiguration.policyAt r b.repo b.policy x.1.checkId = some p ∧
      NegativeControl.resolve r v ⟨p.key,sid,b.root,""⟩ x.2 f.context.live = some a ∧
      a.root = b.root ∧ a.spec = p.key.spec := by
  have valid := (Release.decided ok).2.2.2.2
  obtain ⟨_,_,p,a,_,declared,_,verified,_,tree,spec⟩ := failure
    ((ReleasePromotion.onlyFailure valid fail).2.2 _ m)
  exact ⟨p,a,declared,verified,tree,spec⟩

#print axioms incomplete
#print axioms failure
#print axioms guarded

end Wvn.FailureOrigin
