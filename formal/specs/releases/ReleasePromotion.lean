import ReleasePublication
import ReleaseHistory

/- PS-WIRE-LOG-06. Compare every verified evidence ID by position. A
   negative transition must cite a signed failure on the released Tree
   for a required check. The explicit logged verdict is still necessary. -/
namespace Wvn.ReleasePromotion
open SequenceWire (Digest)
open WireCbor (Data)
open ReleasePublication (Bundle)
open EvidenceClosure (Reader)
open SignatureBinding (Verify)
open ReceiptCut (Entry)
open ConfiguredCheck (Decision)

structure Verdict where
  verified : Bool
  ids : List Digest

def parse (b : Bundle) : Data → Option Verdict
  | .array [.text repo,.nat 18,.array [.nat 1,.array [.text rel,.nat status,.array ds]]] => do
    guard (b.repo = repo ∧ b.release = rel)
    return ⟨decide (status = 1),← ds.mapM Digest.read⟩
  | _ => none

def verdict (b : Bundle) (raw : ByteArray) : Option Verdict := do
  let value ← RecordCbor.decode raw
  guard (LogSchemas.inspect value = some 18)
  parse b value

structure Context where
  now : Nat
  epoch : Nat
  live : List ReceiptRule.Enrollment
  policy : Digest

abbrev Job := Decision × Entry

def shared (b : Bundle) (ctx : Context) (d : Decision) :=
  decide (d.repo = b.repo ∧ d.policy = ctx.policy ∧ ctx.policy = b.policy ∧ d.snapshot.candidate = b.root ∧
    d.snapshot.repoGen = ctx.epoch ∧ d.snapshot.now = ctx.now ∧ d.snapshot.live = ctx.live)

def passing (r : Reader) (v : Verify) (b : Bundle) (ctx : Context)
    (id' : Digest) (x : Job) :=
  shared b ctx x.1 &&
    (ConfiguredCheck.claims r v x.1 x.2).any fun (s,_) =>
      QualificationEvidence.fromCheck s && decide (s.receipt = id')

def failing (r : Reader) (v : Verify) (b : Bundle) (ctx : Context)
    (id' : Digest) (x : Job) :=
  let d := x.1
  shared b ctx d && decide (x.2.recorded ≤ ctx.now ∧ d.checkId ∈ b.checks) &&
    (PolicyConfiguration.policyAt r b.repo ctx.policy d.checkId).any fun p =>
      (ReceiptRule.configured r.hash p).any fun spec =>
        (NegativeControl.resolve r v ⟨p.key,id',b.root,""⟩ x.2 ctx.live).any fun a =>
          (ScopeMaterial.valid r ⟨b.root,p.key.spec,a.scope,!spec.strict,d.trees⟩).isSome

def check (r : Reader) (v : Verify) (b : Bundle) (ctx : Context)
    (verdict : Verdict) (xs : List Job) :=
  decide (ctx.now < LogBounds.M-100000000 ∧ verdict.ids.length = xs.length ∧ xs.length ≤ 128) &&
  if verdict.verified then
    decide (b.checks = xs.map (fun x => x.1.checkId)) &&
      (verdict.ids.zip xs).all (fun (i,x) => passing r v b ctx i x)
  else
    !xs.isEmpty && (verdict.ids.zip xs).all (fun (i,x) => failing r v b ctx i x)

variable {v : Verify}
theorem onlyPass (ok : check r v b ctx d xs = true) (verified : d.verified = true) :
    b.checks = xs.map (fun x => x.1.checkId) ∧ d.ids.length = b.checks.length ∧
    ∀ p ∈ d.ids.zip xs, passing r v b ctx p.1 p.2 = true := by
  simp only [check,verified,if_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨_,len,_⟩,names,all⟩ := ok
  exact ⟨names,by rw [names,List.length_map,len],all⟩

theorem noneIff (ok : check r v b ctx d xs = true) (verified : d.verified = true) :
    d.ids = [] ↔ b.checks = [] := by
  obtain ⟨_,h,_⟩ := onlyPass ok verified
  simpa using congrArg (· = 0) h

theorem checked (ok : passing r v b ctx i x = true) :
    x.1.snapshot.now = ctx.now ∧ x.1.snapshot.candidate = b.root ∧
    ∃ slot c, ConfiguredCheck.claims r v x.1 x.2 = some (slot,c) ∧ slot.receipt = i := by
  simp only [passing,shared,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨_,_,_,root,_,now,_⟩,⟨slot,c⟩,hit,_,id'⟩ := ok
  exact ⟨now,root,_,_,hit,id'⟩

theorem onlyFailure (ok : check r v b ctx d xs = true) (failed : d.verified = false) :
    0 < d.ids.length ∧ d.ids.length ≤ 128 ∧
    ∀ p ∈ d.ids.zip xs, failing r v b ctx p.1 p.2 = true := by
  simp only [check,failed,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at ok
  obtain ⟨⟨_,len,lim⟩,yes,all⟩ := ok
  refine ⟨?_,by omega,all⟩
  rw [len]
  cases xs <;> simp_all

#print axioms onlyPass
#print axioms noneIff
#print axioms checked
#print axioms onlyFailure

end Wvn.ReleasePromotion
