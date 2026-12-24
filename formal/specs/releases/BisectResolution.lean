import BisectPath
import ConfiguredCheck

/- PS-MUT-REL-01. The resolver supplies the accepted branch slice, the
   policy digest effective at each revision, the config for eval_policy_rev,
   and the complete candidates for each probe at its observation cut.
   C05 owns that policy-to-revision map. C03 owns attempt admission.
   Do not use the report's observations to construct the search inputs. -/
namespace Wvn.BisectResolution
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open SequenceWire (Digest)
open ReceiptCut (Entry)
open ConfiguredCheck (Decision)
open BisectClosure (Point Path bounds)
open WireCbor (Data)

structure Probe where
  enacted : Digest
  decision : Decision
  rows : List Entry

structure Evaluation where
  revision : Digest
  config : Digest

def landed (r : Reader) (repo : String) (i : BisectPath.Item) :=
  ((opened r i.revision 6).bind RecordCbor.decode).any fun
    | .array [_,.text owner,.text change,prev,_,_,tree,intent,.flag tip,_,_,_,_] =>
      decide (owner = repo ∧ change = i.change ∧ Digest.read prev = some i.prior ∧
        Digest.read tree = some i.tree ∧ Digest.read intent = some i.intent ∧ tip = i.tip)
    | _ => false

def revision (r : Reader) (e : Evaluation) (p : Path) (x : Point) (b : Probe) :=
  let d := b.decision
  decide (x.policy = b.enacted ∧ e.revision = p.evalPolicy ∧ e.config = d.policy ∧
    d.repo = p.repo ∧ d.checkId = p.checkId) &&
  ((opened r x.revision 6).bind RecordCbor.decode).any fun
    | .array [_,.text repo,.text change,_,_,_,tree,_,_,_,_,_,_] =>
      decide (repo = p.repo ∧ change = x.change ∧ Digest.read tree = some d.snapshot.candidate)
    | _ => false

def pass (r : Reader) (v : Verify) (d : Decision) (e : Entry) :=
  (ConfiguredCheck.claims r v d e).any fun (s,_) => QualificationEvidence.fromCheck s

def failed (r : Reader) (v : Verify) (d : Decision) (e : Entry) :=
  decide (e.recorded ≤ d.snapshot.now ∧ d.snapshot.now < LogBounds.M-100000000) &&
    (NegativeControl.slot e).any fun s =>
    (PolicyConfiguration.policyAt r d.repo d.policy d.checkId).any fun p =>
    (ReceiptRule.configured r.hash p).any fun spec =>
    (NegativeControl.resolve r v ⟨p.key,s.sid,d.snapshot.candidate,""⟩ e d.snapshot.live).any fun a =>
      decide (a.scope = d.snapshot.scope ∧
        (spec.relative = true → a.base = some d.snapshot.base)) &&
      (ScopeMaterial.valid r ⟨d.snapshot.candidate,p.key.spec,a.scope,!spec.strict,d.trees⟩).isSome

def observed (r : Reader) (v : Verify) (b : Probe) :=
  BisectClosure.observe (b.rows.any (pass r v b.decision)) (b.rows.any (failed r v b.decision))

variable {r : Reader} {v : Verify}

theorem succeeded (h : observed r v b = some true) :
    ∃ e ∈ b.rows, ∃ s c, ConfiguredCheck.claims r v b.decision e = some (s,c) ∧
      QualificationEvidence.fromCheck s = true := by
  simp [observed,BisectClosure.observe,pass,Option.any_eq_true] at h
  obtain ⟨e,mem,s,⟨c,hit⟩,ok⟩ := h
  exact ⟨e,mem,s,c,hit,ok⟩

theorem rejected (h : observed r v b = some false) :
    (∀ e ∈ b.rows, pass r v b.decision e = false) ∧
    ∃ e ∈ b.rows, failed r v b.decision e = true := by
  unfold observed BisectClosure.observe at h
  split at h
  · contradiction
  · rename_i no
    split at h
    · rename_i yes
      exact ⟨by simpa using no,List.any_eq_true.mp yes⟩
    contradiction

theorem failureProof (h : failed r v d e = true) :
    ∃ s p a, NegativeControl.slot e = some s ∧
      PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      NegativeControl.resolve r v ⟨p.key,s.sid,d.snapshot.candidate,""⟩ e d.snapshot.live = some a ∧
      a.scope = d.snapshot.scope := by
  simp only [failed,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,s,slot,p,cfg,_,_,a,verified,⟨scope,_⟩,_⟩ := h
  exact ⟨s,p,a,slot,cfg,verified,scope⟩

def aligned (r : Reader) (v : Verify) (e : Evaluation) (p : Path) :
    List Point → List Probe → Bool
  | [],[] => true
  | x::xs,b::bs => revision r e p x b && decide (observed r v b = x.result) &&
    aligned r v e p xs bs
  | _,_ => false

theorem atIndex {i : Nat} (h : aligned r v e p xs bs = true) (lookup : xs[i]? = some x) :
    ∃ b, bs[i]? = some b ∧ revision r e p x b = true ∧ observed r v b = x.result := by
  induction xs generalizing i bs with
  | nil => simp at lookup
  | cons a xs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero => simp at lookup; subst a; exact ⟨b,rfl,h.1⟩
      | succ i => simpa using ih (bs := bs) (i := i) h.2 lookup

def check (r : Reader) (v : Verify) (e : Evaluation) (p : Path) (base : Digest)
    (slots : List Data) (bs : List Probe) (session report : ByteArray) : Option Bool := do
  let items ← BisectPath.extract p base slots
  guard (items.all (landed r p.repo))
  guard (aligned r v e p p.points bs)
  BisectWire.assess p session report

theorem validated (h : check r v e p base slots bs session report = some action) :
    (∃ items, BisectPath.extract p base slots = some items ∧
        ∀ x ∈ items, landed r p.repo x = true) ∧
    aligned r v e p p.points bs = true ∧ BisectWire.assess p session report = some action := by
  simp [check,guard,Option.bind_eq_some_iff] at h
  obtain ⟨items,hit,admit,all,valid⟩ := h
  exact ⟨⟨items,hit,admit⟩,all,valid⟩

theorem exact (h : check r v e p base slots bs session report = some action) :
    action = true ↔ (bounds p).1 + 1 = (bounds p).2 ∧
      ∀ x ∈ p.points, ∀ y ∈ p.points, x.policy = y.policy :=
  BisectWire.authorized (validated h).2.2

theorem determinate (h : check r v e p base slots bs session report = some true) :
    ∃ a b, bs[(bounds p).1]? = some a ∧ bs[(bounds p).1+1]? = some b ∧
      observed r v a = some true ∧ observed r v b = some false := by
  obtain ⟨_,align,ok⟩ := validated h
  obtain ⟨_,_,left,right,passD,failD,_⟩ := BisectWire.automatic ok
  obtain ⟨a,get,_,p1⟩ := atIndex align left
  obtain ⟨b,next,_,p2⟩ := atIndex align right
  exact ⟨a,b,get,next,p1.trans passD,p2.trans failD⟩

#print axioms succeeded
#print axioms rejected
#print axioms failureProof
#print axioms atIndex
#print axioms validated
#print axioms exact
#print axioms determinate

end Wvn.BisectResolution
