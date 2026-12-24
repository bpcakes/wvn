import UpstreamCommit
import LandingGroup
import CheckResolution
import BranchEvidence

/- PS-MUT-LAND-01 and PS-MUT-CHK-01. In a full view a Required
   consumer needs one signed Passed row for each named Check. Its
   Tree and policy come from the co-landing or the last committed
   downstream tip. The upstream commitment covers the final item. -/
namespace Wvn.ConsumerCheck
open CheckHistory (History Block counts current)
open CheckResolution (Context Row authorized)
open LandingGroup (Branch Window)
open ReceiptBytes (Claim Slot Upstream)
open ReceiptRule (enrolled configured factorsFor EligibleFor)
open SequenceWire (Digest)
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)

structure Need where
  downstream : Branch
  checkId : String
  receipt : Digest
  source : UpstreamCommit.Opening

def lastTip (h : History) (b : Branch) : Option (Digest × Digest) := do
  let ws ← (LandingGroup.selected (h.flatMap Block.slots)).mapM LandingGroup.unpack
  let w ← (ws.filter fun w => decide (w.branch = b)).getLast?
  let tip ← w.rows.getLast?
  return (tip.root,w.post.policy)

def endpoint (h : History) (ws : List Window) (b : Branch) : Option (Digest × Digest) := do
  match ws.filter (fun w => decide (w.branch = b)) with
  | [] => lastTip h b
  | [w] => return ((← w.rows.getLast?).root,w.post.policy)
  | _ => none

theorem standalone : endpoint h [] b = lastTip h b := rfl

theorem sibling {ws : List Window} (one : ws.filter (fun w : Window => decide (w.branch = b)) = [item])
    (accepted : endpoint h ws b = some (root,policy)) :
    item.branch = b ∧ ∃ x, item.rows.getLast? = some x ∧ root = x.root ∧ policy = item.post.policy := by
  have present : item ∈ ws.filter (fun w => decide (w.branch = b)) := by simp [one]
  simp [endpoint,one,Option.bind_eq_some_iff] at accepted
  obtain ⟨_,m,rfl,rfl⟩ := accepted
  exact ⟨of_decide_eq_true (List.mem_filter.mp present).2,_,m,rfl,rfl⟩

def matchRow (commit : Digest) (q : Need) (d : Context) (s : Slot) (c : Claim) :=
  decide (d.repo = q.downstream.1 ∧ d.checkId = q.checkId ∧
    s.repo = d.repo ∧ s.receipt = q.receipt ∧ c.repo = d.repo ∧
    c.checkId = q.checkId ∧ c.upstream = some commit ∧ c.root = d.candidate)

def verifyAt (r : Reader) (v : Verify) (h : History)
    (q : Need) (d : Context) (x : Row) (ws : List Window := []) : Option (Slot × Claim) := do
  let commit ← UpstreamCommit.calculate r.hash h q.downstream.1 q.source
  guard (current h d.now ∧ endpoint h ws q.downstream = some (d.candidate,d.policy))
  let (s,c) ← ReceiptCut.checked r v x.entry
  guard (QualificationEvidence.fromCheck s && matchRow commit q d s c && authorized h h.length x (enrolled s c))
  let b ← counts h d.repo d.scope
  let cut := CheckResolution.context d b [enrolled s c] none
  let p ← PolicyConfiguration.policyAt r d.repo d.policy d.checkId
  let spec ← configured r.hash p
  let env ← opened r c.env 12
  guard (BranchEvidence.accepts r d.policy q.downstream.2 c.assurance)
  guard (x.entry.recorded ≤ d.now ∧ d.now < LogBounds.M)
  guard (ConfiguredCheck.inputs r cut p spec c)
  guard ((factorsFor (some commit) r p cut.snapshot spec env s c).all id)
  return (s,c)

variable {v : Verify}

theorem exactTip (ok : lastTip h b = some (tree,policy)) :
    ∃ ws w x, (LandingGroup.selected (h.flatMap Block.slots)).mapM LandingGroup.unpack = some ws ∧
      (ws.filter fun w => decide (w.branch = b)).getLast? = some w ∧
      w.rows.getLast? = some x ∧ tree = x.root ∧ policy = w.post.policy := by
  simp [lastTip,Option.bind_eq_some_iff] at ok
  obtain ⟨_,all,_,last,_,row,rfl,rfl⟩ := ok
  exact ⟨_,_,_,all,by simpa using last,row,rfl,rfl⟩

theorem sameRow (ok : verifyAt r v h q d x ws = some (s,c)) :
    ∃ commit, UpstreamCommit.calculate r.hash h q.downstream.1 q.source = some commit ∧
    endpoint h ws q.downstream = some (d.candidate,d.policy) ∧
    ReceiptCut.checked r v x.entry = some (s,c) ∧ matchRow commit q d s c = true ∧
    authorized h h.length x (enrolled s c) = true ∧
    ∃ b p spec env, counts h d.repo d.scope = some b ∧
      PolicyConfiguration.policyAt r d.repo d.policy d.checkId = some p ∧
      configured r.hash p = some spec ∧ opened r c.env 12 = some env ∧
      let g := CheckResolution.context d b [enrolled s c] none
      ConfiguredCheck.inputs r g p spec c = true ∧
      EligibleFor (some commit) r p g.snapshot spec env s c := by
  simp only [← ReceiptRule.boundEleven]
  simp [verifyAt,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,input,⟨_,tip⟩,_,_,proof,⟨_,matchR,live⟩,_,gen,_,policy,_,spec,_,env,_,_,material,yes,rfl,rfl⟩ := ok
  exact ⟨_,input,tip,proof,matchR,live,_,_,_,_,gen,policy,spec,env,material,by simpa using yes⟩

theorem minimum (ok : verifyAt r v h q d x ws = some (s,c)) :
    BranchEvidence.accepts r d.policy q.downstream.2 c.assurance = true := by
  simp [verifyAt,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,assured,_,_,_,rfl,rfl⟩ := ok
  exact assured

theorem bothEndpoints (ok : verifyAt r v h q d x ws = some (s,c)) :
    s.receipt = q.receipt ∧ c.repo = q.downstream.1 ∧ c.checkId = q.checkId ∧
    (∃ commit, UpstreamCommit.calculate r.hash h q.downstream.1 q.source = some commit ∧ c.upstream = some commit) ∧
    endpoint h ws q.downstream = some (c.root,d.policy) := by
  obtain ⟨_,input,tip,_,binds,_⟩ := sameRow ok
  obtain ⟨rfl',_,_,rid,repo,check,up,tree⟩ := of_decide_eq_true binds
  exact ⟨rid,repo.trans rfl',check,⟨_,input,up⟩,tree.symm ▸ tip⟩

theorem ordinary (notBound : c.upstream = none) :
    verifyAt r v h q d x ws ≠ some (s,c) := by
  intro valid
  obtain ⟨_,_,required⟩ := (bothEndpoints valid).2.2.2.1
  rw [notBound] at required
  contradiction

#print axioms standalone
#print axioms sibling
#print axioms exactTip
#print axioms sameRow
#print axioms minimum
#print axioms bothEndpoints
#print axioms ordinary

end Wvn.ConsumerCheck
