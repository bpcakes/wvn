import CheckResolution
import DistinctKeys
import BonsaiCommit
import SubmitClosure
import WaiverEvidence
import FrameApproval

/- PS-MUT-LAND-01 and PS-MUT-CHK-01. The resolver supplies the current
   Repository inventory, owner roster and proposed Receipt locations.
   Derive both actual policy check lists, the final candidate tree,
   the evidence whitelist and decision clock from the window and frame.
   Failure to resolve a required duty prevents admission. -/
namespace Wvn.QualifiedLanding
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EvidenceClosure (Reader opened)
open CheckResolution (assess)
open CheckHistory (History)
open ReceiptBytes (Slot Claim)
open LandingGroup (Window)
open PolicyConfiguration (Config lookup)
open ReceiptRule (enrolled)

structure Candidate where
  scope : Digest
  baseScope : Digest
  row : CheckResolution.Row
  qualification : Option CheckResolution.Proof

structure Sources where
  trees : List Digest
  owners : List WaiverEvidence.Owner
  offered : List Candidate

structure Plan where
  branch : LandingGroup.Branch
  clock : Nat
  prior : Option Digest
  current : Digest
  base : Digest
  final : Digest
  evidence : List Digest
  original : List String
  proposed : List String
  waived : List String

def fields : Data → Option (List Digest × Data)
  | .array [_,.nat 17,.array [_,.array [_,_,_,_,_,_,.array ids,_,_,_,vote,_],_,_,_,_,_]] =>
    return (← ids.mapM Digest.read,vote)
  | _ => none

def chosen (cfg : Config) (branch : String) (policy : Digest) : Option Digest → Bool
  | none => decide (FirstLanding.defaults cfg branch = some true)
  | some d => decide (policy = d)

def effective (r : Reader) (trees : TreeSplice.Trees) (branch : String)
    (root policy : Digest) : Option Config := do
  let leaves ← trees.lookup root
  let p ← BonsaiCommit.policy r root.alg leaves leaves
  let cfg ← PolicyConfiguration.read (← opened r policy 13)
  guard (root.alg = policy.alg ∧ PolicyConfiguration.linked cfg = true)
  guard (chosen cfg branch policy p)
  return cfg

def prospective (c : Config) (branch : String) (n : Nat) : Option (List String) := do
  let row ← FirstLanding.resolved c branch
  let .array [_,_,.nat batch,_,_,_,_,_,_,_,_] := row | none
  guard (n ≤ batch)
  return (← PolicyConfiguration.branchChecks row).eraseDups

theorem once (ok : prospective cfg branch n = some xs) :
    ∃ row duties, FirstLanding.resolved cfg branch = some row ∧
      PolicyConfiguration.branchChecks row = some duties ∧ ∀ k, k ∈ xs ↔ k ∈ duties := by
  simp [prospective,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨row,hit,x⟩ := ok
  split at x
  · simp [Option.bind_eq_some_iff] at x
    obtain ⟨_,ys,source,rfl⟩ := x
    exact ⟨_,_,hit,source,fun _ => DistinctKeys.idem⟩
  · contradiction

def duties (c : Config) (branch : String) (n : Nat) : Option (List String) := do
  let .array [_,_,.nat batch,_,_,_,_,_,_,.array ids,_] ← FirstLanding.resolved c branch | none
  guard (n ≤ batch)
  ids.mapM PolicyConfiguration.str

def exceptions (r : Reader) (v : Verify) (cfg dest : Config) (c : WaiverEvidence.Cut) :
    Data → Option (List String)
  | .null => some []
  | x@(.array [.array ids,.array _,.array _,_]) => do
    let _ ← WaiverEvidence.inspect r.hash v cfg dest c x
    ids.mapM PolicyConfiguration.str
  | _ => none

def cut (w : Window) (f : CheckedFrame.Fields) (a : Sources) (first : Digest) : WaiverEvidence.Cut :=
  ⟨f.epoch,f.clock,w.branch.1,w.branch.2,w.prior.map (·.revision),first,w.post.policy,
    w.post.revision,a.owners⟩

def starting (r : Reader) (v : Verify) (trees : TreeSplice.Trees) (w : Window)
    (f : CheckedFrame.Fields) (a : Sources) (vote : Data) :
    Option (Digest × List String × List String) := do
  match w.basis with
  | none =>
    guard (LogSchemas.notPresent vote)
    let empty := Data.array [.nat 1,.flag false,.flag false,.array []]
    let raw ← JournalCbor.encodeAt 32 empty
    return (← MemberInput.identify r.hash w.post.policy.alg 1 raw,[],[])
  | some t =>
    let hdr ← RecordCbor.decode (← opened r t.revision 6)
    let b ← SubmitClosure.rootOf w.branch.1 hdr
    let cfg ← effective r trees w.branch.2 b t.policy
    let checks ← duties cfg w.branch.2 w.rows.length
    let dest ← PolicyConfiguration.read (← opened r w.post.policy 13)
    let waived ← exceptions r v cfg dest (cut w f a t.policy) vote
    return (b,checks,waived)

def plan (r : Reader) (v : Verify) (w : Window) (f : CheckedFrame.Fields) (a : Sources) : Option Plan := do
  let last ← w.rows.getLast?
  guard (last.revision = w.post.revision ∧ last.last = true)
  let trees ← SubmitCatalog.trees r a.trees
  let cfg ← effective r trees w.branch.2 last.root w.post.policy
  let next ← prospective cfg w.branch.2 w.rows.length
  let (ids,vote) ← fields w.raw
  let (old,prev,waived) ← starting r v trees w f a vote
  return ⟨w.branch,f.clock,w.basis.map (·.policy),w.post.policy,old,last.root,ids,prev,next,waived⟩

def context (p : Plan) (a : Sources) (d : Digest) (name : String) (x : Candidate) :
    CheckResolution.Context :=
  ⟨p.branch.1,name,d,p.clock,p.final,x.scope,p.base,x.baseScope,a.trees⟩

def passes (r : Reader) (v : Verify) (h : History) (p : Plan) (a : Sources)
    (d : Digest) (name : String) :=
  a.offered.any fun x =>
    (assess r v h (context p a d name x) x.row x.qualification).any fun (s,c) =>
      decide (s.receipt ∈ p.evidence) && BranchEvidence.accepts r d p.branch.2 c.assurance

def both (r : Reader) (v : Verify) (h : History) (p : Plan) (a : Sources) :=
  p.original.all (fun name => decide (name ∈ p.waived) ||
    p.prior.any (fun d => passes r v h p a d name)) &&
  p.proposed.all (passes r v h p a p.current)

def accept (r : Reader) (v : Verify) (h : History) (w : Window)
    (f : CheckedFrame.Fields) (a : Sources) : Option Plan := do
  guard (f.ordinal = h.length ∧ CheckHistory.current h f.clock = true)
  let p ← plan r v w f a
  guard (both r v h p a)
  return p

variable {v : Verify}

theorem anchor (ok : accept r v h w f a = some p) :
    f.ordinal = h.length ∧ p.clock = f.clock ∧ p.branch = w.branch ∧
    p.current = w.post.policy ∧ p.prior = w.basis.map (·.policy) ∧
    both r v h p a = true ∧
    ∃ last vote trees cfg, w.rows.getLast? = some last ∧ last.revision = w.post.revision ∧
      last.root = p.final ∧ fields w.raw = some (p.evidence,vote) ∧
      SubmitCatalog.trees r a.trees = some trees ∧
      effective r trees w.branch.2 last.root w.post.policy = some cfg ∧
      prospective cfg w.branch.2 w.rows.length = some p.proposed ∧
      starting r v trees w f a vote = some (p.base,p.original,p.waived) := by
  simp [accept,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨time,_⟩,computed,checked⟩ := ok
  simp [plan,guard,Option.bind_eq_some_iff] at computed
  obtain ⟨last,hit,⟨same,_⟩,trees,loaded,cfg,read,_,checks,ids,vote,chosen,
    old,prev,waived,base,rfl⟩ := computed
  exact ⟨time,rfl,rfl,rfl,rfl,checked,last,vote,trees,cfg,hit,same,rfl,chosen,loaded,read,checks,base⟩

theorem witness (yes : passes r v h p a d name = true) :
    ∃ x ∈ a.offered, ∃ s c, s.receipt ∈ p.evidence ∧
      assess r v h (context p a d name x) x.row x.qualification = some (s,c) := by
  simp only [passes,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨x,m,⟨s,c⟩,ok,pair⟩ := yes
  exact ⟨x,m,s,c,pair.1,ok⟩

theorem assurance (yes : passes r v h p a d name = true) :
    ∃ x ∈ a.offered, ∃ s c, s.receipt ∈ p.evidence ∧
      assess r v h (context p a d name x) x.row x.qualification = some (s,c) ∧
      BranchEvidence.accepts r d p.branch.2 c.assurance = true := by
  simp only [passes,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨x,m,⟨s,c⟩,ok,seen,high⟩ := yes
  exact ⟨x,m,s,c,seen,ok,high⟩

theorem candidate (ok : accept r v h w f a = some p) (m : k ∈ p.proposed) :
    passes r v h p a p.current k = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (anchor ok).2.2.2.2.2.1).2 k m

theorem original (ok : accept r v h w f a = some p) (m : k ∈ p.original) (must : k ∉ p.waived) :
    ∃ d, p.prior = some d ∧ passes r v h p a d k = true := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (anchor ok).2.2.2.2.2.1).1 k m
  simpa [must,Option.any_eq_true] using yes

theorem eleven (yes : passes r v h p a d name = true) :
    ∃ x ∈ a.offered, ∃ s c b gs ev rule spec env,
      s.receipt ∈ p.evidence ∧ CheckHistory.counts h p.branch.1 x.scope = some b ∧
      CheckResolution.includeProof r v h x.qualification = some (gs,ev) ∧
      PolicyConfiguration.policyAt r p.branch.1 d name = some rule ∧
      ReceiptRule.configured r.hash rule = some spec ∧
      ReceiptCut.checked r v x.row.entry = some (s,c) ∧ opened r c.env 12 = some env ∧
      let q := CheckResolution.context (context p a d name x) b (enrolled s c :: gs) ev
      ConfiguredCheck.inputs r q rule spec c = true ∧
      ReceiptRule.Eligible r rule (ConfiguredCheck.atCut r v q) spec env s c := by
  obtain ⟨x,m,s,c,seen,ok⟩ := witness yes
  obtain ⟨b,gs,ev,rule,spec,env,gen,support,policy,config,receipt,envId,facts⟩ :=
    CheckResolution.configured ok
  exact ⟨x,m,s,c,b,gs,ev,rule,spec,env,seen,gen,support,policy,config,receipt,envId,facts⟩

theorem differentTree (ok : assess r v h (context p a d name x) x.row x.qualification = some (s,c))
    (different : c.root ≠ p.final) :
    c.strict = true ∧ ∃ proof, x.qualification = some proof ∧ proof.pos.1 < h.length ∧
      CheckHistory.rawAt h proof.pos proof.raw = true := by
  obtain ⟨strict,proof,_,_,_,same,_⟩ := CheckResolution.cross ok different
  rw [same] at ok
  have gates := CheckResolution.cohort ok different
  exact ⟨strict,proof,same,gates.2.1,gates.1⟩

theorem elected (ok : effective r trees branch root d = some cfg) :
    ∃ xs, trees.lookup root = some xs ∧
      ((BonsaiCommit.policy r root.alg xs xs = some none ∧
          FirstLanding.defaults cfg branch = some true) ∨
       BonsaiCommit.policy r root.alg xs xs = some (some d)) := by
  simp [effective,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨leaves,seen,p,policy,_,_,_,_,_,check,rfl⟩ := ok
  refine ⟨_,seen,?_⟩
  cases p <;> simp [chosen] at check <;> simp [check,policy]

theorem waiver (ok : exceptions r v cfg dest c raw = some names) (m : k ∈ names) :
    (∃ base, WaiverEvidence.required cfg c = some base ∧ k ∈ base) ∧
      ∃ votes, WaiverEvidence.inspect r.hash v cfg dest c raw = some votes ∧
      cfg.quorum ≤ votes.length ∧ (votes.map WaiverEvidence.Owner.name).Nodup ∧
      ∀ o ∈ votes, o ∈ c.live ∧ WaiverEvidence.owner cfg o = true ∧
        (WaiverEvidence.humanRequired cfg c = true → o.human = true) := by
  unfold exceptions at ok
  split at ok
  · cases ok; contradiction
  · obtain ⟨vs,read,ids⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨limit,active⟩ := WaiverEvidence.quorum read
    obtain ⟨size,different⟩ := WaiverEvidence.distinct limit
    refine ⟨?_,_,read,size,different,active⟩
    obtain ⟨_,_,source,_,ok,_⟩ := WaiverEvidence.scope read
    rw [ids] at source
    cases source
    exact WaiverEvidence.duties ok m
  · contradiction

-- Reconstruct the history from the same complete verified prefix that
-- supplies approval records. An admission never imports an unrelated cut.
abbrev Resolver := Window → (Reader × Sources)

def history (s : FrameApproval.Context) : Option History := do
  let bs ← s.prefixLog.mapM (fun x => JournalCbor.encodeAt 32 x.data.toEnvelope.wire)
  CheckHistory.read 0 bs

def qualify (f : CheckedFrame.Verified) (h : History) (v : Verify) (hash : EntryMerkle.Hash)
    (resolve : Resolver) (w : Window) :=
  let (r,a) := resolve w
  accept {r with hash} v h w f.fields a

def land (hash : EntryMerkle.Hash) (v : Verify) (s : FrameApproval.Context)
    (pre : WriterAuthority.Pre) (cursor : LogOrder.Cursor) (src : CheckedFrame.Source)
    (win : Option Digest) (resolve : Resolver) : Option (LogOrder.Cursor × LandingGroup.View) := do
  let (f,_) ← WriterAuthority.step hash v pre cursor src
  let h ← history s
  let ws ← (LandingGroup.selected f.data.entries).mapM LandingGroup.unpack
  guard (ws.all (fun w => (qualify f h v hash resolve w).isSome))
  FrameApproval.land hash v s pre cursor src win

variable {hash : EntryMerkle.Hash}

theorem applied (ok : land hash v s pre cursor src win resolve = some (next,tips))
    (won : WriterAuthority.step hash v pre cursor src = some (f,next))
    (member : e ∈ f.data.entries) (slot : LandingGroup.unpack e = some w) :
    win = some f.id ∧ s.policy.current w.branch = w.prior ∧ tips w.branch = some w.post ∧
      ∃ h p, history s = some h ∧ qualify f h v hash resolve w = some p ∧
        p.clock = f.fields.clock ∧ p.current = w.post.policy ∧
        ∀ k ∈ p.proposed, passes {(resolve w).1 with hash} v h p (resolve w).2 p.current k = true := by
  simp [land,won,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨h,cut,ws,selection,all,prior⟩ := ok
  obtain ⟨g,head,winner,_,_,act,_⟩ := FrameApproval.winner prior
  cases Option.some.inj (head.symm.trans won)
  obtain ⟨z,parse,_,before,after⟩ := LandingDecision.every act member (LandingGroup.slot slot).1
  cases Option.some.inj (parse.symm.trans slot)
  have included : e ∈ LandingGroup.selected f.data.entries :=
    List.mem_filter.mpr ⟨member,decide_eq_true (LandingGroup.slot parse).1⟩
  obtain ⟨u,yes,entry⟩ := EvidenceClosure.allInputs selection included
  cases Option.some.inj (entry.symm.trans parse)
  have existsPlan : (qualify f h v hash resolve w).isSome = true := by
    cases q : qualify f h v hash resolve w with
    | none => exact False.elim (all w yes q)
    | some _ => rfl
  obtain ⟨p,admitted⟩ := Option.isSome_iff_exists.mp existsPlan
  have checked : accept {(resolve w).1 with hash} v h w f.fields (resolve w).2 = some p := admitted
  exact ⟨winner,before,after,_,p,cut,admitted,(anchor checked).2.1,
    (anchor checked).2.2.2.1,fun k m => candidate checked m⟩

#print axioms once
#print axioms anchor
#print axioms witness
#print axioms assurance
#print axioms candidate
#print axioms original
#print axioms eleven
#print axioms differentTree
#print axioms elected
#print axioms waiver
#print axioms applied

end Wvn.QualifiedLanding
