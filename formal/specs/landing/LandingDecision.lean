import LandingGroup
import LandingCut
import LoggedRequest

/- PS-MUT-00, PS-MUT-LAND-01. At the winning ordinal, the claimed
   writer, the authorization cut, the window and both policy decisions
   must describe the very same frame. The resolvers are the verified
   pre-frame facts from the authorization and policy checks. -/
namespace Wvn.LandingDecision
open LandingGroup
open CheckedFrame (Verified Source)
open SignatureBinding (Verify)
open SequenceWire (Digest)
open WireCbor (Data)

-- The earlier decision algebra names decoded objects by distinct
-- natural numbers. The wire-side overlay compares the full Digests.
structure Index where
  id : Digest → Nat
  name : String → Nat
  emptyTree : Nat
  bootstrap : Nat
  ids : ∀ a b, id a = id b → a = b
  names : ∀ a b, name a = name b → a = b

def itemOf (i : Index) (x : Row) : BranchCommit.Item :=
  ⟨i.id x.revision,x.base.map i.id,i.id x.root,x.last⟩

def window (i : Index) (w : Window) (last : Row) : BranchCommit.Window :=
  ⟨(i.name w.branch.1,i.name w.branch.2),w.prior.map (fun x => i.id x.revision),
    w.rows.map (itemOf i),i.id w.post.revision,i.id last.root⟩

def identity (i : Index) (x : Row) : ApprovalDecision.Identity :=
  ⟨i.name x.approval.repo,i.name x.change,i.id x.approval.rev,i.id x.approval.root,
    (x.approval.base.map i.id).getD i.emptyTree⟩

def aligned (i : Index) (a : LandingCut.Admission) (x : Row) :=
  let r := a.review (itemOf i x)
  decide (r.signed.revision = identity i x ∧
    r.signed.approvedAt = x.approval.issued ∧
    r.signed.reviewer.id = i.name x.approval.actor ∧
    r.signed.reviewer.sponsor = i.name x.approval.sponsor ∧
    r.signed.reviewer.thread = i.name x.approval.thread ∧
    r.candidate.approvedBase = (identity i x).baseTree ∧
    (x.projection ≠ none →
      ApprovalDecision.projection r.candidate = x.projection.map i.id))

structure Facts where
  current : View
  landed : String → Tip → Bool
  names : Index
  caller : Branch → CallerGrant.Context
  policy : Branch → LandingCut.Admission

def called (v : Verify) (f : Verified) (c : CallerGrant.Context) (w : Window) : Bool :=
  decide (c.cut.live.now = f.fields.clock ∧ c.writer = f.fields.writer) &&
  (LoggedRequest.check c.cut.live.tokHash w.post.policy.alg w.raw).isSome &&
  (CallerGrant.fields c w.raw).any fun q =>
    decide (q.repo = w.branch.1 ∧ q.tag = 17) &&
      (CallerGrant.verify c v q).any (CallerGrant.permitted c q)

def edits (a : LandingCut.Admission) (i : Index) (w : Window) :=
  if a.cut.basePolicy = a.cut.candidatePolicy then true
  else decide (w.rows.length = 1) &&
    w.rows.all (fun r => (a.review (itemOf i r)).edit)

def admitted (verify : Verify) (v : Verified) (s : Facts) (w : Window) :=
  let a := s.policy w.branch
  let i := s.names
  (called verify v (s.caller w.branch) w && anchored s.landed w && edits a i w) &&
    decide (a.cut.candidatePolicy = i.id w.post.policy ∧
      a.cut.basePolicy = (w.basis.map (fun p => i.id p.policy)).getD i.bootstrap) &&
    w.rows.all (aligned i a) &&
    w.rows.getLast?.any (fun last => LandingCut.verifiedAt v.order a (window i w last) w.basis.isNone)

-- Validate all tag 17 windows in a verified frame before changing
-- any branch. Other entries still have their own admission rules.
def decideFrame (verify : Verify) (s : Facts) (v : Verified) : Option View := do
  let ws ← (selected v.data.entries).mapM unpack
  guard (ws.all (admitted verify v s))
  commit s.current v.data.entries

variable {hash : EntryMerkle.Hash} {verify : Verify}

def offer (hash : EntryMerkle.Hash) (verify : Verify) (s : Facts) (pre : WriterAuthority.Pre)
    (c : LogOrder.Cursor) (src : Source) (winner : Option Digest) : Option (LogOrder.Cursor × View) := do
  let (v,t) ← WriterAuthority.step hash verify pre c src
  guard (EpochOwner.resolvePut false v.id winner = .committed)
  return (t,← decideFrame verify s v)

theorem winning (ok : offer hash verify s pre cursor source win = some (next,tips)) :
    ∃ v, WriterAuthority.step hash verify pre cursor source = some (v,next) ∧
      win = some v.id ∧ v.fields.ordinal = cursor.len ∧ next.len = cursor.len + 1 ∧
      decideFrame verify s v = some tips := by
  simp only [offer,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨v,u⟩,admit,_,accept,_,change,result⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
  have cut := LogOrder.onTip (WriterAuthority.ordered admit).2.1
  exact ⟨v,admit,EpochOwner.winner.mp (by split at accept <;> first | assumption | contradiction),
    cut.1,cut.2.2.1,change⟩

theorem every (ok : decideFrame verify s v = some t)
    (hit : e ∈ v.data.entries) (tag : LogSchemas.inspect e = some 17) :
    ∃ w, unpack e = some w ∧ admitted verify v s w = true ∧
      s.current w.branch = w.prior ∧ t w.branch = some w.post := by
  simp [decideFrame,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,parsed,rights,change⟩ := ok
  obtain ⟨w,mem,slot⟩ := EvidenceClosure.allInputs parsed
    (show e ∈ selected v.data.entries from List.mem_filter.mpr ⟨hit,decide_eq_true tag⟩)
  obtain ⟨y,read,prior,post,_⟩ := atom change hit tag
  cases Option.some.inj (read.symm.trans slot)
  exact ⟨_,slot,rights _ mem,prior,post⟩

theorem authority (ok : admitted verify v s w = true) :
    let c := s.caller w.branch
    c.cut.live.now = v.fields.clock ∧ c.writer = v.fields.writer ∧
    (LoggedRequest.check c.cut.live.tokHash w.post.policy.alg w.raw).isSome = true ∧
    ∃ q p, CallerGrant.fields c w.raw = some q ∧ q.repo = w.branch.1 ∧
      q.tag = 17 ∧ CallerGrant.verify c verify q = some p ∧ CallerGrant.permitted c q p = true := by
  simp only [admitted,called,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨⟨now,node⟩,request⟩,q,read,⟨repo,tag⟩,p,grant,permitted⟩ := ok.1.1.1.1.1
  exact ⟨now,node,request,q,p,read,repo,tag,grant,permitted⟩

theorem origin (ok : admitted verify v s w = true) (vacant : w.prior = none)
    (basis : w.basis = some b) : s.landed w.branch.1 b = true := by
  simp only [admitted,Bool.and_eq_true] at ok
  exact fork ok.1.1.1.1.2 vacant basis

theorem policySolo (ok : admitted verify v s w = true)
    (changed : (s.policy w.branch).cut.basePolicy ≠ (s.policy w.branch).cut.candidatePolicy) :
    w.rows.length = 1 ∧
    ∀ x ∈ w.rows, ((s.policy w.branch).review (itemOf s.names x)).edit = true := by
  simp only [admitted,Bool.and_eq_true] at ok
  simpa [edits,changed] using ok.1.1.1.2

theorem policies (ok : admitted verify v s w = true) :
    let a := s.policy w.branch
    a.cut.epoch = v.fields.epoch ∧ a.context.now = v.fields.clock ∧
    a.cut.candidatePolicy = s.names.id w.post.policy ∧
    a.cut.basePolicy = (w.basis.map (fun p => s.names.id p.policy)).getD s.names.bootstrap ∧
    (∀ d ∈ a.checks.base, WindowChecks.id d ∈ a.cut.waived ∨ WindowChecks.passes a.checks d = true) ∧
    (∀ d ∈ a.checks.candidate, WindowChecks.passes a.checks d = true) := by
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨l,_,verified⟩ := ok.2
  simp only [LandingCut.verifiedAt,Bool.and_eq_true,decide_eq_true_eq] at verified
  exact ⟨verified.1.1.1,verified.1.1.2.1,ok.1.1.2.1,ok.1.1.2.2,
    WindowChecks.both verified.1.2⟩

theorem approvals (ok : admitted verify v s w = true) (m : x ∈ w.rows) :
    let a := s.policy w.branch
    let r := a.review (itemOf s.names x)
    r.signed.revision = identity s.names x ∧ r.context.now = v.fields.clock ∧
      LandingApproval.authorizes r.context r.signed = true ∧ r.candidate.final = s.names.id x.revision := by
  have clock := (policies ok).2.1
  simp only [admitted,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
  have same := of_decide_eq_true (ok.1.2 x m)
  obtain ⟨l,_,verified⟩ := ok.2
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2 _
    (show itemOf s.names x ∈ (window s.names w l).items from List.mem_map_of_mem m)
  simp only [LandingCut.approved,Bool.and_eq_true,decide_eq_true_eq] at one
  exact ⟨same.1,one.1.2.1.trans clock,(LandingApproval.binding one.1.1).1,one.1.2.2.1⟩

#print axioms winning
#print axioms every
#print axioms authority
#print axioms origin
#print axioms policySolo
#print axioms policies
#print axioms approvals

end Wvn.LandingDecision
