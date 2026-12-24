import PairedApproval
import LandingDecision

/- PS-MUT-LAND-01. Refine the winning caller/policy decision by the
   actual Approval in the authenticated prefix. Keep pre-frame roles
   and denials common to caller and approver. Only the resolver for
   policy duties and the direct content diff is external to this join. -/
namespace Wvn.FrameApproval
open LandingDecision (Facts admitted offer itemOf)
open LandingGroup (Row Window View)
open CheckedFrame (Verified Source)
open PairedApproval (Prior validate)
open EntryMerkle (Hash)
open SignatureBinding (Verify)
open SequenceWire (Digest)
open WireCbor (Data)

structure Context where
  prefixLog : List Verified
  policy : Facts
  issued : Window → Row → Prior
  heads : String → String → List Digest

def current (s : Context) (w : Window) (x : Row) : Prior :=
  let p := s.issued w x
  let c := (s.policy.caller w.branch).cut
  {p with live := {c with allowed := p.live.allowed, independent := p.live.independent, human := p.live.human}}

def recorded (log : List Verified) (p : Prior) :=
  log[p.ordinal]?.any fun u =>
    decide (u.fields.ordinal = p.ordinal ∧ u.fields.clock = p.active.live.now) &&
    u.data.entries.any fun e => RecordEquality.same 32 e p.vote

-- When carrying approval forward, the current head is the candidate.
-- The approval's Revision is authenticated separately at both cuts.
def linked (h : Hash) (v : Verify) (s : Context) (f : Verified) (w : Window) (x : Row) :=
  let p := current s w x
  let i := s.policy.names
  let a := s.policy.policy w.branch
  let r := a.review (itemOf i x)
  (PairedApproval.embedded p || recorded s.prefixLog p) &&
    decide (s.heads w.branch.1 x.change = [x.revision]) &&
    (validate h v f.fields.ordinal f.fields.clock p x).any (fun base =>
      decide (r.candidate.target = (base.map i.id).getD i.emptyTree))

def overlays (h : Hash) (v : Verify) (s : Context) (f : Verified) : Bool :=
  let ws := (LandingGroup.selected f.data.entries).mapM LandingGroup.unpack
  ws.any fun xs => xs.all fun w =>
    LandingGroup.anchored (LandingGroup.supports (s.prefixLog.flatMap (·.data.entries))) w &&
      w.rows.all (linked h v s f w)

def land (h : Hash) (v : Verify) (s : Context) (pre : WriterAuthority.Pre)
    (c : LogOrder.Cursor) (src : Source) (winner : Option Digest) :
    Option (LogOrder.Cursor × View) := do
  guard (s.prefixLog.length = c.len)
  let (f,_) ← WriterAuthority.step h v pre c src
  guard (overlays h v s f)
  offer h v s.policy pre c src winner

variable {h : Hash} {v : Verify}

theorem prior (ok : recorded log p = true) :
    ∃ frame, log[p.ordinal]? = some frame ∧ frame.fields.ordinal = p.ordinal ∧
      frame.fields.clock = p.active.live.now ∧ p.vote ∈ frame.data.entries := by
  simp only [recorded,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  obtain ⟨f,atN,⟨a,b⟩,e,mem,hit⟩ := ok
  exact ⟨f,atN,a,b,RecordEquality.equal hit ▸ mem⟩

theorem winner (ok : land h v s pre cursor src win = some (next,tips)) :
    ∃ f, WriterAuthority.step h v pre cursor src = some (f,next) ∧ win = some f.id ∧
      f.fields.ordinal = s.prefixLog.length ∧ next.len = s.prefixLog.length+1 ∧
      LandingDecision.decideFrame v s.policy f = some tips ∧ overlays h v s f = true := by
  simp [land,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨len,f,⟨t,step⟩,over,won⟩ := ok
  obtain ⟨w,hit,one,ord,count,admit⟩ := LandingDecision.winning won
  cases Option.some.inj (hit.symm.trans step)
  exact ⟨_,hit,one,ord.trans len.symm,len.symm ▸ count,admit,over⟩

theorem item (ok : overlays h v s f = true) (member : e ∈ f.data.entries)
    (slot : LandingGroup.unpack e = some w) (row : x ∈ w.rows) :
    let p := current s w x
    (PairedApproval.embedded p || recorded s.prefixLog p) = true ∧ s.heads w.branch.1 x.change = [x.revision] ∧
    ∃ tree, validate h v f.fields.ordinal f.fields.clock p x = some tree ∧
      ((s.policy.policy w.branch).review (itemOf s.policy.names x)).candidate.target =
        (tree.map s.policy.names.id).getD s.policy.names.emptyTree := by
  simp only [overlays,Option.any_eq_true,List.all_eq_true,Bool.and_eq_true] at ok
  obtain ⟨xs,sel,valid⟩ := ok
  have use : e ∈ LandingGroup.selected f.data.entries :=
    List.mem_filter.mpr ⟨member,decide_eq_true (LandingGroup.slot slot).1⟩
  obtain ⟨y,mem,read⟩ := EvidenceClosure.allInputs sel use
  cases Option.some.inj (read.symm.trans slot)
  have joined := (valid _ mem).2 _ row
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at joined
  exact ⟨joined.1.1,joined.1.2,joined.2⟩

theorem each (ok : land h v s pre cursor src win = some (next,tips))
    (checked : WriterAuthority.step h v pre cursor src = some (f,next))
    (member : e ∈ f.data.entries) (slot : LandingGroup.unpack e = some w) (row : x ∈ w.rows) :
    let p := current s w x
    admitted v f s.policy w = true ∧
    s.policy.current w.branch = w.prior ∧ tips w.branch = some w.post ∧
    ((p.ordinal = f.fields.ordinal ∧ PairedApproval.embedded p = true) ∨
      (p.ordinal < f.fields.ordinal ∧ PairedApproval.original p.vote = some x.envelope ∧
        ∃ i ∈ p.active.allowed, (x.approval.sponsor,i) ∈ p.active.roles)) ∧
    (∃ i ∈ p.live.allowed, (x.approval.sponsor,i) ∈ p.live.roles) := by
  obtain ⟨g,head,_,_,_,act,over⟩ := winner ok
  cases Option.some.inj (head.symm.trans checked)
  obtain ⟨z,read,valid,pre',post⟩ := LandingDecision.every act member (LandingGroup.slot slot).1
  cases Option.some.inj (read.symm.trans slot)
  obtain ⟨_,_,_,confirmed,_⟩ := item over member read row
  exact ⟨valid,pre',post,PairedApproval.priorOrLive confirmed⟩

theorem soleCandidate (ok : land h v s pre cursor src win = some (next,tips))
    (checked : WriterAuthority.step h v pre cursor src = some (f,next))
    (member : e ∈ f.data.entries) (slot : LandingGroup.unpack e = some w) (row : x ∈ w.rows) :
    s.heads w.branch.1 x.change = [x.revision] := by
  obtain ⟨_,head,_,_,_,_,over⟩ := winner ok
  cases Option.some.inj (head.symm.trans checked)
  exact (item over member slot row).2.1

theorem forkBasis (ok : overlays h v s f = true)
    (member : e ∈ f.data.entries) (slot : LandingGroup.unpack e = some w)
    (vacant : w.prior = none) (origin : w.basis = some b) :
    ∃ frame ∈ s.prefixLog, ∃ event ∈ frame.data.entries, ∃ parent,
      LandingGroup.unpack event = some parent ∧ parent.branch.1 = w.branch.1 ∧
      parent.post.policy = b.policy ∧ ∃ x ∈ parent.rows, x.revision = b.revision := by
  simp only [overlays,Option.any_eq_true,List.all_eq_true,Bool.and_eq_true] at ok
  obtain ⟨xs,sel,valid⟩ := ok
  have use : e ∈ LandingGroup.selected f.data.entries :=
    List.mem_filter.mpr ⟨member,decide_eq_true (LandingGroup.slot slot).1⟩
  obtain ⟨y,mem,read⟩ := EvidenceClosure.allInputs sel use
  cases Option.some.inj (read.symm.trans slot)
  obtain ⟨evt,hit,authorized⟩ :=
    LandingGroup.support (LandingGroup.fork (valid _ mem).1 vacant origin)
  obtain ⟨frame,there,inside⟩ := List.mem_flatMap.mp hit
  exact ⟨frame,there,evt,inside,authorized⟩

#print axioms prior
#print axioms winner
#print axioms item
#print axioms each
#print axioms soleCandidate
#print axioms forkBasis

end Wvn.FrameApproval
