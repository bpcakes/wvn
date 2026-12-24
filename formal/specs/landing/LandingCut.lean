import BranchCommit

/- Compose the pure overlay with decision evidence at the winning ordinal.
   Inputs include authenticated header membership, all materialized duties,
   policy parsing and an exact off-log restack. Separating this checker from
   replay exposes which decisions cannot be reconstructed from tag 17. -/
namespace Wvn.LandingCut
open BranchCommit

structure Review where
  context : LandingApproval.Facts
  signed : LandingApproval.Signed
  candidate : ApprovalDecision.Candidate
  tierThree : Bool
  edit : Bool
  introduces : Bool

structure Admission where
  context : PolicyVotes.Context
  cut : PolicyVotes.Cut
  votes : List PolicyVotes.Vote
  first : PolicyDecision.Config
  last : PolicyDecision.Config
  bootstrap : Bool
  checks : WindowChecks.Window
  review : Item → Review

def approved (a : Admission) (w : Window) (i : Item) :=
  let r := a.review i
  LandingApproval.covers r.context r.signed r.candidate r.tierThree &&
  decide (r.context.now = a.context.now ∧ r.candidate.final = i.revision ∧
    r.signed.revision.repo = w.target.1 ∧ (r.edit = true → w.items.length = 1) ∧
    (r.introduces = true → r.edit = true)) &&
  (!r.edit || PolicyVotes.policyChange a.context a.first a.last r.signed.reviewer.sponsor
    a.bootstrap r.introduces)

def verifiedAt (h : LogOrder.Header) (a : Admission) (w : Window) (root : Bool) :=
  decide (a.cut.epoch = h.epoch ∧ a.context.now = h.clock ∧
    a.cut.repo = w.target.1 ∧ a.cut.branch = w.target.2 ∧ a.cut.tip = w.expected ∧
    a.cut.revision = w.revision ∧ a.checks.tree = w.tree ∧
    (root = true → a.bootstrap = true)) &&
  WindowChecks.admitted a.checks a.context a.cut a.votes && w.items.all (approved a w)

def verified (h : LogOrder.Header) (a : Admission) (w : Window) :=
  verifiedAt h a w w.expected.isNone

structure Projection where
  cursor : LogOrder.Cursor
  tips : Tips

def project (s : Projection) (h : LogOrder.Header) (windows : List Window) : Option Projection := do
  let next ← LogOrder.step s.cursor h
  guard (17 ∈ h.tags)
  let t ← commit s.tips windows
  return ⟨next,t⟩

def accept (resolve : Branch → Admission) (s : Projection)
    (h : LogOrder.Header) (ws : List Window) :=
  if ws.all (fun w => verified h (resolve w.target) w) then project s h ws else none

theorem fromLog (ok : project s h ws = some t) :
    LogOrder.step s.cursor h = some t.cursor ∧ 17 ∈ h.tags ∧
    commit s.tips ws = some t.tips := by
  simp [project,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨next,n,tag,tips,c,rfl⟩ := ok
  exact ⟨n,tag,c⟩

theorem replay (ok : accept r s h ws = some t) :
    project s h ws = some t ∧ ∀ w ∈ ws, verified h (r w.target) w = true := by
  unfold accept at ok
  split at ok
  · rename_i all
    exact ⟨ok,List.all_eq_true.mp all⟩
  · contradiction

theorem atDecision (ok : accept r s h ws = some t) (m : w ∈ ws) :
    h.ordinal = s.cursor.len ∧ t.cursor.len = s.cursor.len+1 ∧
    s.tips w.target = w.expected ∧ t.tips w.target = some w.revision ∧
    (r w.target).cut.epoch = h.epoch ∧ (r w.target).context.now = h.clock ∧
    WindowChecks.admitted (r w.target).checks (r w.target).context
      (r w.target).cut (r w.target).votes = true := by
  obtain ⟨pos,_,all⟩ := fromLog (replay ok).1
  obtain ⟨idx,_,len,_⟩ := LogOrder.onTip pos
  obtain ⟨base,landed,_⟩ := indivisible all m
  have auth := (replay ok).2 w m
  simp only [verified,verifiedAt,Bool.and_eq_true,decide_eq_true_eq] at auth
  exact ⟨idx,len,base,landed,auth.1.1.1,auth.1.1.2.1,auth.1.2⟩

theorem perRevision (ok : accept r s h ws = some t) (m : w ∈ ws) (item : i ∈ w.items) :
    let review := (r w.target).review i
    LandingApproval.covers review.context review.signed review.candidate review.tierThree = true ∧
    review.candidate.final = i.revision ∧ (review.edit = true → w.items.length = 1) := by
  have all := (Bool.and_eq_true_iff.mp ((replay ok).2 w m)).2
  have hit := List.all_eq_true.mp all i item
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact ⟨hit.1.1,hit.1.2.2.1,hit.1.2.2.2.2.1⟩

theorem oneWinner {g : LogOrder.Header} (ok : accept r s h ws = some t) (same : g.ordinal = h.ordinal) :
    project t g more = none := by
  have order := (fromLog (replay ok).1).1
  simp [project,LogOrder.collision order same]

#print axioms fromLog
#print axioms replay
#print axioms atDecision
#print axioms perRevision
#print axioms oneWinner

end Wvn.LandingCut
