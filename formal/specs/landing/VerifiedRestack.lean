import CarryJob
import ReviewHistory
import BranchProtection

/- PS-MUT-LAND-01. Strengthen the signed landing with a per-item
   comparison against the real predecessor of that item. Never chain
   through an earlier carry-forward decision. This is the live check,
   with all required bytes still present. -/
namespace Wvn.VerifiedRestack
open QualifiedLanding (Plan Sources Resolver)
open EvidenceClosure (Reader opened)
open TreeSplice (Leaves Trees)
open SequenceWire (Digest)
open RepositoryAccess (Path)
open SignatureBinding (Verify)
open LandingGroup (Window Row)
open CheckHistory (History)
open CarryAudit (Permissions Roots)
open CheckedFrame (Verified)

structure Aux where
  jobs : List CarryJob.Job
  protectedPaths : List Path

def oldDrivers (r : Reader) : Option Digest → Option (List Path)
  | none => some []
  | some d => do CarryAudit.drivers r (← PolicyConfiguration.read (← opened r d 13))

def permissions (r : Reader) (v : Verify) (h : History) (cut : CarryJob.Cut)
    (cfg : PolicyConfiguration.Config) (extra : Aux) : Option Permissions := do
  let a ← oldDrivers r cut.plan.prior
  let b ← CarryAudit.drivers r cfg
  let gs ← extra.jobs.mapM (CarryJob.generator r v h cut)
  let facts ← TierThree.index cut.plan.branch.1 h
  return ⟨CarryAudit.enabled cfg cut.plan.branch.2,a ++ b ++ extra.protectedPaths,
    facts,gs⟩

def clear (r : Reader) (xs : Leaves) :=
  xs.all (fun e => !(CoreTree.flags e.2).1) && SubmitClosure.allLeaves r xs

def projected (x : Row) (target : Option Digest) (tree : Digest) : Roots :=
  ⟨x.approval.base,x.approval.root,target,tree,x.root⟩

def previous (ts : Trees) : Option Digest → Option Leaves
  | none => some []
  | some root => ts.lookup root

def policyEdit (ts : Trees) (base : Option Digest) (actual : Leaves) : Option Unit := do
  let before ← previous ts base
  let a ← BonsaiCommit.ids before
  let b ← BonsaiCommit.ids actual
  guard (FirstLanding.edit a.1 b.1 a.2 b.2)

theorem deterministic (ok : policyEdit ts target actual = some ())
    (old : previous ts target = some before)
    (basis : BonsaiCommit.ids before = some a)
    (new : BonsaiCommit.ids actual = some b)
    (present : a.1.isSome ∨ b.1.isSome) : a.2 ≠ b.2 → a.1 ≠ b.1 := by
  apply FirstLanding.deterministic _ present
  simpa [policyEdit,old,basis,new,guard,Option.bind_eq_some_iff] using ok

-- Never use the projected root as the Approved input. The four graph
-- roles come from the approval, its base, the actual BranchTip and
-- the landed candidate, in protocol order.
def boundLocks (r : Reader) (ts : Trees) (x : Row) (target : Option Digest)
    (rules : Permissions) : Bool :=
  if rules.generators.all (fun j => j.locks.isEmpty) then true else
  (previous ts x.approval.base).any fun prior =>
  (ts.lookup x.approval.root).any fun approved =>
  (previous ts target).any fun base =>
  (ts.lookup x.root).any fun cand =>
    rules.generators.all fun j => j.locks.all (LockGraphs.treeBindings r.removed
      [prior,approved,base,cand])

theorem fourRoles (ok : boundLocks r ts x target rules = true)
    (gen : j ∈ rules.generators) (lock : w ∈ j.locks) :
    ∃ prior approved base cand, previous ts x.approval.base = some prior ∧
      ts.lookup x.approval.root = some approved ∧ previous ts target = some base ∧
      ts.lookup x.root = some cand ∧
      LockGraphs.treeBindings r.removed [prior,approved,base,cand] w = true := by
  unfold boundLocks at ok
  split at ok
  next empty =>
    have : j.locks = [] := by simpa using List.all_eq_true.mp empty j gen
    simp [this] at lock
  · simp only [Option.any_eq_true,List.all_eq_true] at ok
    obtain ⟨a,ha,b,hb,c,hc,d,hd,all⟩ := ok
    exact ⟨_,_,_,_,ha,hb,hc,hd,all j gen w lock⟩

def carry (r : Reader) (v : Verify) (h : History) (p : Plan) (src : Sources)
    (x : Row) (target : Option Digest) (extra : Aux) : Option Unit := do
  let ts ← SubmitCatalog.trees r src.trees
  ReviewHistory.configured r ts x.approval
  let actual ← ts.lookup x.root
  guard (clear r actual)
  policyEdit ts target actual
  let cfg ← QualifiedLanding.effective r ts p.branch.2 x.root p.current
  match x.projection with
  | none =>
    guard (x.revision = x.approval.rev ∧ x.root = x.approval.root ∧ x.approval.base = target)
  | some tree => do
    let d ← CarryAudit.compare r ts (projected x target tree)
    let cut : CarryJob.Cut := ⟨p,tree,target.getD p.base,src.trees⟩
    let rules ← permissions r v h cut cfg extra
    guard (clear r d.prior)
    guard (boundLocks r ts x target rules)
    guard (CarryAudit.accept r rules d)

abbrev Inputs := Window → Row → Aux

def repeatItem (r : Reader) (v : Verify) (h : History) (s : FrameApproval.Context)
    (f : Verified) (w : Window) (p : Plan) (src : Sources) (aux : Inputs) (x : Row) :=
  let prior := FrameApproval.current s w x
  (PairedApproval.validate r.hash v f.fields.ordinal f.fields.clock prior x).any fun target =>
    ReviewHistory.inForce h prior.ordinal x &&
    (ApprovalTrail.check r h prior.ordinal x).any fun separate =>
    (LandingPolicy.check r p prior x w.prior.isSome separate).isSome &&
    (BranchProtection.inspect r v h w p src prior x separate).isSome && (carry r v h p src x target (aux w x)).isSome

def full (r : Reader) (v : Verify) (h : History) (s : FrameApproval.Context)
    (f : Verified) (w : Window) (src : Sources) (aux : Inputs) :=
  (QualifiedLanding.accept r v h w f.fields src).any fun p =>
    w.rows.all (repeatItem r v h s f w p src aux)

def land (hash : EntryMerkle.Hash) (v : Verify) (s : FrameApproval.Context)
    (pre : WriterAuthority.Pre) (cursor : LogOrder.Cursor) (src : CheckedFrame.Source)
    (win : Option Digest) (resolve : Resolver) (aux : Inputs) := do
  let (f,_) ← WriterAuthority.step hash v pre cursor src
  let h ← QualifiedLanding.history s
  let ws ← (LandingGroup.selected f.data.entries).mapM LandingGroup.unpack
  guard (ws.all (fun w => full {(resolve w).1 with hash} v h s f w (resolve w).2 aux))
  FrameApproval.land hash v s pre cursor src win

variable {v : Verify} {hash : EntryMerkle.Hash}

theorem fresh (ok : clear r xs = true) (m : (path,value) ∈ xs) :
    (CoreTree.flags value).1 = false ∧ SubmitClosure.complete r (some value) = true := by
  obtain ⟨no,valid⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp no _ m),SubmitClosure.eachLeaf valid m⟩

theorem built (ok : permissions r v h cut cfg extra = some rules)
    (m : g ∈ rules.generators) :
    ∃ j ∈ extra.jobs, CarryJob.generator r v h cut j = some g := by
  simp [permissions,Option.bind_eq_some_iff] at ok
  obtain ⟨a,_,b,_,gs,read,_,_,rfl⟩ := ok
  exact EvidenceClosure.allOutputs read m

theorem noCarry (ok : permissions r v h cut cfg extra = some rules)
    (accept : CarryAudit.accept r rules d = true)
    (delta : d.prior.lookup p ≠ d.output.lookup p) :
    ∃ facts, TierThree.index cut.plan.branch.1 h = some facts ∧
      TierThree.fixed p = false ∧ (∀ op, TierThree.Fact.state p op ∉ facts) ∧
      (∀ id' origin, TierThree.Fact.dispatch id' origin ∈ facts → TierThree.Fact.never origin ∉ facts →
        ∃ path, TierThree.Fact.state path (some id') ∈ facts) := by
  simp [permissions,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,facts,source,rfl⟩ := ok
  have yes : TierThree.decidePath facts p = .eligible := (CarryAudit.covered accept delta).1
  refine ⟨facts,source,?_,?_,?_⟩
  · exact Bool.eq_false_iff.mpr fun bad =>
      by rw [TierThree.staticBlock bad] at yes; contradiction
  · intro ref inLog
    rw [TierThree.loggedBlock inLog] at yes
    contradiction
  · intro id' origin issued possible
    exact Classical.byContradiction fun no =>
      TierThree.unknown issued possible (fun q src => no ⟨q,src⟩) yes

theorem evidence (ok : carry r v h p src x target extra = some u) (has : x.projection = some tree) :
    ∃ ts cfg d rules, SubmitCatalog.trees r src.trees = some ts ∧
      QualifiedLanding.effective r ts p.branch.2 x.root p.current = some cfg ∧
      CarryAudit.compare r ts (projected x target tree) = some d ∧
      permissions r v h ⟨p,tree,target.getD p.base,src.trees⟩ cfg extra = some rules ∧
      clear r d.output = true ∧ clear r d.prior = true ∧
      boundLocks r ts x target rules = true ∧ CarryAudit.accept r rules d = true := by
  simp [carry,has,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ts,trees,_,actual,raw,open',_,cfg,effective,d,cmp,rules,made,a,b⟩ := ok
  cases Option.some.inj (raw.symm.trans (CarryAudit.tied cmp).1)
  exact ⟨_,_,_,_,trees,effective,cmp,made,open',a,b⟩

theorem reviewed (ok : land hash v s pre cursor raw win resolve aux = some (next,tips))
    (checked : WriterAuthority.step hash v pre cursor raw = some (f,next))
    (member : e ∈ f.data.entries) (slot : LandingGroup.unpack e = some w) (row : x ∈ w.rows) :
    let r := {(resolve w).1 with hash}
    let src := (resolve w).2
    let prior := FrameApproval.current s w x
    tips w.branch = some w.post ∧ s.heads w.branch.1 x.change = [x.revision] ∧
    ∃ h p target separate a b, QualifiedLanding.history s = some h ∧
      QualifiedLanding.accept r v h w f.fields src = some p ∧
      PairedApproval.validate hash v f.fields.ordinal f.fields.clock prior x = some target ∧
      ReviewHistory.inForce h prior.ordinal x = true ∧
      ApprovalTrail.check r h prior.ordinal x = some separate ∧
      LandingPolicy.check r p prior x w.prior.isSome separate = some (a,b) ∧
      BranchProtection.inspect r v h w p src prior x separate = some () ∧
      carry r v h p src x target (aux w x) = some () := by
  simp [land,checked,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨h,cut,ws,selection,all,prior⟩ := ok
  have included : e ∈ LandingGroup.selected f.data.entries :=
    List.mem_filter.mpr ⟨member,decide_eq_true (LandingGroup.slot slot).1⟩
  obtain ⟨u,yes,entry⟩ := EvidenceClosure.allInputs selection included
  cases Option.some.inj (entry.symm.trans slot)
  have every := all w yes
  simp only [full,Option.any_eq_true,List.all_eq_true] at every
  obtain ⟨p,plan,test⟩ := every
  have each := test x row
  simp only [repeatItem,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at each
  obtain ⟨base,confirm,eligible,separate,cumulative,⟨⟨⟨a,b⟩,policy⟩,⟨⟨⟩,guarded⟩⟩,⟨⟩,done⟩ := each
  have anchored := FrameApproval.each prior checked member entry row
  exact ⟨anchored.2.2.1,FrameApproval.soleCandidate prior checked member entry row,
    h,p,base,separate,a,b,cut,plan,confirm,eligible,cumulative,policy,guarded,done⟩

#print axioms deterministic
#print axioms fresh
#print axioms built
#print axioms noCarry
#print axioms fourRoles
#print axioms evidence
#print axioms reviewed

end Wvn.VerifiedRestack
