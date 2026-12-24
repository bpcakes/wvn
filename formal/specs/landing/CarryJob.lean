import CarryAudit
import LockGraphs

/- PS-MUT-LAND-01. Construct a Regenerator decision from the same
   evidence whitelist and prefix as the window. Inputs consist of the
   actual slot position and bytes, qualification witnesses, attested
   isolation and format-specific lock or metadata observations. The
   prover does not take a caller-supplied list of approved outputs. -/
namespace Wvn.CarryJob
open EvidenceClosure (Reader opened)
open SignatureBinding (Verify)
open SequenceWire (Digest)
open RepositoryAccess (Path)
open CheckResolution (assess)
open CheckHistory (History)
open ResidualPlan (Generator)
open PolicyConfiguration (Config)
open QualifiedLanding (Plan Candidate)

structure Job where
  id : String
  source : Candidate
  locks : List ResidualPlan.Lock
  isolated : Bool
  metadata : List Path

structure Cut where
  plan : Plan
  projected : Digest
  prior : Digest
  trees : List Digest

def context (cut : Cut) (check : String) (x : Candidate) : CheckResolution.Context :=
  let p := cut.plan
  ⟨p.branch.1,check,p.current,p.clock,cut.projected,x.scope,cut.prior,x.baseScope,cut.trees⟩

def claimed (r : Reader) (v : Verify) (h : History) (cut : Cut) (job : Job) :
    Option RegeneratedCut.Attestation := do
  let cfg ← PolicyConfiguration.read (← opened r cut.plan.current 13)
  let rule ← RegeneratedCut.rule cfg cut.plan.branch.2 job.id
  let x := job.source
  let (s,c) ← assess r v h (context cut rule.checkId x) x.row x.qualification
  guard (s.receipt ∈ cut.plan.evidence ∧ RegeneratedCut.kind s.origin = true ∧
    c.assurance = 1 ∧ c.root = cut.projected)
  return ⟨rule,c⟩

def generator (r : Reader) (v : Verify) (h : History) (cut : Cut) (j : Job) :
    Option Generator := do
  let a ← claimed r v h cut j
  guard (j.locks.all (LockGraphs.bound r a.record.members))
  return ⟨a.policy,a.record.members,j.locks,j.isolated,j.metadata⟩

variable {v : Verify}

theorem anchored (ok : claimed r v h cut job = some a) :
    ∃ bs cfg s, opened r cut.plan.current 13 = some bs ∧
      PolicyConfiguration.read bs = some cfg ∧
      RegeneratedCut.rule cfg cut.plan.branch.2 job.id = some a.policy ∧
      assess r v h (context cut a.policy.checkId job.source) job.source.row
        job.source.qualification = some (s,a.record) ∧
      s.receipt ∈ cut.plan.evidence ∧ RegeneratedCut.kind s.origin = true ∧
      a.record.assurance = 1 ∧ a.record.root = cut.projected := by
  simp [claimed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨bs,read,cfg,valid,rule,found,s,c,yes,⟨used,kind,level,eq⟩,rfl⟩ := ok
  exact ⟨bs,cfg,s,read,valid,found,yes,used,kind,level,eq⟩

theorem protectedJob (ok : generator r v h cut j = some g)
    (accepted : ResidualPlan.safe d p before after g = true) :
    j.isolated = true ∧ ∃ s c, assess r v h (context cut g.policy.checkId j.source)
        j.source.row j.source.qualification = some (s,c) ∧
      s.receipt ∈ cut.plan.evidence ∧ RegeneratedCut.kind s.origin = true ∧
      c.assurance = 1 ∧ c.root = cut.projected ∧
      (ScopeMaterial.path p,after) ∈ c.members ∧
      CheckResolution.authorized h h.length j.source.row (ReceiptRule.enrolled s c) = true := by
  simp [generator,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,hit,_,rfl⟩ := ok
  obtain ⟨_,_,_,_,_,_,check,evidence,kind,level,root⟩ := anchored hit
  obtain ⟨isolated,_,_,named⟩ := ResidualPlan.signedOutputs accepted
  exact ⟨isolated,_,_,check,evidence,kind,level,root,named,(CheckResolution.result check).2.2.1⟩

theorem path (ok : generator r v h cut j = some g)
    (accepted : ResidualPlan.safe d p before after g = true) :
    ∃ a, claimed r v h cut j = some a ∧ RegeneratedCut.covers a p after = true := by
  simp [generator,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,hit,_,rfl⟩ := ok
  exact ⟨a,hit,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2⟩

theorem graphs (ok : generator r v h cut j = some g)
    (accepted : ResidualPlan.safe d p before after g = true)
    (tier : g.policy.format = some fmt) :
    ∃ a w names, claimed r v h cut j = some a ∧
      w ∈ j.locks ∧ w.path = p ∧ LockGraphs.bound r a.record.members w = true ∧
      w.nodes.mapM (ResidualPlan.stable d) = some names ∧
      LockWitness.check names w.graphs = true ∧
      ∀ role ∈ LockGraphs.roles, ∃ file refs raw,
        a.record.members.lookup (LockGraphs.key p role) = some file ∧
        EvidenceClosure.closure r file = some refs ∧
        EvidenceClosure.checkedFile r file = some raw ∧ raw ∈ w.graphs := by
  obtain ⟨w,hit,eq,_,_,_,_,names,stable,check⟩ := ResidualPlan.tierTwo accepted tier
  simp [generator,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,claim,all,rfl⟩ := ok
  have yes := all w hit
  exact ⟨a,w,names,claim,hit,eq,yes,stable,check,by rw [← eq]; exact fun _ => LockGraphs.member yes⟩

#print axioms anchored
#print axioms protectedJob
#print axioms path
#print axioms graphs

end Wvn.CarryJob
