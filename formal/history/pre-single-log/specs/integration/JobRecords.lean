import PinnedArtifacts
import TargetRecovery
import DeliveryExample
/- §§6.4 and 9.1–9.4. Typed decoded records. Authenticated identifiers
   are symbolic. A terminal kind describes a Runner result and carries
   no inference about the outcome of an external operation. -/
namespace Wvn.JobRecords
open JobBinding JournalProjection PinnedArtifacts CutCoverage

structure DeployEffectBinding where
  depId : Nat
  envId : Nat
  targetReleaseId : Nat
  externalOpId : ExternalOp

structure DispatchJobRecord where
  origin : JobOriginKey
  deployEffect : Option DeployEffectBinding

inductive TerminalKind where
  | passed | failed | cancelled

structure RetainedSettlementArtifacts where
  receiptId : Nat
  artifactBlobIds : List Nat
  pinnedPackKeys : List CatalogedPackMeta

structure SettleJobRecord where
  origin : JobOriginKey
  terminalKind : TerminalKind
  retainedArtifacts : Option RetainedSettlementArtifacts

def terminal : Outcome → TerminalKind
  | .passed _ => .passed
  | .failed .. => .failed
  | .cancelled _ => .cancelled

def BoundEffect (q : Request) (b : DeployEffectBinding) :=
  externalBound q b.externalOpId ∧ b.depId = b.externalOpId.deployment ∧
  b.envId = q.target ∧ b.targetReleaseId = b.externalOpId.release

def Dispatch (q : Request) (d : DispatchJobRecord) :=
  d.origin = origin q ∧ duplicateAllowed q = false ∧
  match d.deployEffect with
  | none => q.kind ≠ .deployStep ∧ q.external = none
  | some b => BoundEffect q b

variable {q : Request} {d : DispatchJobRecord} {b : DeployEffectBinding}

theorem deployOnly (ok : Dispatch q d) :
    (∃ x, d.deployEffect = some x) ↔ q.kind = .deployStep := by
  obtain ⟨_,_,shape⟩ := ok
  cases h : d.deployEffect <;> rw [h] at shape
  · simp [shape.1]
  · simp [shape.1.1]

theorem exactTarget (ok : Dispatch q d) (field : d.deployEffect = some b) :
    b.externalOpId = ⟨q.binding.repo,b.depId,q.operation,b.targetReleaseId⟩ ∧
    b.envId = q.target ∧ q.external = some b.externalOpId := by
  have shape := ok.2.2
  rw [field] at shape
  obtain ⟨⟨_,ext,repo,step,_⟩,dep,env,rel⟩ := shape
  exact ⟨by rw [←repo,dep,step,rel],env,ext⟩

theorem stepName (ok : Dispatch q d) (field : d.deployEffect = some b) :
    d.origin.job = b.externalOpId.stepName ∧ d.origin.repo = b.externalOpId.repo := by
  have shape := ok.2.2
  rw [field] at shape
  rw [ok.1]
  exact ⟨shape.1.2.2.2.2,shape.1.2.2.1.symm⟩

-- A decoded, authenticated result determines the roots independently
-- of the retained record. For a passing Regenerate or BuildRelease these
-- are all internal artifact BlobIds. Other cases may have no roots.
structure Result where
  signed : Settlement
  cleanupVerified : Bool
  receiptId : Nat
  roots : List Nat
  child : Nat → Nat → Prop

def closure (r : Result) (id m : Nat) :=
  id = r.receiptId ∧ ∃ x ∈ r.roots, Graph.Reach r.child x m

def locations (s : SettleJobRecord) :=
  match s.retainedArtifacts with
  | none => []
  | some a => a.pinnedPackKeys

def Carries (r : Result) (s : SettleJobRecord) :=
  match s.retainedArtifacts with
  | none => r.roots = []
  | some a => a.receiptId = r.receiptId ∧ a.artifactBlobIds = r.roots

structure Pair (q : Request) (d : DispatchJobRecord) (s : SettleJobRecord)
    (r : Result) (issued settled : Nat) : Prop where
  dispatch : Dispatch q d
  origin : s.origin = d.origin
  later : issued < settled
  cleanup : r.cleanupVerified = true
  bound : boundTo q r.signed
  kind : s.terminalKind = terminal r.signed.outcome
  roots : Carries r s

variable {r : Result} {s : SettleJobRecord} {i j : Nat}

theorem required (ok : Pair q d s r i j) (nonempty : r.roots ≠ []) :
    ∃ a, s.retainedArtifacts = some a ∧ a.receiptId = r.receiptId ∧
      a.artifactBlobIds = r.roots := by
  have h := ok.roots
  unfold Carries at h
  cases field : s.retainedArtifacts <;> rw [field] at h
  · exact False.elim (nonempty h)
  · exact ⟨_,rfl,h⟩

theorem consumed (ok : Pair q d s r i j) (db : State) (pins : ReceiptPacks) :
    (project db [.dispatchJob q i,.settleJob s.origin j pins]).pending (key q) = none := by
  rw [ok.origin,ok.dispatch.1]
  exact settleLater db q i j pins ok.later

-- The physical identities listed in the wire record resolve to exactly
-- the projected keys. Their independent contents cover the entire graph,
-- including dependencies that were already present at an earlier cut.
structure Custody (c : Catalog) (db : State) (r : Result) (s : SettleJobRecord)
    (pins : ReceiptPacks) : Prop where
  keys : pins.keys.map c.metadata = locations s
  expanded : ∀ id m, (id,m) ∈ pins.refs ↔ closure r id m
  packs : beforeJournal c db.packs s.origin.repo pins.keys (fun m => ∃ id, closure r id m)

variable {id : Nat} {c : Catalog} {db : State} {pins : ReceiptPacks}

theorem selfContained (ok : Custody c db r s pins)
    (member : closure r id m) :
    ∃ p ∈ pins.keys, c.metadata p ∈ locations s ∧ db.packs p ∧ p.1 = s.origin.repo ∧
      PinnedArtifacts.usable c p ∧ PackCatalog.listed c.digest c.bytes (c.metadata p).key m := by
  obtain ⟨p,h,active,repo,valid,listed⟩ := activeMember ok.packs ⟨id,member⟩
  exact ⟨p,h,ok.keys ▸ List.mem_map_of_mem h,active,repo,valid,listed⟩

theorem transitive (ok : Custody c db r s pins) (root : x ∈ r.roots)
    (path : Graph.Reach r.child x m) :
    (r.receiptId,m) ∈ pins.refs ∧
      ∃ p, c.metadata p ∈ locations s ∧ PackCatalog.listed c.digest c.bytes (c.metadata p).key m := by
  have member : closure r r.receiptId m := ⟨rfl,x,root,path⟩
  obtain ⟨p,_,loc,_,_,_,listed⟩ := selfContained ok member
  exact ⟨(ok.expanded _ _).mpr member,p,loc,listed⟩

theorem noInheritedShortcut (member : closure r id m) (omitted : ∀ p,
    c.metadata p ∈ locations s → ¬PackCatalog.listed c.digest c.bytes (c.metadata p).key m) :
    ¬ Custody c db r s pins := by
  intro valid
  obtain ⟨p,_,loc,_,_,_,listed⟩ := selfContained valid member
  exact omitted p loc listed

theorem replayGuard (pair : Pair q d s r i j)
    (holds : Custody c (step db (.dispatchJob q i)) r s pins)
    (decoded : add.settlement s.origin = closure r) (need : Needs) :
    guard (localIndex c s.origin.repo) add (step db (.dispatchJob q i)) need
      (.settleJob s.origin j pins) := by
  refine ⟨?_,?_⟩
  · rw [pair.origin,pair.dispatch.1]
    simp [matchesOrigin,step,originKey,key,origin,pair.later]
  · rw [decoded]
    exact ⟨holds.expanded,holds.packs.2⟩

-- A concrete BuildRelease settlement and a DeployStep use different
-- optional fields. The Runner result belongs to the former.
def dispatchExample : DispatchJobRecord :=
  ⟨origin DeliveryExample.deploy,some ⟨72,5,63,⟨1,72,16,63⟩⟩⟩

theorem boundExample : Dispatch DeliveryExample.deploy dispatchExample :=
  ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def jobExample : DispatchJobRecord := ⟨origin DeliveryExample.job,none⟩
noncomputable def reportExample : Result := ⟨DeliveryExample.report.outer,true,41,[34],
  fun x y => x = 34 ∧ y = 35⟩
def recordExample : SettleJobRecord := ⟨origin DeliveryExample.job,.passed,
  some ⟨41,[34],[⟨⟨1,.data,77,14⟩,256⟩]⟩⟩

theorem pairExample : Pair DeliveryExample.job jobExample recordExample reportExample 1 2 :=
  ⟨⟨rfl,rfl,by decide,rfl⟩,rfl,by decide,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem dependencyExample : closure reportExample 41 35 :=
  ⟨rfl,34,by simp [reportExample],.edge .root ⟨rfl,rfl⟩⟩

-- The SettleJobRecord projection removes an attempt but cannot record
-- the deployment outcome. A separate transition or durable reconciliation
-- obligation is needed to close this crash interval.
theorem settledGap (db : State) (q : Request) (i j : Nat) (later : i < j) :
    let after := project db [.dispatchJob q i,.settleJob (origin q) j ⟨[],[]⟩]
    ¬Recovery.Uncertain after q ∧ after.deployments = db.deployments := by
  exact ⟨fun h => by unfold Recovery.Uncertain at h
                     rw [settleLater _ _ _ _ _ later] at h
                     contradiction,rfl⟩

#print axioms deployOnly
#print axioms exactTarget
#print axioms stepName
#print axioms required
#print axioms consumed
#print axioms selfContained
#print axioms transitive
#print axioms noInheritedShortcut
#print axioms replayGuard
#print axioms boundExample
#print axioms pairExample
#print axioms dependencyExample
#print axioms settledGap
end Wvn.JobRecords
