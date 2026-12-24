import Merkle
import BisectResolution
import RetractEpoch
import WaiverEvidence
import ApprovalAuthority
import CallerGrant
import DelegationOracle
import LockWitness
import CatalogEpoch
import ProjectionProduct
import DecisionOracle
import QueueBook
import LaneScope
import ReleasePromotion
import BoundaryOracle
import GroupReservation
import DependencyReservation
import QueueAdmissionFence
import QueueCut
import QueueJournal
import TrainView
import ProjectionGuard
import BranchEvidence
import BranchProtection
import Release
import WriterPublication
import LeaseBinding
import EnvironmentReplay
import QueueProjection
import ReviewHistory
import RevertPoint
import RetractionReplay
import AuthorizedView
import PolicySource
import PolicyAdmission
import EnqueuePolicy
import MyersBudget
import AdmissionView
import EffectBatch
import InventoryCut
import ProjectionCapacity
import FilteredClock
import LockGraphs
import TierThree
import CanonicalHunks
import WriterRevision
import EffectJournal
import DagReader
import DerivedOracle
import ReleaseLineage
import ReleasePrefix
import ApprovalTrail
import PolicyArchive
import CarryAudit
import LineMerge
import MarkdownGuard
import InventoryBounds
import InventorySubset
import RewriteAdmission
import FilteredAttestation
import QualifiedLanding
import MergeSearch
import Recovery
import BonsaiCommit
import UpstreamDisclosure
import ChangeLimit
import ScopeLimit
import ClockAuthority
import ClockCut
import RoleMatrix
import LoggedRequest
import RecoveredIndex
import LandingSize
import SeedVolume
import PurgeCycle
import ResidualOracle
import LockEndpoint
import QueueRetry
import QueueLedger
import ReceiptIndex
import ChangePlanner
import MetaBudget
import FailureOrigin
import FrameApproval
import ColumnShape
import GrantPresentation
import BundleSeal
import DisclosureCut
import IdentityIndex
import RunnerLedger
import DiagnosticReplay
import ArchiveReplay
import DeleteFence
import FrameSelectors
import FilteredLanding
import LandingGroup
import ReadDecision
import RecoveryReply
import RetractionRange
import PurgeInventory
import QueueAllocation
import SymbolPages
import WireCapacity
import FirstLanding
import EpochOwner
import QueueRoute
import ArchiveOracle
import CheckResolution
import ReceiptOracle
import AuthorityRoster
import EvidenceOracle
import HeadTransition
import TreeSplice
import AuthenticatedFile
import PageAdmission
import LookupOracle
import LargeRecords
import ArchiveProvenance
import PackAttempts
import OrphanAdmission
import RedactionAuthority
import TrainInputs
import NestedNames
import SubmitJoin
import TreeCatalog
import MixedOracle
/- Executable composition checks above the wire schema tests. The
   primitive table must cover each full message and agree on duplicates. -/
namespace Wvn.RefinementOracle
open OracleArgs OracleCbor
open MixedOracle (Observation primitive observation coherent)

def tree : Value → Option TreeCatalog.Source
  | .array [.nat alg,.bytes raw] => some (alg,raw)
  | _ => none

def sizes (s : TreeExpansion.Size) : Value :=
  .array [.nat s.files,.nat s.dirs,.nat s.span,.nat s.charged]

def census (xs : List TreeCatalog.Source) (rows : List Observation) :=
  if coherent rows then (TreeCatalog.result (primitive rows) xs).map sizes else none

def owner : Value → Option EntityRing.Owner
  | .array [.nat k,name] => return ⟨k,← EvidenceOracle.text name⟩
  | _ => none

def entity : Value → Option EntityRing.Entity
  | .array [who,keys,.flag revoked,.flag admin] =>
    return ⟨← owner who,← vector LookupOracle.target keys,revoked,admin⟩
  | _ => none

def registry : Value → Option EntityRing.Registry
  | .array [items,history] =>
    return ⟨← vector entity items,← vector LookupOracle.target history⟩
  | _ => none

def rotation : Value → Option EntityRing.Rotation
  | .array [who,extra,retire] =>
    return ⟨← owner who,← optional LookupOracle.target extra,← optional LookupOracle.target retire⟩
  | _ => none

def publication : Value → Option PublicationHeads.Offer
  | .array [expected,parents,.nat revision,.flag reconcile] =>
    return ⟨← numbers expected,← numbers parents,revision,reconcile⟩
  | _ => none

def signedAttempt : Value → Option QueueBinding.Attempt
  | .array [x,.bytes lease,history] => return ⟨← QueueOracle.report x,lease,← vector BoundaryOracle.prior history⟩
  | _ => none

def upload : Value → Option PackAttempts.Op
  | .array [.nat 0,.bytes key] => return .start (← WireCbor.utf8 key)
  | .array [.nat 1] => some .finish
  | .array [.nat 2] => some .timeout
  | .array [.nat 3] => some .stop
  | .array [.nat 4,.nat e] => some (.failover e)
  | _ => none

def recovered : Option ErasureReplay.Lookup → Value
  | some .present => .nat 0
  | some .contentRedacted => .nat 1
  | _ => .null

def reader (repo : String) : Value → Option (EvidenceClosure.Reader × SignatureBinding.Verify)
  | .array [live,removed,observations,decode,.bytes gear,uses] => do
    guard (gear.size = 2048)
    let obs ← vector MixedOracle.observation observations
    let samples ← vector LookupOracle.sample decode
    let signatures ← vector EvidenceOracle.useRecord uses
    let tombstones ← vector LookupOracle.target removed
    let inputs ← vector LookupOracle.sourcePack live
    let hash := primitive obs
    guard (coherent obs && LookupOracle.consistent samples)
    let ps ← PackLookup.catalog hash repo inputs
    guard ((ps.map CatalogFrame.Pack.key).Nodup)
    return (⟨hash,LookupOracle.codec samples,FastCDC.table gear,ps,tombstones⟩,
      ReceiptOracle.table signatures)
  | _ => none

def optionalReader (source : Value) : Option EvidenceClosure.Reader :=
  match source with
  | .null => some (EvidenceClosure.Reader.mk (primitive []) (LookupOracle.codec [])
      (FastCDC.table ByteArray.empty) [] [])
  | .array [repo,table] => do pure (← reader (← EvidenceOracle.text repo) table).1
  | _ => none

def qualification : Value → Option QualificationEvidence.Context
  | .array [.nat now,enrollments,trees,.nat gen,.nat narrow,.nat parity] =>
    return ⟨now,← vector ReceiptOracle.grant enrollments,← vector LookupOracle.target trees,
      gen,narrow,parity⟩
  | _ => none

def given : Value → Option ConfiguredCheck.Evidence
  | .array [.bytes raw,.nat narrow,.nat parity,a,b,c] =>
    return ⟨← QualificationEvidence.row raw,narrow,parity,
      ← ReceiptOracle.entry a,← ReceiptOracle.entry b,← ReceiptOracle.entry c⟩
  | _ => none

def decision : Value → Option ConfiguredCheck.Decision
  | .array [repo,check,key,snap,trees,q] => do
    let s ← ReceiptOracle.snapshot snap
    guard s.qualified.isEmpty
    return ⟨← EvidenceOracle.text repo,← EvidenceOracle.text check,← LookupOracle.target key,s,
      ← vector LookupOracle.target trees,← optional given q⟩
  | _ => none

def probe : Value → Option BisectResolution.Probe
  | .array [policy,cfg,es] => return ⟨← LookupOracle.target policy,← decision cfg,
    ← vector ReceiptOracle.entry es⟩
  | _ => none

def runnerFacts : Value → Option RunnerPrefix.Log
  | .array [.nat i,.nat t,.bytes bs] => RunnerPrefix.extract i t bs
  | _ => none

def eligibility (xs : RunnerPrefix.Log) : Value → Option Value
  | .array [.nat i,.nat j,grant] => do
    let e ← ReceiptOracle.grant grant
    return .array [.flag (RunnerPrefix.live xs i e),.flag (RunnerPrefix.live xs j e),
                   .flag (RunnerPrefix.reuse xs i j e)]
  | _ => none

-- One uniform run or explicit row lengths per column. A run lets the
-- test transport exercise both sides of the 65,536-count boundary.
def lengths : Value → Option (List Nat)
  | .array [.flag true,.nat count,.nat cost] => do
    guard (count ≤ 65537)
    return List.replicate count cost
  | values => vector nat values

def changeCosts : Value → Option (List Nat)
  | .array [.flag true,.nat count,.nat cost] => do
    guard (count ≤ 1048577)
    return List.replicate count cost
  | values => vector nat values

def inventorySizes : Value → Option (List Nat)
  | .array [.flag false,init,.nat n,.nat w] => do
    let first ← vector nat init
    guard (first.length + n ≤ 65537)
    return first ++ List.replicate n w
  | x => lengths x

def inventoryPage : Value → Option MetaBudget.Costs
  | .array [p,e,r] => return ⟨← inventorySizes p,← inventorySizes e,← inventorySizes r⟩
  | _ => none

def projectionCost : Value → Option ProjectionBudget.Cell
  | .array [repo,.nat n] => return ⟨← optional EvidenceOracle.text repo,n⟩
  | _ => none

def masses : Value → Option PageAdmission.Slice
  | .array [a,b] => do return (← lengths a,← lengths b)
  | _ => none

def releaseCtx : Value → Option ReleasePromotion.Context
  | .array [.nat t,.nat g,live,policy] =>
    return ⟨t,g,← vector ReceiptOracle.grant live,← LookupOracle.target policy⟩
  | _ => none

def job : Value → Option ReleasePromotion.Job
  | .array [cfg,e] => return (← decision cfg,← ReceiptOracle.entry e)
  | _ => none

def lane : Value → Option LaneScope.Check
  | .array [.flag strict,.flag narrow,.flag qualified,rules] =>
    return ⟨strict,narrow,qualified,← vector EvidenceOracle.text rules⟩
  | _ => none

def strings (xs : List String) : Value := .array (xs.map (fun x => .bytes x.toUTF8))

def retraction : Value → Option (ByteArray × List SequenceWire.Digest)
  | .array [.bytes raw,scopes] => return (raw,← vector LookupOracle.target scopes)
  | _ => none

def ownerKey : Value → Option (SequenceWire.Digest × WireCbor.Data)
  | .array [kid,vk] => return (← LookupOracle.target kid,← EvidenceOracle.resolve vk)
  | _ => none

def holder : Value → Option WaiverEvidence.Owner
  | .array [name,.flag human,roles,keys] => return ⟨← EvidenceOracle.text name,human,
      ← vector nat roles,← vector ownerKey keys⟩
  | _ => none

def waiver : Value → Option WaiverEvidence.Cut
  | .array [.nat epoch,.nat now,repo,branch,tip,old,next,revision,holders] =>
    return ⟨epoch,now,← EvidenceOracle.text repo,← EvidenceOracle.text branch,
      ← optional LookupOracle.target tip,← LookupOracle.target old,← LookupOracle.target next,
      ← LookupOracle.target revision,← vector holder holders⟩
  | _ => none

def principal : Value → Option (String × SequenceWire.Digest)
  | .array [s,d] => return (← EvidenceOracle.text s,← LookupOracle.target d)
  | _ => none

def approvalContext : Value → Option ApprovalAuthority.Cut
  | .array [live,actors,roles,keys,known,allowed,.flag human,.flag separate] =>
    return ⟨← DelegationOracle.cut live,← vector EvidenceOracle.scope actors,
      ← vector DelegationOracle.root roles,← vector principal keys,← vector ownerKey known,
      ← vector nat allowed,human,separate⟩
  | _ => none

def approvalTarget : Value → Option ApprovalAuthority.Target
  | .array [repo,change,rev,root,baseTree,actor,sponsor,thread,.nat created] =>
    return ⟨← EvidenceOracle.text repo,← EvidenceOracle.text change,← LookupOracle.target rev,
      ← LookupOracle.target root,← optional LookupOracle.target baseTree,← EvidenceOracle.text actor,
      ← EvidenceOracle.text sponsor,← EvidenceOracle.text thread,created⟩
  | _ => none

def disclosure (nested : Bool) (raw name : ByteArray) (keys points : Value) : Option Value := do
  let obs ← vector MixedOracle.observation points
  let seedList ← vector MixedOracle.seed keys
  let selected ← WireCbor.utf8 name
  let r := if name.size = 0 then none else some selected
  let valid := r.all (fun s => RepoPath.segment s &&
    (seedList.lookup s).any (fun b => b.size == 32))
  let allowed := coherent obs && valid &&
    (seedList.map Prod.fst).eraseDups.length == seedList.length
  let packet := if allowed then ScopeDisclosure.packet (primitive obs) r seedList raw else none
  if !nested then return .flag packet.isSome
  let some repo := r | return .null
  let some slots := packet | return .null
  return .flag (NestedNames.names repo slots)

def session : Value → Option SubmitGrant.Session
  | .array [id,.nat epoch,.nat born,.nat expires,.nat now,held,heads] => do
    return ⟨← EvidenceOracle.text id,epoch,born,expires,now,
      ← vector EvidenceOracle.text held,← vector LookupOracle.target heads⟩
  | _ => none

def standalone : Value → Option SubmitCatalog.Inputs
  | .array [.nat writer,packs,raws,tombstones,points,compressed,.bytes gear] => do
    guard (gear.size = 2048)
    let obs ← vector MixedOracle.observation points
    let samples ← vector LookupOracle.sample compressed
    guard (coherent obs && LookupOracle.consistent samples)
    return ⟨primitive obs,LookupOracle.codec samples,FastCDC.table gear,
      ← vector LookupOracle.target tombstones,writer,← vector LookupOracle.sourcePack packs,
      ← vector bytes raws⟩
  | _ => none

def ids (chain : List DelegatedGrant.Grant) :=
  chain.map fun g => Value.bytes ⟨g.id.toArray⟩

def priorJob : Value → Option ColdJob.Prior
  | .array [.nat i,.nat e,d] => return (i,e,← EvidenceOracle.resolve d)
  | _ => none

def issuerOwner : Value → Option (SequenceWire.Digest × String)
  | .array [kid,name] => return (← LookupOracle.target kid,← EvidenceOracle.text name)
  | _ => none

def writerCut : List Value → Option CallerGrant.WriterCut
  | [] => some {}
  | [.array [.flag autoEnqueue,.nat origin,status,heads]] => do
    let prior ← match status with
      | .null => some none
      | .nat n => some (some n)
      | _ => none
    return ⟨autoEnqueue,origin,prior,← vector LookupOracle.target heads⟩
  | _ => none

def callerContext : Value → Option CallerGrant.Context
  | .array (cut::writer::.flag autoLand::.flag reconcile::owners::extra) => do
    let es ← vector issuerOwner owners
    guard ((es.map Prod.fst).Nodup)
    return ⟨← approvalContext cut,← EvidenceOracle.text writer,autoLand,reconcile,es,← writerCut extra⟩
  | _ => none

def authorization (s : CallerGrant.Context) (entry : ByteArray)
    (uses : List EvidenceOracle.SignatureUse) : Value :=
  match CallerGrant.check s (ReceiptOracle.table uses) entry with
  | none => .null
  | some (q,p) =>
    let (kind,chain) := match p with
      | .direct _ => (0,[])
      | .delegated gs => (1,gs)
      | .autonomous => (2,[])
    let slots := (CallerGrant.reads s q p).eraseDups
    .array [.nat kind,.nat q.verb,.array (ids chain),.nat slots.length]

def existing : Value → Option SubmitJoin.Context
  | .array [uploadView,view,known,published,prior,newTrees,landed] => do
    return ⟨← session uploadView,← callerContext view,← vector LookupOracle.target known,
      ← vector LookupOracle.target published,← vector LookupOracle.target prior,← vector LookupOracle.target newTrees,
      ← vector LookupOracle.target landed⟩
  | _ => none

def submit (req entry : ByteArray) (inputs history : Value) (rows : List Value) : Option (List Value) := do
  let i ← standalone inputs
  let c ← existing history
  let uses ← rows.mapM EvidenceOracle.useRecord
  let grants ← SubmitJoin.issue i c (ReceiptOracle.table uses) req entry
  return ids grants

theorem submitLinks (ok : submit req entry sources history rows = some tokens) :
    ∃ i c uses grants, standalone sources = some i ∧ existing history = some c ∧
      rows.mapM EvidenceOracle.useRecord = some uses ∧
      SubmitJoin.issue i c (ReceiptOracle.table uses) req entry = some grants ∧
      tokens = ids grants ∧ ∃ e q proof, SubmitJoin.resolve i c req entry = some e ∧
        CallerGrant.check (SubmitJoin.caller c e) (ReceiptOracle.table uses) entry = some (q,proof) ∧
        SubmitJoin.access c e proof = some grants := by
  simp [submit,Option.bind_eq_some_iff] at ok
  obtain ⟨i,physical,c,prefixState,uses,seen,grants,valid,rfl⟩ := ok
  exact ⟨i,c,uses,grants,physical,prefixState,seen,valid,rfl,SubmitJoin.authorized valid⟩

def book : Option QueueBook.State → Value
  | none => .null
  | some state => .array [.nat state.high,strings (QueueBook.names state.queue),
      strings state.withdrawn,strings state.repair]

def atSlot : Value → Option CheckResolution.Row
  | .array [.nat i,.nat j,e] => return ⟨(i,j),← ReceiptOracle.entry e⟩
  | _ => none

def qualificationAt : Value → Option CheckResolution.Proof
  | .array [.nat i,.nat j,.bytes raw,a,b,c] =>
    return ⟨(i,j),raw,← atSlot a,← atSlot b,← atSlot c⟩
  | _ => none

def releaseLocation : Value → Option ReleasePrefix.Location
  | .array [.nat i,.nat j,proof] => return ⟨(i,j),← optional qualificationAt proof⟩
  | _ => none

def candidateAt : Value → Option QualifiedLanding.Candidate
  | .array [scope,base,row,qual] =>
    return ⟨← LookupOracle.target scope,← LookupOracle.target base,← atSlot row,
      ← optional qualificationAt qual⟩
  | _ => none

def checkAt : Value → Option CheckResolution.Context
  | .array [repo,id,pol,.nat t,cand,sco,base,rel,trees] =>
    return ⟨← EvidenceOracle.text repo,← EvidenceOracle.text id,← LookupOracle.target pol,t,
      ← LookupOracle.target cand,← LookupOracle.target sco,← LookupOracle.target base,
      ← LookupOracle.target rel,← vector LookupOracle.target trees⟩
  | _ => none

def readHost : Value → Option ReadLease.Local
  | .array [.nat start,.nat len,.nat epoch,.flag halted] =>
    return ⟨start,len,epoch,halted⟩
  | _ => none

def probeResult : Value → Option ReadDecision.Result
  | .array [host,.nat len,.nat ep] => return .absent (← readHost host) len ep
  | .nat 1 => some .occupied
  | .nat 2 => some .failed
  | _ => none

def branchAt : Value → Option (LandingGroup.Branch × LandingGroup.Tip)
  | .array [branch,rev,policy] => return (← EvidenceOracle.scope branch,
      ⟨← LookupOracle.target rev,← LookupOracle.target policy⟩)
  | _ => none

def tipOf (tip : Option LandingGroup.Tip) : Value :=
  match tip with
  | none => .null
  | some x => .array [.array [.nat x.revision.alg,.bytes x.revision.bytes],
    .array [.nat x.policy.alg,.bytes x.policy.bytes]]

def fpSample : Value → Option FootprintWire.Sample
  | .array [r,w] => return (← vector bytes r,← vector bytes w)
  | _ => none

def fpRow : Value → Option (List WireCbor.Data × List FootprintWire.Sample)
  | .array [slots,keys] => return (← vector EvidenceOracle.resolve slots,← vector fpSample keys)
  | _ => none

def deleteEvent : Value → Option DeleteLedger.Event
  | .array pins => return .start (← vector nat (.array pins))
  | .nat 0 => some (.erased true)
  | .nat 1 => some .absent
  | .nat 2 => some .uncertain
  | .nat 3 => some (.erased false)
  | .nat 4 => some .crash
  | .bytes record => return .finish (← RecordCbor.decode record)
  | _ => none

def deleteTarget (v : Value) := (OracleArgs.bytes v).bind fun b =>
  (RecordCbor.decode b).bind DeleteRecords.read

def oldDelete (v : Value) : Option (DeleteRecords.Target × String) := do
  let e ← RecordCbor.decode (← OracleArgs.bytes v)
  let q ← DeleteRecords.parse e
  return (q.target,q.id)

def purgeJob : Value → Option PurgeCycle.Job
  | .array [.bytes raw,.flag live,events] =>
    return ⟨← RecordCbor.decode raw,live,← vector deleteEvent events⟩
  | _ => none

def seedEvent (repo : String) : Value → Option SeedVolume.Event
  | .bytes raw => SeedVolume.entry repo raw
  | .array [.nat l,.nat n] => do
    guard (l < LogBounds.M ∧ n < LogBounds.M)
    return .traffic ⟨l,n⟩
  | .null => some .seed
  | _ => none

def archiveRow (repo : String) : Value → Option (ByteArray × List ArchiveDirectory.Listing)
  | .array [.bytes raw,rows] => return (raw,← ArchiveOracle.directory repo rows)
  | _ => none

def erasedAt : Value → Option (SequenceWire.Digest × Nat)
  | .array [d,.nat n] => return (← LookupOracle.target d,n)
  | _ => none

def region : Value → Option MergeSearch.Region
  | .array [.nat i,.nat k,.nat p,.flag top,.flag wildcard,.flag prior,.bytes before,
      .bytes lhs,.bytes rhs] =>
    some ⟨i,k,p,top,wildcard,prior,before,lhs,rhs⟩
  | _ => none

def runnerEvent : Value → Option RunnerLedger.Event
  | .array [.nat 6,o] => return .invoke (← TrainInputs.origin o)
  | .array [.nat 7] => some .crash
  | x => return .message (← TrainInputs.event x)

def journalIdentity : IdentityHistory.Event → Value
  | (.entity s,.allocation) => .array [.nat 0,.bytes s.toUTF8]
  | (.key k,.allocation) => .array [.nat 1,.array [.nat k.alg,.bytes k.bytes]]
  | (.token id,.presented bs) => .array [.nat 2,.bytes ⟨id.toArray⟩,.bytes bs]
  | (.release s,.allocation) => .array [.nat 3,.bytes s.toUTF8]
  | (.group s,.groupAt n) => .array [.nat 4,.bytes s.toUTF8,.nat n]
  | (.pack s,.allocation) => .array [.nat 5,.bytes s.toUTF8]
  | _ => .null

def trailFact : Value → Option ApprovalTrail.Fact
  | .array [d] => return .land (← LookupOracle.target d)
  | .array [d,parents,credit] => do
    let person ← match credit with
      | .null => some none
      | .array [actor,sponsor,thread] => do
        pure (some (ApprovalTrail.Author.mk (← EvidenceOracle.text actor)
          (← EvidenceOracle.text sponsor) (← EvidenceOracle.text thread)))
      | _ => none
    return .publish (← LookupOracle.target d) (← vector LookupOracle.target parents) person
  | _ => none

def inventoryPlan : Value → Option (ProjectionProduct.Filter × List BundleInventory.Page)
  | .array [scope,blocks] => do
    let key ← optional EvidenceOracle.text scope
    let data ← vector bytes blocks
    return (key,← data.mapM InventoryCut.page)
  | _ => none

def admissionFrame : Value → Option AdmissionView.Frame
  | .array [src,live,observations,uses,reg,signers,settled,plans] => do
    let keys ← vector BoundaryOracle.keyInput live
    let obs ← vector observation observations
    guard (coherent obs)
    let calls ← vector EvidenceOracle.useRecord uses
    let people ← vector (fun val => match val with
      | .array [vk,p] => do EvidenceOracle.signer (← EvidenceOracle.resolve vk) p
      | _ => none) signers
    let rs ← vector (fun val => match val with
      | .array [d,.bytes raw] => do return (← LookupOracle.target d,raw)
      | _ => none) settled
    guard ((rs.map Prod.fst).Nodup)
    return ⟨← MixedOracle.input src,fun n kid => BoundaryOracle.disc n kid keys,
      primitive obs,ReceiptOracle.table calls,← registry reg,people,
      fun d => rs.lookup d,← vector inventoryPlan plans⟩
  | _ => none

def opening : Value → Option (LandingGroup.Branch × DependencyCut.Opening)
  | .array [repo,br,sources,ids,affected,frames] => do
    let r ← EvidenceOracle.text repo
    let (src,_) ← reader r sources
    let raw ← vector bytes frames
    match ok : CheckHistory.read 0 raw with
    | none => none
    | some h => return ((r,← EvidenceOracle.text br),⟨src,← vector LookupOracle.target ids,
        ← vector LookupOracle.target affected,raw,h,ok⟩)
  | _ => none

def availability (n : Nat) : Value → Option Bool
  | .array [stamps,.flag removed,.flag live] =>
    do RevertEvidence.disposition n (← numbers stamps) removed live
  | _ => none

def queueRole : Value → Option (AuthorityPrefix.Permission × Bool)
  | .array [scope,who,.nat k,.flag active] => do
    guard (k < 6)
    return ((← optional EvidenceOracle.text scope, ← EvidenceOracle.text who,k),active)
  | _ => none

def classification : Value → Option (List UInt8 × RevertShape.Result)
  | .array [.bytes step,.flag full,.flag clean,.flag fixed] => do
    let v := RevertShape.Result.mk full clean fixed
    guard (RevertShape.valid v)
    return (step.data.toList,v)
  | _ => none

-- Probe a single retraction after an unretracted branch prefix. Replay
-- both indices from the same signed snapshots. Cross-check the dependency
-- result by reconstructing the removal directly from immutable Trees.
def archived (src : DependencyCut.Opening) (n : Nat) (change : String) : Option Value := do
  let [e] := (← src.history[n]?).slots | none
  let w ← LandingGroup.unpack e
  let prior := (src.history.take n).flatMap CheckHistory.Block.slots
  let v ← DependencyCut.classify src n prior e
  let ledger ← DependencyCut.capture n [(w.branch,src)] prior e
  let s ← LogReplay.replay (ReleaseLineage.advance w.branch) ReleaseLineage.empty prior
  let previous ← LogReplay.replay (DependencyCut.advance [] w.branch) ReleaseLineage.empty prior
  let deps ← DependencyCut.advance ledger w.branch previous e
  let release ← ReleaseLineage.advance w.branch s e
  let positions := QueueCohort.positions ((prior ++ [e]).filterMap LandingGroup.unpack)
  let eligible := QueueLineage.eligible (positions.map (QueueLanding.mark [])) w.branch.1 w.branch.2 change
  let binding ← RevertPoint.clause e
  let span := ReleaseLineage.interval s binding
  let tip ← v.during.getLast?
  let fix := decide (span.getLast? ≠ some binding.start) && RevertPoint.rollback tip v.after
  let removed := if !fix && RevertPoint.rollback v.before v.after then span else [binding.start]
  let raw ← JournalCbor.encodeAt 32 e
  let direct := ReleaseLineage.publish s removed (w.rows.map fun row => (row.revision,raw))
  return .array [.flag v.result.rollback,.flag v.result.inverse,.flag v.result.forward,
    .flag (eligible release.live), .flag (eligible deps.live),.flag (eligible direct.live)]

def authorizedFrame : Value → Option AuthorizedView.Frame
  | .array (.bytes raw::observations::uses::items::plans::extra) => do
    let obs ← vector observation observations
    guard (coherent obs)
    let calls ← vector EvidenceOracle.useRecord uses
    let members ← vector (fun val => match val with
      | .array [d,.nat kind,.bytes body] => do return ((← LookupOracle.target d,kind),body)
      | _ => none) items
    guard ((members.map Prod.fst).Nodup)
    return ⟨raw,primitive obs,ReceiptOracle.table calls,fun d k => members.lookup (d,k),
      ← vector inventoryPlan plans,← extra.mapM opening⟩
  | _ => none

def authorityResult (t : AuthorizedView.State) : Value :=
  let keys := t.book.keys.mergeSort (fun a b =>
    if a.kid.alg = b.kid.alg then decide (a.kid.bytes.toList ≤ b.kid.bytes.toList)
    else decide (a.kid.alg < b.kid.alg))
  let roster := t.view.inventory.repos.mergeSort (fun a b => decide (a ≤ b))
  let actors := keys.map (fun k => Value.array [.nat k.kid.alg,.bytes k.kid.bytes,
    .bytes k.who.name.toUTF8,.flag (t.book.active k)])
  let time := t.view.cursor.log
  .array [.nat time.len,.nat time.epoch,.nat time.clock,
    (t.view.node.map (fun n => .bytes n.toUTF8)).getD .null,.array actors,
    .array (roster.map (fun n => .bytes n.toUTF8)),.nat t.attempts.sent.length,
    .nat t.attempts.closed.length,.nat t.view.inventory.packs.length,
    .nat t.view.inventory.tombs.length,.nat t.view.inventory.refs.length]

def passedId : Value → Option (SequenceWire.Digest × String)
  | .array [key,name] => return (← LookupOracle.target key,← EvidenceOracle.text name)
  | _ => none

def openCheck : Value → Option (SequenceWire.Digest × ByteArray)
  | .array [id,.bytes raw] => return (← LookupOracle.target id,raw)
  | _ => none

def configAt (hash : EntryMerkle.Hash) (src : Nat × ByteArray) : Option BranchProtection.Policy := do
  return (← MemberInput.identify hash src.1 13 src.2,← PolicyConfiguration.read src.2)

def queueBlock : Value → Option QueueCut.Block
  | .array [exits,fresh,lands] => do
    let es ← (← vector bytes exits).mapM QueueAuthority.readExit
    let qs ← (← vector bytes fresh).mapM QueueProjection.enqueued
    let entries ← (← vector bytes lands).mapM QueueProjection.read
    let ws ← entries.mapM LandingGroup.unpack
    guard (ws.isEmpty || LandingGroup.shape ws)
    return ⟨es,qs,QueueCohort.positions ws⟩
  | _ => none

def queueItem (v : Value) : Option EntryMerkle.Item := do
  EntryMerkle.disclose (← QueueProjection.read (← bytes v))

def queueLink : Value → Option QueueOrigin.Link
  | .array [d,b,p] => return ⟨← LookupOracle.target d,← optional LookupOracle.target b,
      ← optional LookupOracle.target p⟩
  | _ => none

-- Keep independent elaboration budgets for the cross-cut decisions.
def mergeInput : Value → Option (Option WireCbor.Data × Option TextLines.Raw)
  | .array [entry,raw] => do
    let x ← OracleArgs.optional EvidenceOracle.resolve entry
    let y ← OracleArgs.optional bytes raw
    return (x,y.map fun b => b.data.toList)
  | _ => none

def crossCut (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 350,[history,.bytes incoming,.nat i,trees,owners,candidates,sources] => do
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .null
    let some p := LogSchemas.parts incoming | return .null
    let some f := CheckedFrame.extract p.head | return .null
    let some w := p.entries[i]?.bind LandingGroup.unpack | return .null
    let some (r,v) := reader w.branch.1 sources | return .null
    let a : QualifiedLanding.Sources := ⟨← vector LookupOracle.target trees,← vector holder owners,
      ← vector candidateAt candidates⟩
    let some d := QualifiedLanding.accept r v h w f a | return .null
    return .array [strings d.original,strings d.proposed,strings d.waived]
  | 351,[.bytes raw,repo,.bytes seed,.nat i,anchor,previous,live,
      .array [.nat len,.nat epoch,.nat clock,tip],observations,use,before,.bytes after] => do
    let r ← EvidenceOracle.text repo
    let keys ← vector BoundaryOracle.keyInput live
    let pre : WriterAuthority.Pre := ⟨← optional EvidenceOracle.text previous,
      fun n kid => BoundaryOracle.disc n kid keys,← LookupOracle.target anchor⟩
    let obs ← vector MixedOracle.observation observations
    let sig ← EvidenceOracle.useRecord use
    let cursor : LogOrder.Cursor := ⟨len,epoch,clock,(← optional LookupOracle.target tip).map CheckedFrame.key⟩
    if !coherent obs then return .null
    let some (q,n) := FilteredAttestation.read (primitive obs) (EvidenceOracle.verify sig)
        pre cursor r seed raw i (← optional bytes before) after | return .null
    return .array [.nat n,.nat q.co.length,.nat q.refs.length]
  | 352,[.nat w,.nat p,.nat e,.nat r,.nat a,.nat b,.nat c] => do
    if w != 65536 && w != 16384 then return .null
    if [p,e,r,a,b,c].any (· ≥ LogBounds.M) then return .null
    let final := InventoryBounds.admit w p e r a b c
    return .array [.nat (InventoryBounds.needed w p e r),(final.map Value.nat).getD .null]
  | 353,[.bytes body] =>
    return .array ((MarkdownGuard.blocks body.toList).map (fun raw => .bytes raw.toByteArray))
  | 353,[.bytes path,.flag driver,.bytes left,.bytes right] =>
    return .flag ((RepoPath.normalized path).any fun p =>
      MarkdownGuard.allowed driver p left.toList right.toList)
  | 354,[.bytes base,.bytes approved,.bytes onto] => do
    let some out := MyersBudget.decision base.toList approved.toList onto.toList | return .null
    return .bytes out.toByteArray
  | 355,[repo,branch,policy,.array [old,approved,prior,projected,candidate],
      nodes,drivers,sources] => do
    let n ← EvidenceOracle.text repo
    let some (r,_) := reader n sources | return .flag false
    let x := CarryAudit.Roots.mk (← optional LookupOracle.target old)
      (← LookupOracle.target approved) (← optional LookupOracle.target prior)
      (← LookupOracle.target projected) (← LookupOracle.target candidate)
    let name ← EvidenceOracle.text branch
    let ids ← vector LookupOracle.target nodes
    let key ← LookupOracle.target policy
    let ps ← vector ResidualOracle.path drivers
    return .flag (CarryAudit.docs r ids x name key ps).isSome
  | 356,[.bytes first,.bytes second,name,roles,.nat k,.flag independent] => do
    let some a := PolicyConfiguration.read first | return .null
    let some b := PolicyConfiguration.read second | return .null
    let branch ← EvidenceOracle.text name
    let rs ← numbers roles
    if k > 1 || rs.any (· > 5) then return .null
    return .flag (PolicyConfiguration.linked a && PolicyConfiguration.linked b &&
      LandingPolicy.authorize a b branch rs k independent)
  | 357,[target,entries] => do
    let b ← EvidenceOracle.scope target
    let some es := vector EvidenceOracle.resolve entries | return .null
    if !es.all (fun e => (LogSchemas.inspect e).isSome) then return .null
    let some s := LogReplay.replay (ReleaseLineage.advance b) ReleaseLineage.empty es | return .null
    let key := fun (k : SequenceWire.Digest) => Value.array [.nat k.alg,.bytes k.bytes]
    return .array [.array (s.sequence.map key),.array (s.live.map fun x => key x.1)]
  | 358,[ids,parents,packets] => do
    let ds ← vector LookupOracle.target ids
    let ps ← vector numbers parents
    let some rows := vector EvidenceOracle.resolve packets | return .null
    if ds.length ≠ ps.length ∨ ¬ ds.Nodup then return .null
    if !ds.all (fun d => RecordCbor.digest d.wire) then return .null
    let some ss := DagReader.recover (DagReader.vertices ps) (DagReader.lookup ds) rows
      | return .null
    return .array (ss.map DerivedOracle.segment)
  | 359,[events,samples] => do
    let obs ← vector observation samples
    if !coherent obs then return .flag false
    let read : Value → Option EffectJournal.Event := fun
      | .array [.nat i,.bytes e,msg] => do
        EffectJournal.read (primitive obs) i e (← optional bytes msg)
      | _ => none
    let some es := vector read events | return .flag false
    return .flag (EffectJournal.replay [] es).isSome
  | 360,[history,entries,branch,before,.bytes after,observations,cfg,item,down,rid,sources] => do
    let bs ← vector bytes history
    let es ← vector EvidenceOracle.resolve entries
    let b ← EvidenceOracle.scope branch
    let base ← optional bytes before
    let obs ← vector observation observations
    let d ← checkAt cfg
    let x ← atSlot item
    let dest ← EvidenceOracle.scope down
    let receipt ← LookupOracle.target rid
    let some h := CheckHistory.read 0 bs | return .null
    let some (r,v) := reader d.repo sources | return .null
    if !coherent obs then return .null
    let some ws := es.mapM LandingGroup.unpack | return .null
    if !LandingGroup.shape ws then return .null
    let some w := ws.find? (fun w => decide (w.branch = b)) | return .null
    let some req := FilteredLanding.request (primitive obs) w base after | return .null
    let find : ConsumerCheck.Need → Option FilteredLanding.Witness := fun n =>
      if n.downstream = dest ∧ n.receipt = receipt ∧ n.checkId = d.checkId then some ⟨r,d,x⟩ else none
    return .flag (FilteredLanding.full req (FilteredLanding.others ws w)
      (FilteredLanding.accepted h v (LandingGroup.group ws w.groupId) d.now find))
  | 361,[.bytes req,.bytes entry,sources,history,.array rows,.array [actors,sponsors,threads]] => do
    let i ← standalone sources
    let c ← existing history
    let uses ← rows.mapM EvidenceOracle.useRecord
    let a : WriterRevision.Credit := ⟨← vector EvidenceOracle.text actors,
      ← vector EvidenceOracle.text sponsors,← vector EvidenceOracle.text threads⟩
    let some b := WriterRevision.apply i c (ReceiptOracle.table uses) req entry a | return .null
    return .array [strings b.actors,strings b.sponsors,strings b.threads]
  | 362,[pages] => do
    let ps ← vector inventoryPage pages
    return .flag (InventoryPlan.accepted ps)
  | 363,[request,others,.nat fixed,.nat w,.nat len,full,localPlan] => do
    let .array [kind,.nat adds,.nat retired] := request | none
    let typ ← match kind with
      | .null => some RewriteAdmission.Rewrite.consolidate
      | .array [.nat t,cs] => RewriteAdmission.Rewrite.redact t <$> numbers cs
      | _ => none
    let siblings ← vector projectionCost others
    let all ← vector inventoryPage full
    let selected ← vector inventoryPage localPlan
    let p : RewriteAdmission.Offer := ⟨typ,adds,retired,fixed,w,len,"r"⟩
    if !siblings.all (fun e => decide (e.scope = some "r" ∨ e.scope = none)) then return .null
    return .flag (RewriteAdmission.ready p siblings ["r"]
      (fun r => if r.isSome then selected else all))
  | 364,[.bytes base,.bytes side] => do
    let a := (TextLines.lines TextLines.lf base.toList).toArray
    let b := (TextLines.lines TextLines.lf side.toList).toArray
    let some ps := PatienceAlignment.matching a b | return .null
    let hs := CanonicalHunks.normalize a b (CanonicalHunks.raw a.size b.size 0 0 ps)
    return .array [.array (ps.map fun (i,j) => .array [.nat i,.nat j]),
      .array (hs.map fun h => .array [.nat h.l,.nat h.r,.nat h.x,.nat h.y])]
  | 365,[branch,gen,cfg,evt,.bytes before,.bytes after,roles,name,nodes,sources] => do
    let e : RegeneratedCut.Evidence := ⟨← EvidenceOracle.text branch,← EvidenceOracle.text gen,
      ← decision cfg,← ReceiptOracle.entry evt⟩
    let some (r,v) := reader e.check.repo sources | return .flag false
    let some a := RegeneratedCut.resolve r v e | return .flag false
    let some p := ResidualOracle.path name | return .flag false
    let some spaces := vector ResidualOracle.manifest nodes | return .flag false
    let some x := (RecordCbor.decode before).bind BonsaiProjection.flatten | return .flag false
    let some y := (RecordCbor.decode after).bind BonsaiProjection.flatten | return .flag false
    let d : ResidualFiles.Diff := ⟨x,y⟩
    let some old := ResidualFiles.regular x p | return .flag false
    let some file := ResidualFiles.regular y p | return .flag false
    let some format := a.policy.format | return .flag false
    let some graphs := LockGraphs.read (LockGraphs.resolve r) a.record.members p | return .flag false
    let cut : ResidualPlan.Lock := ⟨p,old,file,spaces,graphs⟩
    let some roots := (← vector bytes roles).mapM (fun bs => (RecordCbor.decode bs).bind BonsaiProjection.flatten) | return .flag false
    return .flag (LockGraphs.treeBindings r.removed (roots ++ [y]) cut &&
      CarryAudit.unchanged d && RegeneratedCut.covers a p file &&
      ResidualPlan.proves d format p old file cut)
  | 366,[repo,entries,name] => do
    let r ← EvidenceOracle.text repo
    let some p := ResidualOracle.path name | return .null
    let xs ← vector bytes entries
    let some ds := xs.mapM RecordCbor.decode | return .null
    if !(ds.all fun d => (LogSchemas.inspect d).isSome) then return .null
    let some facts := TierThree.notes r ds | return .null
    return .nat (match TierThree.decidePath facts p with
      | .excluded => 0
      | .missingBinding => 1
      | .eligible => 2)
  | 367,[.nat n,.nat prev,.flag long,.flag hidden,.nat now,.flag admin,.bytes raw] => do
    let some (.array rows) := RecordCbor.decode raw | return .null
    let some xs := rows.mapM (ScopeDisclosure.parse rows.length) | return .null
    let cur : FilteredClock.Cursor := ⟨⟨n,prev,long⟩,hidden⟩
    let some u := FilteredClock.project cur now xs admin | return .null
    return .array [.nat u.prior.len,.nat u.prior.clock,.flag u.prior.long,.flag u.hidden]
  | 368,[.nat tag,repo,key,sources] => do
    let name ← EvidenceOracle.text repo
    let d ← LookupOracle.target key
    let some (r,_) := reader name sources | return .null
    match tag with
    | 0 =>
      let some ks := EvidenceClosure.logFile r (some d) | return .null
      let n := (EvidenceClosure.counted ks.eraseDups).length
      return if n ≤ 4096 then .nat n else .null
    | 1 =>
      return .flag (SubmitClosure.traceValue r d)
    | 2 =>
      return .flag ((EvidenceClosure.opened r d 12).any (ReceiptCut.environment r))
    | 3 =>
      return .flag ((EvidenceClosure.opened r d 7).any (SubmitClosure.intent r))
    | _ => return .null
  | 369,[history,.nat ordinal,.bytes raw,.nat i,sources] => do
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .null
    let some e := RecordCbor.decode raw | return .null
    let some w := LandingGroup.unpack e | return .null
    let some x := w.rows[i]? | return .null
    let some blk := h[ordinal]? | return .null
    if !(blk.slots.any fun d => (PairedApproval.original d).any
      (RecordEquality.same 32 x.envelope)) then return .null
    let some (r,_) := reader w.branch.1 sources | return .null
    let some separate := ApprovalTrail.check r h ordinal x | return .null
    return .flag separate
  | 369,[.bytes raw,.nat count,credits,target] => do
    let some d := RecordCbor.decode raw | return .null
    if !SignedRecords.approval d then return .null
    let some a := ApprovalAuthority.parse d | return .null
    let xs ← vector trailFact credits
    let head ← LookupOracle.target target
    if count > xs.length || !ApprovalTrail.validate a (xs.take count) xs head then return .null
    return .flag (ApprovalTrail.independent a xs)
  | 370,[history,repo,nodes,targets,sources] => do
    let name ← EvidenceOracle.text repo
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .null
    let ts ← vector LookupOracle.target nodes
    let ids ← vector LookupOracle.target targets
    let some (r,_) := reader name sources | return .null
    return .flag (PolicyArchive.preflight r name h ts ids).isSome
  | 371,[roster,.bytes raw,plans] => do
    let rs ← vector EvidenceOracle.text roster
    let some x := InventoryCut.source raw | return .null
    let some views := vector inventoryPlan plans | return .null
    return .flag (InventoryCut.admitted ⟨rs,x,views⟩)
  | 372,[entries,samples,.array [.nat count,.flag bytesOk,cached]] => do
    let obs ← vector observation samples
    if !coherent obs then return .null
    let frame : Value → Option EffectBatch.Frame := fun
      | .array [.nat i,slots] => do
        let read : Value → Option EffectJournal.Event := fun
          | .array [.bytes e,msg] => do
            EffectJournal.read (primitive obs) i e (← optional bytes msg)
          | _ => none
        return (i,← vector read slots)
      | _ => none
    let some fs := vector frame entries | return .null
    let projected := LogReplay.replay EffectBatch.commit EffectBatch.start
    let seed := (vector frame cached).bind projected
    let cp : LogReplay.Snapshot EffectBatch.State :=
      ⟨count,seed.getD EffectBatch.start,bytesOk && seed.isSome⟩
    let usable := cp.bytesOK && count ≤ fs.length &&
      decide (projected (fs.take count) = some cp.value)
    let out := LogReplay.checkedRestore EffectBatch.commit EffectBatch.start fs cp
    return .array [.flag usable,.flag out.isSome]
  | 373,[anchor,frames] => do
    let id ← LookupOracle.target anchor
    let some fs := vector admissionFrame frames | return .null
    let some t := LogReplay.replay (AdmissionView.step id) AdmissionView.empty fs | return .null
    let x := t.inventory
    return .array [.nat t.cursor.log.len,.nat x.repos.length,.nat x.packs.length,
      .nat x.tombs.length,.nat x.refs.length,.nat t.jobs.prior.length]
  | 374,[.bytes base,.bytes side,.nat budget] => do
    let a := (TextLines.lines TextLines.lf base.toList).toArray
    let b := (TextLines.lines TextLines.lf side.toList).toArray
    let some (ps,left) := MyersBudget.matching a b budget | return .null
    return .array [.nat left,.array (ps.map fun (i,j) => .array [.nat i,.nat j])]
  | 374,[.bytes base,.bytes approved,.bytes onto,.nat budget] => do
    let some (out,left) := MyersBudget.merge base.toList approved.toList onto.toList budget
      | return .null
    return .array [.nat left,.bytes ⟨out.toArray⟩]
  | 375,[.bytes raw,.bytes settings] => do
    let some (.array ds) := RecordCbor.decode settings | return .null
    return .flag (PolicySource.agrees raw ds)
  | 376,[anchor,frames] => do
    let id ← LookupOracle.target anchor
    let some fs := vector authorizedFrame frames | return .null
    let some t := LogReplay.replay (AuthorizedView.step id) {} fs | return .null
    return (authorityResult t)
  | 377,[history,.bytes event,nodes,impacted,sources] => do
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .flag false
    let some e := RecordCbor.decode event | return .flag false
    let some w := LandingGroup.unpack e | return .flag false
    let some (r,_) := reader w.branch.1 sources | return .flag false
    let ids ← vector LookupOracle.target nodes
    let some ts := SubmitCatalog.trees r ids | return .flag false
    let affected ← vector LookupOracle.target impacted
    let some cut := RevertEvidence.atCut w.branch.1 h.length h | return .flag false
    return .flag (RevertPoint.check r cut ts h e affected).isSome
  | 377,[evidence,.nat n,change] => do
    let some (_,src) := opening evidence | return .null
    return (archived src n (← EvidenceOracle.text change)).getD .null
  | 377,[.bytes original,entries,.bytes out,source] => do
    let some prior := (RecordCbor.decode original).bind BonsaiProjection.flatten | return .null
    let some final := (RecordCbor.decode out).bind BonsaiProjection.flatten | return .null
    let rows ← vector bytes entries
    let some span := rows.mapM (fun bs => (RecordCbor.decode bs).bind BonsaiProjection.flatten)
      | return .null
    return .flag (RevertPoint.restored (← optionalReader source) ⟨0,[]⟩ prior final span (1 < span.length))
  | 378,[history,origin,.bytes raw,.nat i,nodes,sources] => do
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .flag false
    let some e := RecordCbor.decode raw | return .flag false
    let some w := LandingGroup.unpack e | return .flag false
    let some x := w.rows[i]? | return .flag false
    let some (r,_) := reader w.branch.1 sources | return .flag false
    let ids ← vector LookupOracle.target nodes
    let some ts := SubmitCatalog.trees r ids | return .flag false
    let mode ← optional nat origin
    let ok := mode.elim (ReviewHistory.inForce h h.length x) (fun n => ReviewHistory.admitted h n x)
    return .flag (ok &&
      (ReviewHistory.configured r ts x.approval).isSome)
  | 378,[.bytes signed,.nat atVote,.nat ordinal,.nat clock,.bytes entry] => do
    let some v@(.array [.bytes bs,_,_]) := RecordCbor.decode signed | return .null
    let some a := (RecordCbor.decode bs).bind ApprovalAuthority.parse | return .null
    let some who := ReviewHistory.reviewer v | return .null
    let some d := RecordCbor.decode entry | return .null
    if !SignedRecords.signedApproval v || (LogSchemas.inspect d).isNone then return .null
    return .flag (ReviewHistory.allowed a who atVote ordinal clock d)
  | 379,[repo,pre,edits,post] => do
    let r ← EvidenceOracle.text repo
    let some q := (← vector bytes pre).mapM QueueProjection.enqueued | return .null
    let some es := (← vector bytes edits).mapM QueueAuthority.readExit | return .null
    let some xs := (← vector bytes post).mapM QueueProjection.enqueued | return .null
    let b : QueueCut.Block := ⟨es,xs,[]⟩
    let s : QueueCut.State := ⟨q,q,[]⟩
    let wanted := QueueCut.view r (QueueCut.apply s b)
    let localResult := QueueCut.filtered (QueueCut.view r s) (QueueCut.scope r b)
    return .array [.flag (QueueCut.guardAt (primitive []) s b),
      .flag (decide (localResult = wanted)),.nat (QueueCut.history r localResult),
      .array (localResult.live.map fun x => .array [.nat x.number,.bytes x.expected.bytes])]
  | 380,[repo,id',candidates,sources] => do
    let name ← EvidenceOracle.text repo
    let key ← LookupOracle.target id'
    let rows ← vector LookupOracle.target candidates
    let some (r,_) := reader name sources | return .null
    return .array [.flag (EnvironmentMatch.accepted r rows key),
      .flag ((EnvironmentMatch.expand r key).isSome)]
  | 381,[history,.bytes reply,specId,observations] => do
    let bytes' ← vector bytes history
    let some h := CheckHistory.read 0 bytes' | return .flag false
    let obs ← vector observation observations
    let key ← LookupOracle.target specId
    return .flag (coherent obs && LeaseBinding.check (primitive obs) h key reply)
  | 382,[.bytes req,.bytes entry,sources,context,.array rows,history,.array jobs] => do
    let i ← standalone sources
    let c ← existing context
    let uses ← rows.mapM EvidenceOracle.useRecord
    let bs ← vector bytes history
    let some h := CheckHistory.read 0 bs | return .flag false
    let es ← jobs.mapM fun j => do
      let .array [id',proof] := j | none
      return WriterPublication.Job.mk (← EvidenceOracle.text id') (← candidateAt proof)
    return .flag (WriterPublication.admit i c (ReceiptOracle.table uses) h es req entry).isSome
  | 383,[heads,parents,everLanded] => do
    let hs ← vector LookupOracle.target heads
    let ps ← vector LookupOracle.target parents
    let history ← vector LookupOracle.target everLanded
    return .array ((ParentLane.consumed hs ps history).map fun d => .array [.nat d.alg,.bytes d.bytes])
  | 383,[allows,denies,parents,.bytes prior,.bytes after,source] => do
    let lanes : RepositoryAccess.Lanes := ⟨← vector ContentOracle.rule allows,
      ← vector ContentOracle.rule denies⟩
    let some result := (RecordCbor.decode after).bind BonsaiProjection.flatten | return .null
    let some base := (RecordCbor.decode prior).bind BonsaiProjection.flatten | return .null
    let ps ← vector (fun p => do
      let .array [.bytes a,.bytes b] := p | none
      return ResidualFiles.Diff.mk (← (RecordCbor.decode a).bind BonsaiProjection.flatten)
        (← (RecordCbor.decode b).bind BonsaiProjection.flatten)) parents
    let r ← optionalReader source
    return .flag (ParentLane.respects r lanes ps ⟨base,result⟩)
  | 384,[ctx,.bytes entry,uses] => do
    let cut ← callerContext ctx
    let verify := ReceiptOracle.table (← vector EvidenceOracle.useRecord uses)
    let some b := ReleasePublication.publication entry | return .flag false
    return .flag (Release.principal verify cut entry b)
  | 385,[.bytes raw,name,.nat n,.nat assurance] => do
    let branch ← EvidenceOracle.text name
    let some cfg := PolicyConfiguration.read raw | return .null
    let some check := (QualifiedLanding.duties cfg branch n) | return .null
    let some all := (QualifiedLanding.prospective cfg branch n) | return .null
    return .array [strings check,strings all,.flag (BranchEvidence.allows cfg branch assurance)]
  | 386,[repo,entries] => do
    let r ← EvidenceOracle.text repo
    let xs ← vector bytes entries
    let some ds := xs.mapM RecordCbor.decode | return .null
    if !(ds.all fun d => (LogSchemas.inspect d).isSome) then return .null
    let some facts := TierThree.notes r ds | return .null
    return .flag (TierThree.complete facts)
  | 387,[es,branch,.flag rooted,rs,.nat kind,.flag sep,.bytes raw,exc,passed,docs,observations] => do
    let obs ← vector observation observations
    if !coherent obs then return .null
    let payloads ← vector bytes es
    let some ds := payloads.mapM RecordCbor.decode | return .null
    if !(ds.all fun d => (LogSchemas.inspect d).isSome) then return .null
    let some log := BranchProtection.events ds | return .null
    let target ← EvidenceOracle.scope branch
    let roles ← numbers rs
    let waived ← vector EvidenceOracle.text exc
    let proof ← vector passedId passed
    let stored ← vector tree docs
    let some catalog := stored.mapM (configAt (primitive obs)) | return .null
    let some ps := BranchProtection.scan (fun d => catalog.lookup d) log target | return .null
    let some cfg := PolicyConfiguration.read raw | return .null
    let ack := BranchProtection.gate log target rooted ps roles kind sep cfg waived
      (fun d name => decide ((d,name) ∈ proof))
    return .array [.nat (BranchProtection.active log.tips target.1).length,.nat ps.length,.flag ack]
  | 388,[.bytes raw,.bytes declarations,records,observations] => do
    let obs ← vector observation observations
    let sources ← vector openCheck records
    let some doc := RecordCbor.decode declarations | return .null
    if !coherent obs then return .null
    return .flag (PolicyDocument.agrees (primitive obs) (fun d => sources.lookup d) raw doc)
  | 389,[.bytes raw,active,sources,.bytes text,.bytes syntaxBytes] => do
    let some x := QueueProjection.enqueued raw | return .null
    let prior ← match active with
      | .null => some none
      | id => (LookupOracle.target id).map some
    let some (ps,_) := reader x.repo sources | return .null
    let parse := fun bs => if bs = text then RecordCbor.decode syntaxBytes else none
    let some (seen,dual) := EnqueuePolicy.observe parse ps x prior | return .null
    return .array [.flag seen,.flag dual]
  | 389,[repo,.nat alg,sources,.bytes before,.bytes after,.bytes text,.bytes syntaxBytes,
      .nat tag,.nat origin,.nat status] => do
    let r ← EvidenceOracle.text repo
    let some (ps,_) := reader r sources | return .null
    let some prior := (RecordCbor.decode before).bind BonsaiProjection.flatten | return .null
    let some current := (RecordCbor.decode after).bind BonsaiProjection.flatten | return .null
    let parse := fun bs => if bs = text then RecordCbor.decode syntaxBytes else none
    let some d := PolicyAdmission.useAt parse ps alg prior current tag origin status | return .null
    return .array (d.toList.map fun k => .array [.nat k.alg,.bytes k.bytes])
  | 389,[repo,.nat alg,sources,.bytes before,.bytes after,.bytes text,.bytes syntaxBytes] => do
    let r ← EvidenceOracle.text repo
    let some (ps,_) := reader r sources | return .null
    let some prior := (RecordCbor.decode before).bind BonsaiProjection.flatten | return .null
    let some current := (RecordCbor.decode after).bind BonsaiProjection.flatten | return .null
    let parse := fun bs => if bs = text then RecordCbor.decode syntaxBytes else none
    let some d := PolicyAdmission.commit parse ps alg prior current | return .null
    return .array (d.toList.map fun k => .array [.nat k.alg,.bytes k.bytes])
  | 390,[live,landing,observations] => do
    let some q := (← vector bytes live).mapM QueueProjection.enqueued | return .null
    let some b := queueBlock (.array [.array [],.array [],landing]) | return .null
    let obs ← vector observation observations
    return .flag (coherent obs && QueueLanding.full (primitive obs) [] q b.landed)
  | 391,[.bytes raw,tags] => do
    let some x := QueueProjection.enqueued raw | return .null
    let some g := x.group | return .null
    let some a := QueueCohort.input x g | return .null
    let some ds := vector LookupOracle.target tags | return .null
    let some pre := QueueCohort.groupInput g.id ds | return .null
    return .array [.bytes a,.bytes pre]
  | 392,[before,after,source] => do
    let a ← vector LookupOracle.target before
    let b ← vector LookupOracle.target after
    let c ← match source with
      | .bytes bs => some (ProjectionGuard.Cause.frame bs)
      | .nat k => some (ProjectionGuard.Cause.runtime k)
      | _ => none
    return .flag (ProjectionGuard.accepts a b c)
  | 393,[pre,.bytes incoming,.bytes exit] => do
    let some q := (← vector bytes pre).mapM QueueProjection.enqueued | return .null
    let some x := QueueProjection.enqueued incoming | return .null
    let some e := QueueAuthority.readExit exit | return .null
    let s : QueueCut.State := ⟨q,q,[]⟩
    let after := DependencyReservation.changed s e
    let sel := (WorkAccess.edited {} e.repo e.change [] false).uses
    return .array [.flag (QueueCut.parentGuard after x),.flag (QueueCut.parentGuard s x),
      .flag (FrameIndependence.avoids sel (DependencyReservation.reserve s x)),
      strings (DependencyReservation.ancestors s x),strings (DependencyReservation.ancestors after x)]
  | 393,[pre,.bytes incoming,spent] => do
    let some q := (← vector bytes pre).mapM QueueProjection.enqueued | return .null
    let some x := QueueProjection.enqueued incoming | return .null
    let gs ← vector EvidenceOracle.text spent
    return .array [.flag (QueueProjection.available gs q x),
      .flag (QueueCut.parentGuard ⟨q,q,[]⟩ x)]
  | 394,[pre,.bytes exit,.bytes incoming] => do
    let some q := (← vector bytes pre).mapM QueueProjection.enqueued | return .null
    let some e := QueueAuthority.readExit exit | return .null
    let some x := QueueProjection.enqueued incoming | return .null
    return .array ((GroupReservation.orders q e x).map Value.flag)
  | 394,[pre,.bytes incoming,block] => do
    let some q := (← vector bytes pre).mapM QueueProjection.enqueued | return .null
    let some x := QueueProjection.enqueued incoming | return .null
    let some b := queueBlock block | return .null
    let s : QueueCut.State := ⟨q,q,[]⟩
    return .array [.flag (QueueAdmissionFence.compatible x s b),
      .flag (QueueCut.fresh s x),.flag (QueueCut.fresh (QueueCut.apply s b) x)]
  | 395,[.nat code,landed,.flag queued,heads,cleared,approvals] => do
    let votes ← vector (fun row => do
      let .array [.nat n,d] := row | none
      return (n,← LookupOracle.target d)) approvals
    let s : QueueAuthority.Status := ⟨code,← vector LookupOracle.target landed,queued,
      ← vector LookupOracle.target heads,← optional nat cleared,votes⟩
    return .array ([QueueAuthority.Recovery.withdraw,.evict,.abandon,.clear].map fun w =>
      ((QueueAuthority.status s w).map Value.nat).getD .null)
  | 396,[repo,.nat cut,key,candidates,eligible,rows,marks,source] => do
    let name ← EvidenceOracle.text repo
    let id' ← LookupOracle.target key
    let keys ← vector LookupOracle.target candidates
    let some (r,_) := reader name source | return .null
    let some listings := ArchiveOracle.directory name rows | return .null
    let s : ArchiveDirectory.Slot := ⟨name,← vector EvidenceOracle.text eligible,[]⟩
    let c : EnvironmentReplay.Cut := ⟨cut,s,listings,← vector erasedAt marks⟩
    return .nat (match EnvironmentReplay.decideAt r c id' keys with
      | .denied => 0 | .exactId => 1 | .checked => 2 | .attested => 3)
  | 397,[repo,live,landing,.nat withheld,.flag writer] => do
    let r ← EvidenceOracle.text repo
    let some q := (← vector bytes live).mapM QueueProjection.enqueued | return .null
    let some b := queueBlock (.array [.array [],.array [],landing]) | return .null
    return .flag (QueueLanding.filtered [] (QueueProjection.localRows r q)
      (QueueLanding.visible r b.landed) withheld writer)
  | 398,[repo,blocks,observations] => do
    let r ← EvidenceOracle.text repo
    let some bs := vector queueBlock blocks | return .null
    let obs ← vector observation observations
    if !coherent obs then return .null
    let start : QueueCut.State := ⟨[],[],[]⟩
    let some s := QueueCut.replay (primitive obs) start bs | return .null
    let t := (bs.map (QueueCut.scope r)).foldl QueueCut.filtered start
    let ids := fun (xs : List QueueProjection.Row) => Value.array (xs.map fun x => .nat x.number)
    return .array [.flag (decide (t = QueueCut.view r s)),.nat (QueueCut.history r t),
      ids t.seen,ids t.live,strings (QueueCut.spent t)]
  | 399,[anchor,frames,repo] => do
    let id ← LookupOracle.target anchor
    let r ← EvidenceOracle.text repo
    let some fs := vector authorizedFrame frames | return .null
    let some (s,t,q) := TrainView.rebuild id r fs | return .null
    let ids := fun (xs : List QueueProjection.Row) => Value.array (xs.map fun x => .nat x.number)
    return .array [.flag (decide (t = QueueCut.view r s.queue ∧ q = TrainView.keys r s)),
      .nat (QueueCut.history r t),
      ids t.seen,ids t.live,strings (QueueCut.spent t)]
  | 400,[.nat n,.array [b,a,t,p]] => do
    let some seen := [b,a,t,p].mapM (availability n) | return .null
    return .flag (seen.any id)
  | 401,[.bytes bad,.bytes old,.bytes tip,.bytes out] =>
    return .flag (RevertEvidence.exact bad.data.toList old.data.toList tip.data.toList out.data.toList)
  | 402,[repo,branch,change,before,after] => do
    let k : QueueStop.Site := ⟨← EvidenceOracle.text repo,← EvidenceOracle.text branch,
      ← EvidenceOracle.text change⟩
    let some pre := vector queueItem before | return .null
    let some post := vector queueItem after | return .null
    let full := QueueStop.observe k {} (pre ++ post)
    let visible := BundleScope.visible (some k.repo)
    let cut := QueueStop.observe k {} (pre.filter visible)
    let resumed := QueueStop.observe k cut (post.filter visible)
    return .array [.flag full.queued,.flag full.blocked,.flag full.constrained,.flag (decide (full = resumed)),
      .flag (QueueStop.replay {} ((pre ++ post).map (QueueStop.action k))).isSome]
  | 403,[.bytes raw,edges,landed,.flag enabled,.nat code,.flag blocked,.flag constrained] => do
    let some x := QueueProjection.enqueued raw | return .null
    let links ← vector queueLink edges
    let done ← vector LookupOracle.target landed
    return .flag (QueueOrigin.solo x ⟨false,blocked,constrained⟩ enabled code links done)
  | 404,[history,live,landing,revocations,grants] => do
    let some idx := FrameSelectors.replay {} (← vector fpRow history) | return .null
    let some q := (← vector bytes live).mapM QueueProjection.enqueued | return .null
    let some b := queueBlock (.array [.array [],.array [],landing]) | return .null
    let some denials := (← vector EvidenceOracle.resolve revocations).mapM ControlPrefix.revoke
      | return .null
    let rows ← vector queueRole grants
    let book := denials.foldl (fun old change => AuthorityPrefix.join change old)
      {grants := rows.reverse}
    return .flag (b.landed.all (QueuePermit.permit book idx.admissions q))
  | 405,[history,repo,br,name,revision,cuts] => do
    let some ledger := vector classification cuts | return .null
    let some es := vector queueItem history | return .null
    let r ← EvidenceOracle.text repo
    let branch ← EvidenceOracle.text br
    let c ← EvidenceOracle.text name
    let d ← LookupOracle.target revision
    let ws := es.filterMap fun e => LandingGroup.unpack e.body
    let past := (QueueCohort.positions ws).map (QueueLanding.mark [])
    let some s := QueueLineage.atBranch ledger es r branch | return .null
    let some release := (es.map BundleScope.Entry.body).foldlM (ReleaseLineage.advance (r,branch))
      ReleaseLineage.empty | return .null
    return .array [.flag (decide (d ∈ QueueLineage.ever past r)),
      .flag (QueueLanding.landed past r branch c),.flag (QueueLineage.eligible past r branch c release.live),
      .flag (QueueLineage.eligible past r branch c s.live),
      .flag (decide (QueueLineage.hold es r c ≠ .abandoned))]
  | 406,[b,a,t] => do
    let (base,x) ← mergeInput b
    let (candidate,y) ← mergeInput a
    let (tip,z) ← mergeInput t
    return .flag (MergeConflict.path base candidate tip x y z)
  | _,_ => ArchiveOracle.compute op args

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 252,[nodes,points] => do
    let xs ← vector tree nodes
    return (census xs (← vector MixedOracle.observation points)).getD .null
  | 253,[.bytes raw] => some (.flag (BonsaiProjection.inspect raw))
  | 254,[.bytes req,.bytes entry,.bytes rev,.bytes treeBytes,.bytes intent,points] => do
    let obs ← vector MixedOracle.observation points
    let input := PublicationBinding.Source.mk req entry rev treeBytes intent
    return .flag (coherent obs && (PublicationBinding.resolve (primitive obs) input).isSome)
  | 255,[reg,events,admins,revoked] => do
    let s ← registry reg
    let edits ← vector rotation events
    let roles ← vector owner admins
    let denies ← vector owner revoked
    return .flag (EntityRing.good s &&
      ((LogReplay.replay EntityRing.rotate s edits).bind fun t =>
        AuthorityRoster.commit t roles denies).isSome)
  | 256,[reg,req,signer,.nat ep,.nat now,points] => do
    let s ← registry reg
    let r ← EvidenceOracle.request req
    let p ← EvidenceOracle.signer r.vk signer
    let obs := r.primitive :: (← vector MixedOracle.observation points)
    return .flag (coherent obs && (AuthorityRoster.apply (primitive obs)
      (EvidenceOracle.verify r.call) s p ep now r.body r.kid r.sig).isSome)
  | 257,[.bytes raw,.bytes name,keys,points] => disclosure false raw name keys points
  | 258,[live,votes,.nat epoch,active,tomb,targets,retired,added] => do
    let s : RedactionClosure.State := ⟨← vector TrainInputs.row active,← numbers tomb,epoch⟩
    let p : RedactionClosure.Plan := ⟨← numbers targets,← numbers retired,← vector TrainInputs.row added⟩
    return .flag (RedactionAuthority.change (← numbers live) (← numbers votes) s p).isSome
  | 259,[.nat mod,.nat fence,.nat now,.nat owner,.nat epoch,.nat n,.nat tip,
      .flag pending,.nat puts,.nat offers,.flag active] => do
    let x : OrphanAdmission.Sample := ⟨mod,fence,now,owner,epoch,n,tip,pending⟩
    return .flag (OrphanAdmission.mark x ⟨puts,offers,true,active,false,false⟩).isSome
  | 260,[steps] => do
    return .flag (LogReplay.replay PackAttempts.step PackAttempts.initial (← vector upload steps)).isSome
  | 261,[prior,own,key,directory,survivors,tomb] => do
    let read : ArchiveProvenance.Read := ⟨← numbers prior,← numbers own,← TrainInputs.member key⟩
    let s : RedactionClosure.State := ⟨← vector TrainInputs.row survivors,← numbers tomb,0⟩
    return recovered (ArchiveProvenance.verify read (← vector TrainInputs.row directory) s)
  | 262,[.bytes repo,ps,hashes,decodes] => do
    let r ← WireCbor.utf8 repo
    let nodes ← vector LookupOracle.sourcePack ps
    let obs ← vector MixedOracle.observation hashes
    let samples ← vector LookupOracle.sample decodes
    return .flag (coherent obs && LookupOracle.consistent samples &&
      (CatalogAudit.verify (primitive obs) (LookupOracle.codec samples) r nodes).isSome)
  | 263,[.nat 0,.nat n] => return ((LargeRecords.response n).map Value.nat).getD .null
  | 263,[.nat alg,.nat n] => return ((LargeRecords.census alg n).map Value.nat).getD .null
  | 264,[.flag prune,.bytes raw,nodes,points] => do
    let obs ← vector MixedOracle.observation points
    let xs ← vector tree nodes
    return .flag (coherent obs && TreeSplice.inspect prune (primitive obs) xs raw)
  | 265,[steps] => do
    let history ← vector publication steps
    let some state := LogReplay.replay PublicationHeads.step PublicationHeads.initial history
      | return .null
    return .array [.array (state.heads.map .nat),.array (state.evolog.map .nat)]
  | 266,[.bytes raw,ctx,first,second,negative,sources] => do
    let s ← qualification ctx
    let a ← ReceiptOracle.entry first
    let b ← ReceiptOracle.entry second
    let c ← ReceiptOracle.entry negative
    let some t := QualificationEvidence.row raw | return .flag false
    let some (r,v) := reader t.key.repo sources | return .flag false
    return .flag (QualificationEvidence.admit r v t s a b c)
  | 267,[repo,treeId,spec,scope,.flag whole,trees,sources] => do
    let n ← EvidenceOracle.text repo
    let q := ScopeMaterial.Request.mk (← LookupOracle.target treeId)
      (← LookupOracle.target spec) (← LookupOracle.target scope) whole
      (← vector LookupOracle.target trees)
    let some (r,_) := reader n sources | return .flag false
    return .flag (ScopeMaterial.valid r q).isSome
  | 268,[.bytes first,.bytes second] => do
    let some a := PolicyConfiguration.read first | return .null
    let some b := PolicyConfiguration.read second | return .null
    return .array [.flag (PolicyConfiguration.linked a),.flag (PolicyConfiguration.linked b),
      .flag (PolicyConfiguration.exception a b)]
  | 269,[cfg,item,sources] => do
    let d ← decision cfg
    let e ← ReceiptOracle.entry item
    let some (r,v) := reader d.repo sources | return .flag false
    return .flag (ConfiguredCheck.claims r v d e).isSome
  | 270,[.bytes raw,name,.bytes landing,cfg,event,sources] => do
    let d ← decision cfg
    let e ← ReceiptOracle.entry event
    let branch ← EvidenceOracle.text name
    let some b := ReleasePublication.publication raw | return .flag false
    let some (r,v) := reader b.repo sources | return .flag false
    return .flag (ReleasePublication.check r v b branch landing d e)
  | 271,[.bytes raw,.bytes event,context,rows,sources] => do
    let ctx ← releaseCtx context
    let xs ← vector job rows
    let some b := ReleasePublication.publication raw | return .flag false
    let some verdict := ReleasePromotion.verdict b event | return .flag false
    let some (r,v) := reader b.repo sources | return .flag false
    return .flag (ReleasePromotion.check r v b ctx verdict xs)
  | 272,[.nat n,cs,a,b] => do
    let checks ← vector lane cs
    let p ← vector (vector EvidenceOracle.text) a
    let q ← vector (vector EvidenceOracle.text) b
    return .flag (LaneScope.independent n checks p q)
  | 273,[repo,branch,steps] => do
    let r ← EvidenceOracle.text repo
    let b ← EvidenceOracle.text branch
    let raws ← vector bytes steps
    return book (LogReplay.replay (QueueBook.step r b) QueueBook.initial raws)
  | 274,[key,.nat epoch,.nat localGen,events] => do
    let d ← LookupOracle.target key
    let xs ← vector retraction events
    let some state := LogReplay.replay (RetractEpoch.step d) ⟨epoch,localGen⟩ xs
      | return .null
    if RetractEpoch.total state ≥ LogBounds.M then return .null
    return .array [.nat state.epoch,.nat state.localGen,.nat (RetractEpoch.total state)]
  | 275,[cut,.bytes first,.bytes last,.bytes votes,points,uses] => do
    let ctx ← waiver cut
    let obs ← vector MixedOracle.observation points
    let calls ← vector EvidenceOracle.useRecord uses
    return .flag (coherent obs && WaiverEvidence.accepted (primitive obs)
      (ReceiptOracle.table calls) ctx first last votes)
  | 276,[ctx,target,.bytes raw,points,uses] => do
    let c ← approvalContext ctx
    let t ← approvalTarget target
    let obs ← vector MixedOracle.observation points
    let calls ← vector EvidenceOracle.useRecord uses
    return .flag (coherent obs && (ApprovalAuthority.check (primitive obs)
      (ReceiptOracle.table calls) c t raw).isSome)
  | 277,[stable,raws] => do
    let clean ← vector bytes stable
    let data ← vector bytes raws
    let some ids := clean.mapM LockWitness.cleanId | return .flag false
    return .flag (LockWitness.check ids data)
  | 278,[before,after,actions] => do
    let a ← vector LookupOracle.target before
    let b ← vector LookupOracle.target after
    let tags ← vector flag actions
    return .flag (ProjectionProduct.accept a b tags)
  | 279,[before,after,.nat m,points,.bytes event] => do
    let a ← vector LookupOracle.target before
    let b ← vector LookupOracle.target after
    let obs ← vector DecisionOracle.query points
    if ok : m < 8 then
      return .flag (ProjectionProduct.event a b ⟨m,ok⟩ obs event)
    return .flag false
  | 280,[.bytes raw,.bytes journal,rev,cfg,qs,sources,.bytes session,.bytes out] => do
    let some p := (RecordCbor.decode raw).bind BisectWire.path | return .null
    let some (.array [base,.array slots]) := RecordCbor.decode journal | return .null
    let some b := SequenceWire.Digest.read base | return .null
    let some (r,v) := reader p.repo sources | return .null
    let eval : BisectResolution.Evaluation := ⟨← LookupOracle.target rev, ← LookupOracle.target cfg⟩
    let probes ← vector probe qs
    return ((BisectResolution.check r v eval p b slots probes session out).map Value.flag).getD .null
  | 281,[.bytes repo,ps,hashes,decodes,blob,representation,.nat n,.bytes gear] => do
    let r ← WireCbor.utf8 repo
    let obs ← vector MixedOracle.observation hashes
    let samples ← vector LookupOracle.sample decodes
    let id ← LookupOracle.target blob
    let rep ← LookupOracle.target representation
    if gear.size != 2048 || !(coherent obs && LookupOracle.consistent samples) then return .null
    return LookupOracle.result ps fun src =>
      Merkle.fetch (primitive obs) (LookupOracle.codec samples)
        (FastCDC.table gear) r id.alg src id rep n
  | 282,[.nat entries,.nat dirs,parts] => do
    return .flag (PageAdmission.admit entries dirs (← vector masses parts))
  | 283,[rows,requests] => do
    let some xss := vector runnerFacts rows | return .null
    return .array (← vector (eligibility xss.flatten) requests)
  | 284,[rows,.nat i,.nat j,cfg,item,sources] => do
    let some xss := vector runnerFacts rows | return .flag false
    let d ← decision cfg
    let e ← ReceiptOracle.entry item
    let some (r,v) := reader d.repo sources | return .flag false
    return .flag (RunnerPrefix.sameTree xss.flatten i j r v d e)
  | 285,[.nat old,raws,readers] => do
    let bs ← vector bytes raws
    let pins ← vector nat readers
    let some changes := bs.mapM CatalogEpoch.frame | return .null
    let some n := CatalogEpoch.advance old changes | return .null
    if pins.any (fun i => decide (n < i)) then return .null
    return .array [.nat n,.array (changes.map Value.flag),
      .flag (PurgeRecovery.allDrained n pins)]
  | 286,[.bytes raw,.bytes name,keys,points] => disclosure true raw name keys points
  | 287,[repo,.nat kind,.bytes raw] => do
    let r ← EvidenceOracle.text repo
    return .flag (RepoPath.segment r && NestedNames.member r kind raw)
  | 288,[.bytes lease,specId,.nat cut,dispatches,.bytes msg,points] => do
    let obs ← vector MixedOracle.observation points
    let ps ← vector BoundaryOracle.prior dispatches
    let key ← LookupOracle.target specId
    return .flag (coherent obs &&
      (LeaseSettlement.check (primitive obs) ps cut key lease msg).isSome)
  | 289,[state,events,sources] => do
    let p ← QueueOracle.period state
    let rows ← vector signedAttempt events
    let (r,v) ← reader p.live.key.repo sources
    return .flag (QueueBinding.accepts r v p rows)
  | 290,[.bytes req,.bytes entry,sources,history,.array rows] =>
    return ((submit req entry sources history rows).map Value.array).getD .null
  | 294,[cfg,.bytes target,.nat first,.nat cut,history,.bytes event,passes,attempts,sources] => do
    let d ← decision cfg
    let some t := QueueEvidence.target target | return .null
    let earlier ← vector bytes history
    let active ← vector ReceiptOracle.entry passes
    let data ← vector signedAttempt attempts
    let some (r,v) := reader d.repo sources | return .null
    let a : LiveAttempt.Proposal := ⟨t,first,cut,earlier,event,active,data⟩
    return .array [book (LiveAttempt.evict r v d a),book (QueueRoute.evict r v d a)]
  | 295,[history,cfg,item,controls,sources] => do
    let bs ← vector bytes history
    let d ← checkAt cfg
    let x ← atSlot item
    let q ← optional qualificationAt controls
    let some h := CheckHistory.read 0 bs | return .null
    let some b := CheckHistory.counts h d.repo d.scope | return .null
    let some (r,v) := reader d.repo sources | return .null
    return .array [.nat b.epoch,.nat b.localGen,.flag (CheckResolution.assess r v h d x q).isSome]
  | 296,[ctx,.bytes raw,uses] => do
    return authorization (← callerContext ctx) raw (← vector EvidenceOracle.useRecord uses)
  | 297,[ctx,.bytes raw,uses] => do
    let s ← callerContext ctx
    let call := ReceiptOracle.table (← vector EvidenceOracle.useRecord uses)
    let some grants := CallerGrant.moduleGrant s call raw | return .null
    return .array (ids grants)
  | 298,[before,after,entry] => do
    return .flag (NestedNames.consent (← optional EvidenceOracle.resolve before)
      (← EvidenceOracle.resolve after) (← EvidenceOracle.resolve entry))
  | 299,[.bytes entry,.bytes msg,.bytes spec,.nat cut,.nat epoch,prior,hashes] => do
    let history ← vector priorJob prior
    let obs ← vector MixedOracle.observation hashes
    return .flag (coherent obs && (ColdJob.check (primitive obs) entry msg spec cut epoch history).isSome)
  | 301,[frame,anchor,previous,live,observations,use,
      .array [.nat len,.nat epoch,.nat clock,tip],.flag candidate,winner] => do
    let keys ← vector BoundaryOracle.keyInput live
    let pre : WriterAuthority.Pre := ⟨← optional EvidenceOracle.text previous,
      fun n kid => BoundaryOracle.disc n kid keys,← LookupOracle.target anchor⟩
    let src ← MixedOracle.input frame
    let obs ← vector MixedOracle.observation observations
    let sig ← EvidenceOracle.useRecord use
    let cursor : LogOrder.Cursor := ⟨len,epoch,clock,(← optional LookupOracle.target tip).map CheckedFrame.key⟩
    let actual ← optional LookupOracle.target winner
    if !coherent obs then return .null
    match EpochOwner.extend (primitive obs) (EvidenceOracle.verify sig) pre cursor src candidate actual with
    | none => return .null
    | some (response,t) =>
      let code := match response with
        | .committed => 0
        | .passive => 1
        | .halted => 2
      return .array [.nat code,.nat t.len,.nat t.epoch,.nat t.clock]
  | 302,[.bytes raw,.bytes treeBytes,child,.bytes base,.bytes candidate,roles,samples] => do
    let obs ← vector MixedOracle.observation samples
    let dir ← optional OracleArgs.bytes child
    let rs ← vector DelegationOracle.root roles
    if !coherent obs then return .null
    match FirstLanding.assess (primitive obs) raw treeBytes dir base candidate rs with
    | none => return .null
    | some res => return .array [.flag res.hasSource,.flag res.defaultsOk,.flag res.exception,
        .flag res.approval]
  | 303,[.nat n,.nat w,.nat retired,.nat added,.nat count] => do
    if n < 1 || n > 128 || w ∉ [32,48,64] || retired < 1 || retired > 256 ||
        added < 1 || added > 64 ||
        count < 1 || count > 262144 then return .null
    let cmd := WireCapacity.bodyFloor n w retired added
    return .array [.nat (WireCapacity.reference n w false),.nat (WireCapacity.metadata n w true 10),
      .nat (WireCapacity.binary w count),.nat cmd,.flag (decide (cmd > 262144))]
  | 304,[.nat start,.bytes last,.bytes raw] => do
    let prev ← RecordCbor.decode last
    return .flag ((RecordCbor.decode raw).any (SymbolPages.page start prev))
  | 305,[.nat epoch,readers,.bytes request,reply] => do
    let pins ← vector nat readers
    let some q := (RecordCbor.decode request).bind DeleteRecords.parse | return .null
    if epoch == 0 || epoch ≥ LogBounds.M || pins.any (fun n => decide (epoch < n)) ||
        !PurgeRecovery.allDrained epoch pins then return .null
    let ref := [Value.bytes (DeleteRecords.name q.target).toUTF8, .bytes q.id.toUTF8]
    match reply with
    | .null => return .array (ref ++ [.null])
    | .bytes raw =>
      let some result := (RecordCbor.decode raw).bind (DeleteRecords.confirm q) | return .null
      return .array (ref ++ [.nat result])
    | _ => none
  | 306,[.nat high,ids] => do
    let rows ← vector nat ids
    if high ≥ LogBounds.M then return .null
    let some n := QueueAllocation.fold high rows | return .null
    return .nat n
  | 307,[.bytes raw,tips,scopes] => do
    let pages ← vector (vector LookupOracle.target) tips
    let ids := pages.flatten
    let inputs ← vector LookupOracle.target scopes
    let some r := RetractionRange.parse raw | return .null
    return .array [.flag (RetractionRange.binds r ids),.flag (RetractionRange.complete r ids inputs),
      .flag (RetractionRange.admitted r ids inputs)]
  | 308,[origin,vk,.bytes raw,.flag active,.flag authorized,obs,use] => do
    let issued ← EvidenceOracle.resolve origin
    let key ← EvidenceOracle.resolve vk
    let sample ← MixedOracle.observation obs
    let call ← EvidenceOracle.useRecord use
    if !authorized then return .null
    let some r := RecoveryReply.read (primitive [sample]) (EvidenceOracle.verify call) issued key raw
      | return .null
    return .flag (RecoveryReply.permits active r)
  | 309,[host,.nat start,.nat finish,floor,.flag fresh,probe] => do
    let s ← readHost host
    let q : ReadDecision.Request := ⟨start,finish,← optional nat floor,fresh⟩
    let output := ReadDecision.serve s q (← optional probeResult probe)
    return .array [.flag (ReadDecision.required s q), (output.map fun c =>
      Value.array [.nat c.request,.nat c.cursor,.nat c.held,.flag c.halted]).getD .null]
  | 310,[views,entries,branches] => do
    let rows ← vector branchAt views
    let es ← vector EvidenceOracle.resolve entries
    let targets ← vector EvidenceOracle.scope branches
    if !(decide ((rows.map Prod.fst).Nodup)) then return .null
    let some state := LandingGroup.commit (fun b => rows.lookup b) es | return .null
    return .array (targets.map fun b => tipOf (state b))
  | 311,[entries,branch,before,.bytes after,observations,.nat n,.flag verified] => do
    let es ← vector EvidenceOracle.resolve entries
    let b ← EvidenceOracle.scope branch
    let base ← optional bytes before
    let obs ← vector MixedOracle.observation observations
    if !coherent obs then return .null
    let some (full,localOk) := FilteredLanding.evaluate (primitive obs) es b base after n verified
      | return .null
    return .array [.flag full,.flag localOk]
  | 312,[history] => do
    let rows ← vector fpRow history
    return .flag (FrameSelectors.replay {} rows).isSome
  | 313,[.bytes raw,.nat epoch,.flag present,events] => do
    let some q := (RecordCbor.decode raw).bind DeleteRecords.parse | return .null
    if epoch == 0 || epoch ≥ LogBounds.M then return .null
    let some ev := vector deleteEvent events | return .null
    let some state := LogReplay.replay (DeleteLedger.perform q epoch) (DeleteLedger.initial present) ev
      | return .null
    let stage := match state.durable.stage with
      | .open => 0
      | .intent => 1
      | .done => 2
    return .array [.nat stage,.flag state.durable.present,(state.reply.map Value.nat).getD .null]
  | 314,[.bytes raw,.array [.nat modified,.nat fence,.nat now,.nat owner,.nat tip,
      .nat applied,.nat len,.flag pending],.array [.nat puts,.nat offers,.flag active,.flag marked]] => do
    let some record := RecordCbor.decode raw | return .null
    let sample : OrphanAdmission.Sample := ⟨modified,fence,now,owner,tip,applied,len,pending⟩
    let current : DeleteCut.State := ⟨puts,offers,true,active,marked,false⟩
    return .flag (DeleteFence.authorize record sample current).isSome
  | 315,[repo,first,inputs,finalImage,retired] => do
    let r ← EvidenceOracle.text repo
    let some before := ArchiveOracle.image r first | return .flag false
    let some rows := vector (archiveRow r) inputs | return .flag false
    let some s := ArchiveReplay.sequence r before rows | return .flag false
    let some after := ArchiveOracle.image r finalImage | return .flag false
    let some listings := ArchiveOracle.directory r retired | return .flag false
    return .flag (decide (s.current.live = after.live ∧ s.current.erased = after.erased ∧
      s.retired = listings))
  | 316,[.bytes raw,.bytes settlement,.nat cut,.flag member,removed,blob,observations] => do
    let obs ← vector MixedOracle.observation observations
    if !coherent obs || cut ≥ LogBounds.M-2 then return .null
    let h := primitive obs
    let some binding := DiagnosticReplay.extract h raw settlement | return .null
    let status := DiagnosticReplay.decideAt h binding cut member
      (← optional erasedAt removed) (← optional OracleArgs.bytes blob)
    match status with
    | .denied => return .nat 0
    | .checked => return .nat 1
    | .attested => return .nat 2
  | 317,[.nat kind,trace] => do
    let events ← vector runnerEvent trace
    if kind > 3 then return .null
    let step := Recovery.step kind
    let some final := LogReplay.replay step RunnerLedger.init events | return .null
    return .array [TrainOracle.natList final.ledger.started.reverse,
      TrainOracle.natList final.calls.reverse,
      (final.armed.map (fun x => Value.nat x.attempt)).getD .null]
  | 318,[frames] => do
    let tape ← vector (vector bytes) frames
    let some h := IdentityIndex.check tape | return .null
    return .array (h.map journalIdentity)
  | 319,[.bytes repo,ps,hashes,decodes,entries] => do
    let r ← WireCbor.utf8 repo
    let nodes ← vector LookupOracle.sourcePack ps
    let obs ← vector MixedOracle.observation hashes
    let samples ← vector LookupOracle.sample decodes
    let some rows := vector EvidenceOracle.resolve entries | return .flag false
    return .flag (coherent obs && LookupOracle.consistent samples &&
      (DisclosureCut.check (primitive obs) (LookupOracle.codec samples) r nodes rows).isSome)
  | 320,[scope,.nat len,tip,signer,vk,.bytes raw,blocks,samples,signature] => do
    let finish : BundleSeal.End := ⟨← optional EvidenceOracle.text scope,len,← LookupOracle.target tip,
      ← EvidenceOracle.signer (← EvidenceOracle.resolve vk) signer⟩
    let obs ← vector MixedOracle.observation samples
    let pages ← vector bytes blocks
    let call ← EvidenceOracle.useRecord signature
    if !coherent obs then return .null
    let some (m,ps) := BundleSeal.check (primitive obs) (EvidenceOracle.verify call) finish raw pages
        | return .null
    return .array [.nat ps.length,.nat m.packs,.nat m.erased,.nat m.retired]
  | 321,[.bytes earlier,.bytes later,.bytes prevRules,.bytes nextRules] => do
    let some p := DelegatedGrant.extract earlier | return .null
    let some g := DelegatedGrant.extract later | return .null
    let some p := (RecordCbor.decode prevRules).bind (DelegatedGrant.opened p) | return .null
    let some g := (RecordCbor.decode nextRules).bind (DelegatedGrant.opened g) | return .null
    return .array [.flag (DelegationCut.attenuates p g),.flag (GrantOrder.proper p g),
      .flag (GrantOrder.pathLoss p.lanes g.lanes), .flag (GrantOrder.lostVerb p g),
      .flag (p.repos.length > g.repos.length),
      .nat (← GrantPresentation.columns earlier),.nat (← GrantPresentation.columns later)]
  | 322,[.bytes raw] => do
    let some v@(.array [_,.nat i,_,_]) := RecordCbor.decode raw | return .null
    let some (fs,ds) := ColumnShape.project v | return .null
    let some (es,ls) := CoreRevision.stats (v,i) | return .null
    let n := PageAdmission.bytes i fs.length ds.length (PageAdmission.total es) (PageAdmission.total ls)
    if fs.map ScopeCharge.fileCost != es || ds.map ScopeCharge.dirCost != ls || raw.size != n then
      return .flag false
    return .array [.nat n,TrainOracle.natList es,TrainOracle.natList ls]
  | 323,[.nat n,.nat now,.nat prior,old,atVote,live,.bytes approved,previous,.bytes landed,
      parent,slot,.nat index,hashes,uses] => do
    let p : PairedApproval.Prior := ⟨prior,← EvidenceOracle.resolve old,← approvalContext atVote,
      ← approvalContext live,⟨approved,← optional bytes previous⟩,⟨landed,← optional bytes parent⟩⟩
    let entry ← EvidenceOracle.resolve slot
    let obs ← vector MixedOracle.observation hashes
    let calls ← vector EvidenceOracle.useRecord uses
    if !coherent obs then return .flag false
    let some w := LandingGroup.unpack entry | return .flag false
    let some r := w.rows[index]? | return .flag false
    return .flag (PairedApproval.validate (primitive obs) (ReceiptOracle.table calls) n now p r).isSome
  | 324,[.array [.nat i,.bytes pub,ctx,name,history,.bytes land,cfg,.array [.nat fi,.nat ei,evt],nodes,.nat count],
      .array [.nat j,.bytes result,cut,jobs,.array [.nat pi,following,locations]],sources] => do
    let d ← decision cfg
    let p : Release.Publish := ⟨i,pub,← callerContext ctx,← EvidenceOracle.text name,
      ← vector bytes history,(fi,ei),land,d,← ReceiptOracle.entry evt,← vector LookupOracle.target nodes⟩
    let f : Release.Finish := ⟨j,result,← releaseCtx cut,← vector job jobs⟩
    let some (r,v) := reader d.repo sources | return .null
    if count > r.packs.length then return .null
    let atPub := {r with packs := r.packs.take count}
    let some b := Release.issue atPub v p | return .null
    let extra : ReleasePrefix.Extension := ⟨pi,← vector bytes following,← vector releaseLocation locations⟩
    let some verdict := ReleasePrefix.finish r v b p f extra | return .nat 0
    return .nat (if verdict.verified then 1 else 2)
  | 325,[edits] => do
    let xs ← changeCosts edits
    return .flag (ChangePlanner.accepts xs)
  | 326,[.nat fixed,.nat w,entries,scopes] => do
    let xs ← vector projectionCost entries
    let names ← vector EvidenceOracle.text scopes
    let views := ProjectionBudget.Filter.full :: .other :: names.map ProjectionBudget.Filter.repo
    let sizes := views.map (ProjectionBudget.size fixed w xs)
    if w ∉ [32,48,64] || xs.length > 64 || sizes.any (fun n => decide (n ≥ 2^64)) then
      return .null
    return .array [.flag (ProjectionBudget.allFit fixed w xs),TrainOracle.natList sizes]
  | 327,[.nat i,ps,es,ss] => do
    let x : MetaBudget.Costs := ⟨← lengths ps,← lengths es,← lengths ss⟩
    let n := MetaBudget.page i x
    if n ≥ 2^64 then return .null
    return .array [.nat n,.flag (decide (i < 65536 ∧ x.packs.length ≤ 65536 ∧
      x.erased.length ≤ 65536 ∧ x.refs.length ≤ 65536 ∧ n ≤ 16777216))]
  | 328,[cfg,history,entries,sources] => do
    let d ← decision cfg
    let log ← vector (fun val => (OracleArgs.bytes val).bind ReceiptIndex.frame) history
    let es ← vector ReceiptOracle.entry entries
    let some (r,v) := reader d.repo sources | return .null
    let some veto := ReceiptIndex.inspect r v d log es | return .null
    return .flag veto
  | 329,[repo,branch,.nat initial,frames] => do
    let name ← EvidenceOracle.text repo
    let target ← EvidenceOracle.text branch
    let log ← vector (vector OracleArgs.bytes) frames
    let outcome := QueueLedger.run name initial log
    return book (outcome.map fun s => QueueLedger.atBranch s target)
  | 330,[state,rows,sources] => do
    let p ← QueueOracle.period state
    let xs ← vector signedAttempt rows
    let some (r,v) := reader p.live.key.repo sources | return .null
    if 8 < p.retries then return .null
    let failures := QueueRetry.attempts r v p false xs
    let errors := QueueRetry.attempts r v p true xs
    let tag := match QueueRetry.choose p.veto p.retries failures.length errors.length with
      | .waiting => 0
      | .satisfied => 1
      | .repair => 2
      | .infraBlocked => 3
    return .array [.nat tag,TrainOracle.natList failures,TrainOracle.natList errors]
  | 331,[.bytes raw] => do
    let some n := LockWitness.decodeNode raw | return .null
    let id := LockEndpoint.identifier n
    return .array [.bytes id.toUTF8,.flag (LockWitness.nodeId (.text id))]
  | 332,[.bytes before,.bytes after,plan] => return .flag (ResidualOracle.check before after plan)
  | 333,[branch,gen,cfg,evt,name,file,sources] => do
    let e : RegeneratedCut.Evidence := ⟨← EvidenceOracle.text branch,← EvidenceOracle.text gen,
      ← decision cfg,← ReceiptOracle.entry evt⟩
    let some (r,v) := reader e.check.repo sources | return .flag false
    let some a := RegeneratedCut.resolve r v e | return .flag false
    let some p := ResidualOracle.path name | return .flag false
    let some value := ResidualOracle.artifact file | return .flag false
    return .flag (RegeneratedCut.covers a p value)
  | 334,[repo,.nat i,keys,.nat epoch,pins,targets,inFlight,used,.flag stop,jobs] => do
    let cut : PurgeScope.Cut := ⟨← EvidenceOracle.text repo,i,← vector EvidenceOracle.text keys⟩
    let f : PurgeCycle.Fence := ⟨cut,epoch,← vector nat pins,← vector deleteTarget targets,
      ← vector deleteTarget inFlight,← vector oldDelete used,stop⟩
    return .flag (PurgeCycle.acknowledge f (← vector purgeJob jobs))
  | 335,[repo,.nat count,.nat bytes,log] => do
    let name ← EvidenceOracle.text repo
    let start := SeedVolume.cap ⟨count,bytes⟩
    let some events := vector (seedEvent name) log | return .null
    let some result := LogReplay.replay SeedVolume.step start events | return .null
    return .array [.nat result.landings,.nat result.bytes,
      .flag (PackLifecycle.seed result.landings result.bytes)]
  | 336,[repo,.bytes md,.bytes ref,.bytes raw,row,samples] => do
    let r ← EvidenceOracle.text repo
    let obs ← vector MixedOracle.observation samples
    let some m := RecordCbor.decode md | return .flag false
    let some ref := RecordCbor.decode ref | return .flag false
    let some expected := ArchiveOracle.listing r row | return .flag false
    return .flag (coherent obs && decide
      (RecoveredIndex.read (primitive obs) r m ref raw = some expected))
  | 337,[.nat repos,.nat items,.nat links,.bytes raw] => do
    if repos < 1 || repos > 64 || items < 1 || items > 64 || links < 1 || links > 9 then return .null
    let some (.array xs) := RecordCbor.decode raw | return .null
    if !SignedRecords.rule (.array xs) then return .null
    let paths ← xs.mapM SignedRecords.stringBytes
    let chars := (paths.map ByteArray.size).sum
    let required := LandingSize.minimum repos items links 1 chars
    return .array [.nat required,.flag (WireCapacity.fits32 required)]
  | 338,[.nat alg,.bytes raw,samples] => do
    let obs ← vector MixedOracle.observation samples
    if !coherent obs then return .null
    return ((LoggedRequest.verify (primitive obs) alg raw).map Value.bytes).getD .null
  | 339,[.nat globalMask,.nat localMask,.nat tag] => do
    let grants := (RoleMatrix.roles globalMask localMask).map (Prod.mk "p")
    let ok := RoleMatrix.permitted grants "p" tag
    return .array [.array ((RoleMatrix.roles globalMask localMask).map Value.nat),.flag ok]
  | 340,[.nat n,.nat prev,.flag long,.nat t,.nat k,.nat wall] => do
    let a ← ClockCut.tier k
    let s : ClockCut.Point := ⟨n,prev,long⟩
    let result := fun (q : Option ClockCut.Point) => (q.map fun x =>
      Value.array [.nat x.len,.nat x.clock,.flag x.long]).getD .null
    return .array [result (ClockCut.append s t a),result (ClockCut.online s t a wall)]
  | 341,[frame,anchor,previous,live,observations,uses,
      .array [.nat len,.nat epoch,.nat clock,tip,.flag long],reg,signers,tips] => do
    let keys ← vector BoundaryOracle.keyInput live
    let pre : WriterAuthority.Pre := ⟨← optional EvidenceOracle.text previous,
      fun n kid => BoundaryOracle.disc n kid keys,← LookupOracle.target anchor⟩
    let src ← MixedOracle.input frame
    let obs ← vector MixedOracle.observation observations
    let calls ← vector EvidenceOracle.useRecord uses
    let roster ← registry reg
    let people ← vector (fun val => match val with
      | .array [vk,p] => do EvidenceOracle.signer (← EvidenceOracle.resolve vk) p
      | _ => none) signers
    let history ← vector LookupOracle.target tips
    let t ← optional LookupOracle.target tip
    if !coherent obs || history.getLast? != t then return .null
    let cursor : LogOrder.Cursor := ⟨len,epoch,clock,t.map CheckedFrame.key⟩
    let view : ClockAuthority.View := ⟨roster,people,history⟩
    let some (_,next) := ClockAuthority.step (primitive obs) (ReceiptOracle.table calls)
      view pre ⟨cursor,long⟩ src | return .null
    return .array [.nat next.log.len,.nat next.log.epoch,.nat next.log.clock,.flag next.long]
  | 342,[input] => do
    let runs ← vector OracleArgs.pair input
    if PageAdmission.total (runs.map Prod.fst) > 1048576 ||
      !runs.all (fun r => decide (r.2 ≤ ChangeLimit.rowLimit)) then return .null
    let widths := runs.flatMap (fun r => List.replicate r.1 r.2)
    if !ChangePlanner.accepts widths then return .null
    let ps := ChangePlanner.schedule 64 0 widths
    return .array (ps.map (fun xs => .array [.nat xs.length,.nat (PageAdmission.total xs)]))
  | 343,[history,entry,present] => do
    let events ← vector EvidenceOracle.resolve history
    let e ← EvidenceOracle.resolve entry
    let rows ← vector branchAt present
    let some w := LandingGroup.unpack e | return .null
    if !(decide ((rows.map Prod.fst).Nodup)) ||
       !LandingGroup.anchored (LandingGroup.supports events) w ||
       rows.lookup w.branch != w.prior then return .null
    return .array [tipOf w.prior,tipOf w.basis,tipOf (some w.post)]
  | 344,[history,cfg,item,branch,id,.bytes raw,sources] => do
    let bs ← vector bytes history
    let d ← checkAt cfg
    let x ← atSlot item
    let b ← EvidenceOracle.scope branch
    let rid ← LookupOracle.target id
    let some up := (RecordCbor.decode raw).bind UpstreamCommit.parse | return .null
    let some h := CheckHistory.read 0 bs | return .null
    let some (r,v) := reader d.repo sources | return .null
    let need : ConsumerCheck.Need := ⟨b,d.checkId,rid,up⟩
    return .array [.flag (ConsumerCheck.verifyAt r v h need d x).isSome,
      .flag (CheckResolution.assess r v h d x none).isSome]
  | 345,[.nat k,.bytes raw] => do
    let some up := UpstreamDisclosure.extract k raw | return .null
    return .array [up.elim .null (fun d => .array [.nat d.alg,.bytes d.bytes])]
  | 346,[repo,.nat alg,sources,.bytes before,.bytes after] => do
    let r ← EvidenceOracle.text repo
    let some (ps,_) := reader r sources | return .null
    let some prior := (RecordCbor.decode before).bind BonsaiProjection.flatten | return .null
    let some current := (RecordCbor.decode after).bind BonsaiProjection.flatten | return .null
    let some d := BonsaiCommit.policy ps alg prior current | return .null
    return .array (d.toList.map fun k => .array [.nat k.alg,.bytes k.bytes])
  | 347,[origin,vk,.bytes raw,.flag active,.flag authorized,obs,use,.nat next] => do
    let issued ← EvidenceOracle.resolve origin
    let key ← EvidenceOracle.resolve vk
    let sample ← MixedOracle.observation obs
    let call ← EvidenceOracle.useRecord use
    let some grant := Recovery.reported (primitive [sample]) (EvidenceOracle.verify call)
      issued key raw active authorized next | return .null
    return .flag grant
  | 348,[.nat abi,.nat lang,.nat group,items] => do
    let rows ← vector region items
    let some merged := MergeSearch.merge abi lang group rows | return .null
    return .array (merged.map fun (id,b) => .array [.nat id,.bytes b])
  | 349,[.bytes raw,.flag binary,.nat atIndex] => do
    let data := MergeSearch.triples raw binary
    let target := data[atIndex]?.map fun (a,b,c) => Value.bytes ⟨#[a,b,c]⟩
    return .array [.flag (MergeSearch.indexed raw binary),.nat data.length,target.getD .null]
  | 349,[.nat size,.flag binary,.flag utf8] =>
    some (.flag (MergeSearch.admit size binary utf8))
  | _,_ => crossCut op args

theorem limits (ok : census xs rows = some v) :
    ∃ s, coherent rows = true ∧ TreeCatalog.result (primitive rows) xs = some s ∧
      TreeExpansion.fits s ∧ sizes s = v := by
  unfold census at ok
  split at ok
  · obtain ⟨s,h,eq⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨s,by assumption,h,TreeCatalog.bounded h,eq⟩
  · contradiction

#print axioms submitLinks
#print axioms limits

end Wvn.RefinementOracle
