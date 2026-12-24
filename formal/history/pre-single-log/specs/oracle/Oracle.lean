import ContentOracle
import MixedOracle
import LookupOracle
import EvidenceOracle
import DelegationOracle
import DerivedOracle
import ReceiptOracle
import QueueOracle
import BoundaryOracle
import RefinementOracle
import TrainOracle
import DecisionOracle
import LogOracle
import LogAppenderGraph
import FailoverCheckpointGraph
import IdentityTokenGraph
import PackRedactionGraph
import CheckSettlementGraph
import ParallelMergeTrainGraph
import ReleaseBisectGraph
import BundleVerifyGraph
import AllocationGraph
import ReleaseAllocation
import GitAdmission
import DeployIdentity
import CatalogArgs
import PromotionClock
import CleanupGraph
import StopEvidence
import ReaperGraph
import ExampleReplay
import BuildClosure
import QualificationCut
import DualChecks
import ReviewGrant
import LockFacts
import FrameSelection
import SubmitTree
import VisibleTree
import LineageGraph
import KernelTraceWire
import SearchCut
import SyntaxSite
import SlotGraph
import ExportAuthority
import BackupBundle
import OfflineArgs
import Resample
import ClaimBook
import DrainGraph
import LeaseDrain
import BisectGraph
import RegressionHistory
import OwnerVotes
import AdminCut
import PromotionGraph
import Incarnation
import DeleteScan
import UploadCommit
import QualificationRecords
import IssuedCheck
import CheckProjection
import LedgerGraph
import RetentionGraph
import FastCDC
import ZstdHeader
import ProjectionContext
import DeliveryHistory
import RawInventory
import DeliveryArgs
import LocalNames
import ProjectedStream
import LiveAttempt
import SweepGraph
import AppenderGraph
import WatchGraph
import AttemptGraph
import ExpiryGraph
import QueueGraph
import RecoveryGraph
import FrameGraph
import DeliveryGraph
import InstallGraph
import OfflineGraph
import ExportGraph
import PrefixGraph
import RootProjection
import AdminFrame
import ShardAppender
import ProseGuard
import ScopeRoots
import RetractEpoch
import MergeBases
import SlotHandoff
import LandedHeader
import GrantBinding
import PassLifetime
import Maintenance
import SealPages
import DeleteInventory
import GrantFootprint
import ProjectionArgs
import PrefixExample
import OracleArgs
import AtomicLanding
import CutVector
import FrameArgs

import AttemptArgs
import LandingArgs

import ProtocolArgs
import FrameWire
import PayloadWire
import TokenWire
import OrdinalOffer
import WireSettlement
/- Canonical, length-framed CBOR differential driver. See runner/ORACLE.md.
   No Repository, network access or side effects outside stdin and stdout. -/
namespace Wvn.Oracle
open OracleCbor OracleArgs

def maybeNat : Option Nat → Value
  | none => .null
  | some n => .nat n

def tree : Bonsai.TreeEntry → Value
  | .file b x n => .array [.nat 0,.nat b,.flag x,.nat n]
  | .symlink t => .array [.nat 1,.bytes t.toByteArray]
  | .gitSubmodule oid => .array [.nat 2,.nat oid]
  | .conflict base sides => .array [.nat 3,maybeNat base,.array (sides.map .nat)]

def entry : Option (Option Bonsai.TreeEntry) → Value
  | none => .null
  | some none => .array []
  | some (some e) => .array [tree e]

def spliceAt (permissions rev changes path base : Value) : Option Value := do
  let s ← snapshot permissions
  let edits ← vector edit changes
  let prior ← optional (fun x => do Bonsai.materialize (← file x)) base
  return entry (PathDecision.applyAt s (← nat rev) edits (fun _ => prior) (← nat path))

def footerValue : Option PackBytes.Footer → Value
  | none => .null
  | some f => .array [.nat (PackBytes.byteKind f.kind).val,.nat f.count.val,
      .nat f.offset.val,.nat f.indexLen.val,.bytes (f.digest.val.map fun x => x.val.toUInt8).toByteArray]

def rowValue : Option IndexBounds.Record → Value
  | none => .null
  | some r => .array [.nat r.offset,.nat r.packed,.nat r.plain,.nat r.kind]

def idBytes (v : Value) := do PackRecognition.fixed 32 (← octets v)

def rowAt (tail : Value) (total : Nat) (bs : Value) : Option Value := do
  let f := PackDecision.footer (← octets tail) total
  let row ← octets bs
  return rowValue (f.bind fun header => PackDecision.rowAt header total row)

def windowAt (n slot : Nat) :=
  match PackDecision.range n slot with
  | none => Value.null
  | some (start,len) => Value.array [.nat start,.nat len]

def regressionValue : Option (Regression.ReleaseCheckRegressed × Option Nat) → Value
  | none => .null
  | some (.exactRevision i,action) => .array [.nat i,.nat i,maybeNat action]
  | some (.ambiguousCulpritRange lo hi,action) => .array [.nat lo,.nat hi,maybeNat action]

def policy (v : Value) : Option PolicyDecision.Config := do
  let p ← config v
  let lists := [p.ready,p.landing,p.advisory]
  guard (p.defs.length ≤ 1024 ∧ (p.defs.map (·.id)).Nodup)
  for xs in lists do
    guard (xs.length ≤ 128 ∧ (xs.map (·.id)).Nodup)
    guard (xs.all fun item => decide (item ∈ p.defs))
  return p

def graph : Nat → Option FiniteGraph.Model
  | 0 => some FrameGraph.model
  | 1 => some DeliveryGraph.model
  | 2 => some InstallGraph.model
  | 3 => some OfflineGraph.model
  | 4 => some ExportGraph.model
  | 5 => some PrefixGraph.model
  | 6 => some AppenderGraph.model
  | 7 => some WatchGraph.model
  | 8 => some AttemptGraph.model
  | 9 => some ExpiryGraph.model
  | 10 => some QueueGraph.model
  | 11 => some RecoveryGraph.model
  | 12 => some SweepGraph.model
  | 13 => some RetentionGraph.model
  | 14 => some LedgerGraph.model
  | 15 => some PromotionGraph.model
  | 16 => some BisectGraph.model
  | 17 => some DrainGraph.model
  | 18 => some SlotGraph.model
  | 19 => some LineageGraph.model
  | 20 => some ReaperGraph.model
  | 21 => some CleanupGraph.model
  | 22 => some AllocationGraph.model
  | 23 => some LogAppenderGraph.model
  | 24 => some FailoverCheckpointGraph.model
  | 25 => some IdentityTokenGraph.model
  | 26 => some PackRedactionGraph.model
  | 27 => some CheckSettlementGraph.model
  | 28 => some ParallelMergeTrainGraph.model
  | 29 => some ReleaseBisectGraph.model
  | 30 => some BundleVerifyGraph.model
  | _ => none

def digestLookup (input : Value) : Option PrefixExample.Digest := do
  let pairs ← vector (fun p => do
    let .array [.bytes pre,.bytes digest] := p | none
    guard (digest.size = 32)
    return (pre,digest)) input
  guard (pairs.map Prod.fst).Nodup
  return fun key => ((pairs.find? fun p => decide (p.1 = key)).map Prod.snd).getD ByteArray.empty

def stringList (v : Value) := vector (fun p => do WireCbor.utf8 (← bytes p)) v

def assigned : Value → Option LockFacts.Assigned
  | .array [.bytes raw,keys,roots] => return ⟨raw,← stringList keys,← stringList roots⟩
  | _ => none

def manifest : Value → Option LockBinding.Item
  | .array [.bytes name,.bytes ver,.bytes path] =>
    return .pkg (.workspace (← WireCbor.utf8 name) (← WireCbor.utf8 ver) (← WireCbor.utf8 path))
  | _ => none

def treeStore (members lookup : Value) : Option TreeReader.Store := do
  let pairs ← vector (fun p => do
    let .array [.bytes key,.bytes raw] := p | none
    guard (key.size = 32)
    return (key,raw)) members
  guard (pairs.map Prod.fst).Nodup
  return ⟨← digestLookup lookup,fun key => (pairs.find? fun p => decide (p.1 = key)).map Prod.snd⟩

def rowPaths (rows : List BonsaiWire.Row) :=
  Value.array (rows.map fun row => Value.bytes (String.intercalate "/" row.1).toUTF8)

def packRow (v : Value) : Option RawInventory.Pack := do
  let .array [.bytes key,.bytes data,digest] := v | none
  return ⟨← WireCbor.utf8 key,data,← idBytes digest⟩

def booleans (v : Option (List Bool)) : Value :=
  match v with
  | none => .null
  | some xs => .array (xs.map .flag)

def inputCut : Value → Option CheckProjection.Cut
  | .array [.nat now,.nat ceiling,.nat epoch,.nat gen,.bytes cand,.bytes base,
      .bytes scope,.bytes prior,allowed,denied,.flag qualified] =>
    return ⟨now,ceiling,epoch,gen,cand,base,scope,prior,← vector bytes allowed,
      ← vector bytes denied,qualified⟩
  | _ => none

def signedInput : Value → Option (ByteArray × WireSettlement.Verify)
  | .array [.bytes wire,.flag valid] => some (wire,fun _ _ _ => valid)
  | _ => none

def policyInput : Value → Option PolicyProjection.Input
  | .array [.bytes pol,ready,landing,advisory,.bytes driver] => do
    return ⟨pol,⟨← stringList ready,← stringList landing,← stringList advisory⟩,driver⟩
  | _ => none

def atSide : Value → Option DualChecks.Side
  | .array [policy,.array probes] => do
    let ps ← probes.mapM fun v => do
      let .array [.bytes spec,.flag narrow,cut,receipts] := v | none
      return DualChecks.Probe.mk spec narrow (← inputCut cut) (← vector signedInput receipts)
    return ⟨← policyInput policy,ps⟩
  | _ => none

def waiver : Value → Option DualChecks.Waiver
  | .array [.bytes data,checks,.bytes reason,votes] => do
    return ⟨← (ProtocolCbor.read data).bind OwnerVotes.parse,← stringList checks,
      ← WireCbor.utf8 reason,← vector signedInput votes⟩
  | _ => none

def receiptDecision (name spec policy : ByteArray) (narrow : Bool) (start finish rows lookup : Value) :
    Option Value := do
  let d ← digestLookup lookup
  let some p := CheckProjection.definition d (← WireCbor.utf8 name) narrow spec policy | return .null
  let a ← inputCut start
  let b ← inputCut finish
  let xs ← vector signedInput rows
  if !CheckProjection.valid a || !CheckProjection.valid b then return .null
  let receipts := xs.filterMap fun x => CheckProjection.signedRow x.2 x.1
  let left := CheckProjection.snapshot p a
  let right := CheckProjection.snapshot p b
  return .array [.flag (CheckProjection.evaluate p a xs),.flag (CheckProjection.evaluate p b xs),
    .flag (CheckDecision.window p left receipts),.flag (CheckDecision.elide p left right receipts)]

def queuePass (job expected tree base wire : ByteArray) (actual : Value)
    (tip : ByteArray) (before : Value) (outer inner : Bool) : Option Value := do
  let some o := (ProtocolCbor.read job).bind WireSettlement.origin | return .null
  let some q := AttemptArgs.bindingBytes expected | return .null
  let active ← optional (fun p => do AttemptArgs.bound (← bytes p)) actual
  let ledger ← vector AttemptArgs.stored before
  if !decide (AttemptLedger.Unique ledger) || tip.size != 32 then return .null
  let i : IssuedCheck.Context := ⟨o,q,tree,base,1⟩
  let v := DeliveryArgs.verify outer inner
  let (next,fire) := IssuedCheck.applyPass v i wire (active.map FailureSet.Fields.entry)
    (WireAtoms.octets tip) ledger
  return .array [.flag ((IssuedCheck.admit v i wire).isSome),.flag (next != ledger),
    .nat (LiveAttempt.failures (IssuedCheck.target i) next),.flag fire]

def expansion : Value → Option ScopeImage.Expansion
  | .array [.flag whole,files,dirs] => do
    let selected ← vector (fun p => do RepoPath.normalized (← bytes p)) files
    let required ← vector (fun p => do
      let x ← optional (fun p => do RepoPath.normalized (← bytes p)) p
      return x.getD []) dirs
    return ⟨whole,selected,required⟩
  | _ => none

def deletePages (pages : List Value) : Option (List (List DeleteScan.Object)) :=
  pages.mapM fun pg => do
    let .array rows := pg | none
    rows.mapM fun row => do
      let .array [.bytes name,.bytes raw] := row | none
      let k ← WireCbor.utf8 name
      return DeleteScan.Object.mk (k.splitOn "/") raw

def kernelDecision : Nat → List Value → Option Value
  | 10,[.nat n,tail] => return footerValue (PackDecision.footer (← octets tail) n)
  | 11,[.nat n,tail,bs] => rowAt tail n bs
  | 12,[ids,table] => return .flag (PackDecision.fanout (← vector idBytes ids) (← octets table))
  | 13,[digest,.bytes raw] => do
    guard (raw.size ≤ 65536)
    return .flag (PackDecision.pack (← idBytes digest) (raw.toList.map UInt8.toFin))
  | 14,[.nat n,.nat slot] => some (windowAt n slot)
  | 15,[.bytes raw] => return .flag (WireCbor.decode 16 raw).isSome
  | 16,[.nat tag,.bytes raw] => do
    guard (raw.size ≤ 65536)
    return .bytes (WireCbor.preimage (← domains[tag]?) raw)
  | 17,[.nat repo,.nat root,rows,keys] => do
    let index ← vector dependency rows
    guard (index.length ≤ 1024 ∧ (index.map Prod.fst).Nodup)
    guard (index.all fun r => decide (r.2.chunks.length ≤ 128))
    return .flag (DependencyWalk.check index repo root (← numbers keys))
  | 20,[s,.nat p] => return .flag (PathDecision.effective (← scope s) p)
  | 21,[s,rev,changes,path,base] => spliceAt s rev changes path base
  | 22,[paths] => return .flag (RepoPath.check (← vector bytes paths))
  | 23,[u,t,.flag verified] =>
    return .flag (FetchDecision.allow (← fetchUse u) (← grantFields t) verified)
  | 30,[p,s,rs] =>
    return .flag (CheckDecision.satisfied (← check p) (← context s) (← vector receipt rs))
  | 31,[p,s,rs] =>
    return .flag (CheckDecision.window (← check p) (← context s) (← vector receipt rs))
  | 32,[p,a,b,rs] =>
    return .flag (CheckDecision.elide (← check p) (← context a) (← context b) (← vector receipt rs))
  | 40,[g] => return .flag (ApprovalDecision.tierTwo (← locks g))
  | 41,[q] => return .flag (ApprovalDecision.approve (← candidate q))
  | 50,[a,b] => return .flag (PolicyDecision.allowed (← policy a) (← policy b))
  | 60,[n,.nat delta] => return maybeNat (FrameDecision.boundedAdd (← signed n) delta)
  | 61,[h,es] => return .flag (FrameDecision.admit (← header h) (← vector item es))
  | 62,[.nat n,entries] => do
    let answer := FrameDecision.budget n (← vector revocation entries)
    return .array [.nat answer.1,.flag answer.2]
  | 63,[.nat n,past,batch] => do
    return maybeNat (OpenOperations.check n (← vector revocation past) (← vector revocation batch))
  | 64,[.nat base,fs] => return maybeNat (RestoreMaximum.next base (← vector generation fs))
  | 65,[.nat now,.nat base,times,ceilings] => do
    match RestoreMaximum.clock now base (← numbers times) (← numbers ceilings) with
    | none => return .null
    | some (low,high) => return .array [.nat low,.nat high]
  | 66,[.nat n,active,recorded,batch] => do
    let opens ← vector operation active
    let synced ← vector operation recorded
    let proposal ← vector operation batch
    match RecoverySet.plan n opens synced with
    | none => return .null
    | some left => return .array [.array (left.map fun o => .nat o.id),
        .flag (RecoverySet.offer n opens synced proposal)]
  | 67,[.nat repo,h,active,recorded,rows] =>
    return .flag (RecoveryFrame.check (← header h) repo (← vector operation active)
      (← vector operation recorded) (← vector recoveryEntry rows))
  | 68,[.nat checked,.nat head] =>
    return ((OrdinalOffer.decideAt checked head).map Value.flag).getD .null
  | 70,[xs] => return maybeNat (SearchDecision.prefixBoundary (← vector flag xs))
  | 71,[.flag queued,.nat lo,.nat fresh,.nat actual,.nat n] => do
    let decision := SearchDecision.verdict queued lo (← outcomes[fresh]?) (← outcomes[actual]?) n
    return maybeNat (decision.map (fun d => results.idxOf d))
  | 72,[xs,tips,.nat maxBatch,.flag enabled] => do
    let history : SearchDecision.History :=
      ⟨← vector (optional flag) xs,← numbers tips,maxBatch⟩
    return regressionValue (SearchDecision.regression history enabled)
  | 73,[live,report,attempts] =>
    return .flag (QueueAdmission.matchesLive (← optional entryKey live) (← entryKey report)
      (← vector entryKey attempts))
  | 74,[.nat id] =>
    match QueueCodec.encode id with
    | none => some .null
    | some ascii => some (.bytes (ascii.map Nat.toUInt8).toByteArray)
  | 74,[.bytes raw] => some (maybeNat (QueueCodec.decode (raw.toList.map UInt8.toNat)))
  | 75,[r,live,t,fresh] =>
    return resolutionValue (ReservationSweep.resolve (← hold r) (← optional hold live)
      (← tape t) (← optional retry fresh))
  | 76,[live,t,rows] =>
    return .flag (FailureSet.accept (← optional entryKey live) (← failureTarget t)
      (← vector failureRow rows))
  | 77,[.nat repo,history,keys] => do
    let requests ← numbers keys
    let rows ← vector assignment history
    match QueueJournal.replay repo Coordination.initial rows with
    | none => return .null
    | some s => return .array [.nat s.high,.array (requests.map fun k => maybeNat (s.assigned k))]
  | 78,[r,.flag boot,.nat now,read] =>
    return actionValue (ReservationSweep.choose (← hold r) boot now (← optional seen read))
  | 79,[live,t,rows,index,queue] => do
    let events := FailureProjection.events (← optional entryKey live) (← failureTarget t)
      (← vector failureRow rows) (← vector evologOwner index) (← vector stackEntry queue)
    match events with
    | none => return .null
    | some xs => return .array (xs.map fun e => .array [.nat e.id,.flag e.repair])
  | 80,[.nat prior,e,d] =>
    return phaseValue (EffectDecision.decideEffect (← priorPhases[prior]?) (← targetEvidence e)
      (← decision d))
  | 81,[.flag terminal,.nat tag] =>
    return maybeNat (if terminal then (JobKinds.terminalAt tag).map JobKinds.terminal
                    else (JobKinds.recoveryAt tag).map JobKinds.recovery)
  | 82,[.bytes raw] => return .flag (ProtocolCbor.read raw).isSome
  | 83,[.bytes raw] => do
    match WireSettlement.signed raw with
    | none => return .null
    | some (r,body,_) =>
      let qb ← WireCbor.encodeAt 16 (WireCbor.field (r.binding.map WireSettlement.Binding.wire))
      return .array [.bytes (WireCbor.preimage .settlement body),.bytes qb]
  | 84,[.bytes raw,.bytes expected,.flag verified] => do
    let some q := (ProtocolCbor.read expected).bind WireSettlement.binding | return .flag false
    return .flag (WireSettlement.eligible (fun _ _ _ => verified) q raw)
  | 85,[.bytes raw] => return .flag (FrameWire.accept raw)
  | 86,[.bytes raw] => return .flag ((ProtocolCbor.read raw).any FrameWire.hold)
  | 87,[.bytes raw] => do
    match TokenWire.decodeToken raw with
    | none => return .null
    | some (_,body,_) => return .bytes (WireCbor.preimage .capability body)
  | 88,[.bytes raw,.nat now,.flag verified,.flag issuer,.nat kind,.flag actor,.flag live] => do
    guard (kind ≤ 2)
    let s : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => actor,fun _ => issuer,fun _ => live⟩
    return .flag (TokenWire.accept (fun _ _ _ => verified) s now raw).isSome
  | 89,[.bytes raw] => do
    let some s := WireCbor.utf8 raw | return .null
    return .array [.flag (WireFields.ulid s),.flag (ExportNames.sweep (ExportNames.complete s)),
      .flag (ExportNames.isolated s)]
  | 90,[entries] => .flag <$> ProtocolArgs.isolation entries
  | 91,[repos,.nat admin,past,entries] => do
    let h : IdentityBatch.History := ⟨← numbers repos,admin,← vector ProtocolArgs.enroll past⟩
    let es ← vector ProtocolArgs.enroll entries
    return .array [.flag (IdentityBatch.stated h es),.flag (IdentityBatch.guarded h es)]
  | 92,[rows,.nat actor,.nat idem,.nat digest] => do
    return ProtocolArgs.actorResult (← vector ProtocolArgs.issue rows) ⟨actor,idem,digest⟩
  | 93,[.flag relaxed,c,r,live,t,.nat cursor,fresh] => do
    let rule := if relaxed then LandingWorker.Rule.relaxed else .rfc
    return resolutionValue (LandingWorker.after rule (← ProtocolArgs.worker c) (← hold r)
      (← optional hold live) (← tape t) cursor (← retry fresh))
  | 94,[c,r,.nat now] => do
    match LandingWorker.vacant (← ProtocolArgs.worker c) (← hold r) now with
    | .wait => return .array [.nat 0]
    | .commit n => return .array [.nat 1,.nat n]
    | .abort n => return .array [.nat 2,.nat n]
  | 95,[.nat now,prior,.nat limit,.nat expiry,.nat count,.flag committed,.flag sponsor,.flag token,
        .flag cancelled,.flag io,.flag allowed,.flag issuer,.nat bytes] => do
    let row := match ← optional nat prior with
      | none => ReaderPins.Row.spent
      | some stop => .issued ⟨7,stop⟩
    let view : ExportCommit.View :=
      ⟨⟨now,fun _ => row⟩,limit,expiry,count,committed,sponsor,token,cancelled,io,allowed,issuer,bytes⟩
    return .flag (ExportCommit.release 1 view).isSome
  | 96,[.flag sent,.flag residue,.flag removed] => do
    let terminal := ExportCommit.terminate sent
    let ready := ExportCommit.serve (if residue then ["b"] else []) (fun _ => removed)
    return .array [.flag (decide (terminal = .reset)),.flag ready]
  | 97,[.nat tag,s] => LandingArgs.run tag s
  | 98,[k,t,.nat tip,.flag b,.flag c,xs,r,logs,queue] => do
    return AttemptArgs.result (← optional entryKey k) (← failureTarget t) tip b c
      (← vector AttemptArgs.record xs) (← AttemptArgs.record r)
      (← vector evologOwner logs) (← vector stackEntry queue)
  | 99,[.bytes w,.bytes origin,.bytes expected,live,.bytes tip,.nat retries,.flag healthy,
        .flag reusable,.flag verified,ledger] =>
    return AttemptArgs.wireRun w origin expected live tip retries healthy reusable verified ledger
  | _,_ => none

def frameDecision : Nat → List Value → Option Value
  | 100,[.bytes raw,.bytes aux] => do
    match FrameArgs.run raw aux with
    | none => return .null
    | some (stated,plus) => return .array [.flag stated,.flag plus]
  | 101,[.nat n,.bytes roster,.bytes raw] => do
    match CutVector.run n roster raw with
    | none => return .null
    | some (stated,tagged) => return .array [.flag stated,.flag tagged]
  | 102,[s] => AtomicLanding.run s
  | 103,[digest,.bytes raw] => do
    guard (raw.size ≤ 65536)
    let d ← idBytes digest
    return .flag (PayloadWire.read (fun _ => d) (raw.toList.map UInt8.toFin)).isSome
  | 104,[.bytes raw] => return .flag ((ProtocolCbor.read raw).any PackWire.metadata)
  | 105,[.bytes i,.bytes d] => do
    return .flag ((ProtocolCbor.read i).any fun intent => (ProtocolCbor.read d).any (PackWire.matched intent))
  | 106,[.bytes g,.bytes c,.bytes s,.bytes i,.bytes b] => do
    match PrefixExample.compare g c s i b with
    | some facts => return .array (facts.map .flag)
    | none => return .null
  | 107,[.nat tag,.bytes raw] => return ProjectionArgs.record tag raw
  | 108,[.bytes raw] => do
    match ReadWire.signed raw with
    | some (_,body,_) => return .bytes (WireCbor.preimage .blobTicket body)
    | none => return .null
  | 109,[.bytes caller,.bytes wire,useAt,.flag tokenOK,.flag ticketOK,
          .flag active,.flag issuer,.flag actor,.nat kind] =>
    ProjectionArgs.redeem caller wire useAt tokenOK ticketOK active issuer actor kind
  | 110,[.flag db,.flag files,.flag renewed,.flag renamed,.flag staged,.flag src,.flag dst] =>
    return .flag (ExportCommit.done ⟨db,files,renewed,renamed,staged,src,dst⟩)
  | 111,[.flag residue,.flag removed,.flag flushed] =>
    return .flag (ExportCommit.reopened (if residue then ["b"] else []) (fun _ => removed) flushed)
  | 112,[.bytes claims,.bytes frame] => do
    match (TokenWire.body claims).bind (fun c => GrantFootprint.checkPair c frame) with
    | none => return .null
    | some (declared,required) => return .array [.flag declared,.flag required]
  | 113,[.bytes raw] => do
    match DeleteInventory.parse raw with
    | none => return .null
    | some a =>
      let path := fun xs => Value.bytes (String.intercalate "/" xs).toUTF8
      return .array [path (DeleteInventory.journal a),path (DeleteInventory.doneKey a),
        path (DeleteInventory.legacy a)]
  | 114,[.nat stamp,.nat now,.flag segment,.flag pending,.flag landing,.flag backup,.flag hold,
        .flag journal,.flag deleting] => return .flag (DeleteInventory.eligible
      ⟨segment,pending,landing,backup,hold,journal,deleting⟩ stamp now)
  | 115,[.bytes raw] => do
    match SealPages.run raw with
    | none => return .null
    | some yes => return .flag yes
  | 116,[.flag traffic,.flag drained,.nat uploads,.nat landings,.flag quarantine,
        .nat storage,.nat now,.nat epoch,.array rows] => do
    let pins ← rows.mapM fun row => do
      let .array [.nat start,.nat expiry] := row | none
      return Physical.Pin.mk start expiry
    let p : Maintenance.Pause := ⟨traffic,drained,uploads,landings,quarantine,storage,now,pins⟩
    return .array [.flag (Maintenance.canRetire p epoch),.flag (Maintenance.emptyGuard storage epoch),
      .flag (Maintenance.emptyGuard epoch epoch)]
  | 117,[k,t,.nat tip,.flag b,p,s,rs,xs,r] => do
    let choice ← match r with
      | .nat 0 => some PassLifetime.Incoming.infraError
      | .nat 1 => some .uncertain
      | value => (AttemptArgs.record value).map PassLifetime.Incoming.report
    let rows ← vector AttemptArgs.record xs
    let policy ← check p
    let snapshot ← context s
    let receipts ← vector receipt rs
    if !decide (AttemptLedger.Unique rows) then return .null
    let (ledger,decision) := LiveAttempt.route (← optional entryKey k) (← failureTarget t) tip b
      policy snapshot receipts rows choice
    let tag := match decision with
      | .recovery => 0
      | .unchanged => 1
      | .stored => 2
      | .evicted => 3
    return .array [.array (ledger.map fun x => .nat x.fields.attempt),.nat tag,
      .flag (CheckDecision.satisfied policy snapshot receipts)]
  | 118,[.bytes raw,.nat t,.nat now,.nat kind,.flag verified,.flag issuer,.flag sponsor,.flag active,ids] => do
    guard (kind ≤ 1 ∧ now ≥ t ∧ now < JournalFrame.maxSQL)
    let auth : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => true,fun _ => true,fun _ => true⟩
    let later := {auth with issuer := fun _ => issuer, sponsored := fun _ _ => sponsor, active := fun _ => active}
    let saved := GrantBinding.save (fun _ _ _ => verified) auth t raw (← vector nat ids)
    match saved with
    | none => return .null
    | some row => return .array [.bytes row.claims,.array (row.receipts.map .nat),
      .flag (GrantBinding.again later now row)]
  | 119,[.bytes repo,.bytes raw,.array ps] => do
    let repo ← WireCbor.utf8 repo
    let pins ← ps.mapM fun row => do
      let .array [.bytes r,.bytes key,.bytes id,.nat kind,.bytes header,.bytes digest] := row | none
      guard (digest.size = 32)
      return (LandedHeader.Pin.mk (← WireCbor.utf8 r) (← WireCbor.utf8 key) id kind header,digest)
    let hash := fun input => ((pins.find? fun p =>
      decide (WireCbor.preimage .revision p.1.raw = input)).map Prod.snd).getD ByteArray.empty
    return .flag ((ProtocolCbor.read raw).any fun d =>
      LandedHeader.backed hash repo d (pins.map Prod.fst))
  | 120,[.bytes before,.bytes delta,read,write,ancestors,.array resolves,.array supply,
        .array sources,.flag modules,hashes] =>
    ProjectionArgs.publication before delta read write ancestors resolves supply sources modules hashes
  | 121,[.nat tag,.flag sameLease,cache,actual,.nat sync,.flag overflow,.flag event,
      .flag permit,.flag profile,.flag excluded] => do
    let stat : Value → Option Watch.Stat := fun v => do
      let .array [.nat dev,.nat ino,.nat mode,.nat size,.nat mtime,.nat ctime,.nat nlink] := v | none
      return ⟨dev,ino,mode,size,mtime,ctime,nlink⟩
    let op ← [Watch.Op.read,.checkpoint,.submit,.ephemeral,.reset][tag]?
    let x : Watch.Seen := ⟨⟨1,2,1⟩,⟨1,if sameLease then 2 else 1,1⟩,
      ← stat cache,← stat actual,sync,overflow,event,0,1⟩
    return .array ((SlotHandoff.visit op x permit profile excluded).map .flag)
  | 122,[.flag mode,.flag restricted,.flag empty,.flag fresh,.flag same,.flag isolated,
      .flag current,.flag kept,.flag rotated,.flag scan,.flag matchesTree] => do
    let s : SlotHandoff.Cut := ⟨mode,restricted,empty,fresh,same,isolated,current,kept,rotated,scan,matchesTree⟩
    return .array [.flag (SlotHandoff.directories s),.flag (SlotHandoff.potential s),
      .flag (SlotHandoff.issue s)]
  | 123,[.array rows,.nat a,.nat b] => do
    guard (rows.length ≤ 12)
    let d ← rows.mapM fun row => do
      let .array [.bytes id,.nat gen,ps] := row | none
      return MergeBases.Vertex.mk id gen (← vector nat ps)
    if a < d.length && b < d.length && MergeBases.valid d &&
        d.all (fun v => decide v.parents.Nodup) then
      return .array ((MergeBases.bases d a b).map .nat)
    else return .null
  | 124,[.nat cursor,.nat epoch,.nat scope,.array events] => do
    let s : RetractEpoch.Cut := ⟨cursor,epoch,scope⟩
    if !(decide (RetractEpoch.safe s)) || cursor + events.length ≥ JournalFrame.maxSQL then
      return .null
    let actions := events.mapM fun row => do
      let .array [.nat width,.flag hit] := row | none
      RetractEpoch.which width hit
    match actions with
    | none => return .null
    | some xs =>
      let t := RetractEpoch.replay s xs
      return .array [.nat t.cursor,.nat t.epoch,.nat t.scope,.nat (RetractEpoch.current t)]
  | 125,[.flag opt,.bytes path,.flag driver,.flag exec,.flag syntaxOK,.nat kind] => do
    return .flag (ProseGuard.eligible opt path driver exec syntaxOK (← regions[kind]?))
  | 126,[allow,deny,scope,.flag live,.bytes target] => do
    let path : Value → Option BonsaiWire.Path := fun v =>
      match v with
      | .null => some []
      | _ => ProjectionArgs.pathAt v
    let g : ScopeRoots.Grant := ⟨← vector path allow, ← vector path deny⟩
    let p ← RepoPath.normalized target
    let scopes ← vector path scope
    let ok := ScopeRoots.release g live scopes
    let (id,txt) := ProjectionWire.logs ok (some target) "failure"
    return .array [.flag (ScopeRoots.read g p),.flag (ScopeRoots.entire g p),
      .flag ok,.flag id.isSome,.flag (!txt.isEmpty)]
  | 127,[.flag busy,.nat checked,.nat length,.nat prev,.nat tip] => do
    let linked := decide (prev = tip)
    return .array [.flag (ShardAppender.free busy checked length && linked),
      .flag (ShardAppender.won checked length && linked),.flag (decide (checked < length))]
  | 128,[.bytes origin,.array events,.array blocked,.bytes token,.nat now,.flag verified] => do
    let history ← events.mapM fun v => do
      let .array [.bytes raw,.flag ok] := v | none
      return (raw,ok)
    let denied ← blocked.mapM fun v => do
      let .bytes raw := v | none
      let value ← ProtocolCbor.read raw
      guard (FrameWire.subject value)
      FrameKeys.subject value
    match RootProjection.project origin history with
    | none => return .null
    | some s =>
      let accepted := RootProjection.accept (fun _ _ _ => verified) s denied now token
      return .array [.nat s.names.length,.nat s.keys.length,.flag accepted.isSome]
  | 129,[active,.array actions] => do
    let admins ← vector nat active
    let xs ← actions.mapM fun a => do
      let .array [.nat t,.nat caller,.nat key] := a | none
      return AdminFrame.Removal.mk t caller key
    return .array [.flag (AdminFrame.eligible admins xs),.flag (AdminFrame.guarded admins xs)]
  | 130,[.bytes raw] => do
    let some s := WireCbor.utf8 raw | return .null
    return .array [.flag (WireFields.identifier true s),.flag (WireFields.identifier false s),
      .flag (WireFields.ulid s),.flag (WireFields.scopedName s)]
  | 131,[.nat n,src,.nat tag,dst] => do
    return .flag (← FiniteGraph.step (← graph n) (← numbers src) tag (← numbers dst))
  | 132,[.nat n,src,.flag idle,edges] => do
    return .flag (← FiniteGraph.compareAt (← graph n) (← numbers src) idle (← vector numbers edges))
  | 133,[.nat n,seeds] => do
    return .flag (FiniteGraph.same (← graph n).starts (← vector numbers seeds))
  | 134,[k,t,.nat tip,.flag healthy,p,s,rs,xs,r] => do
    let key ← optional entryKey k
    let goal ← failureTarget t
    let old ← vector AttemptArgs.record xs
    let row ← AttemptArgs.record r
    let rule ← check p
    let snap ← context s
    if !PassLifetime.aligned goal rule snap || !decide (AttemptLedger.Unique old) then return .null
    let live := CheckDecision.satisfied rule snap (← vector receipt rs)
    let out := fun a : AttemptLedger.Ledger × Bool =>
      Value.array [.array (a.1.map fun x => .nat x.fields.attempt),.flag a.2]
    return .array [.flag live,.nat (LiveAttempt.failures goal old),
      out (AttemptLedger.deliver key goal tip healthy live old row),
      out (LiveAttempt.update key goal tip healthy live old row)]
  | 135,[path,.flag z,.nat n,.bytes digest,.nat cap,.bytes expected,rs,auth] => do
    let path ← optional (fun p => do WireCbor.utf8 (← bytes p)) path
    let allowed ← vector flag auth
    let raws ← vector bytes rs
    guard (expected.size ≤ 65536 ∧ raws.length ≤ 64)
    let h : ProjectedStream.Header := ⟨path,z,n,digest⟩
    let some parts := raws.mapM ProjectedStream.parse | return .null
    if allowed.length != parts.length || !allowed.all id then return .null
    let verify := fun (_ : ProjectedStream.Header) payload => decide (payload = expected.data.toList)
    match ProjectedStream.finish verify cap h parts with
    | none => return .null
    | some bs => return .bytes ⟨bs.toArray⟩
  | 136,[.bytes raw] => do
    let some name := WireCbor.utf8 raw | return .null
    if !WireFields.identifier true name then return .null
    let (a,b) := LocalNames.stored name
    return .array [.bytes ⟨(a.map Nat.toUInt8).toArray⟩,.bytes ⟨(b.map Nat.toUInt8).toArray⟩]
  | _,_ => none

def companionDecision : Nat → List Value → Option Value
  | 137,[.nat tag,.bytes raw] => return .flag (← DeliveryArgs.check tag raw)
  | 138,[.bytes raw] => do
    if (ReceiptWire.read raw).isSome then return .bytes (WireCbor.preimage .receipt raw)
    return .null
  | 139,[.bytes raw,.flag settlementOK,.flag receiptOK] =>
    return DeliveryArgs.settle raw settlementOK receiptOK
  | 140,[.bytes raw,.bytes job,.flag verified] => return DeliveryArgs.recover raw job verified
  | 141,[.bytes raw,.bytes actor,.nat gen,.nat now,.flag verified,.bytes hash,.bytes frame] =>
    return DeliveryArgs.command raw actor gen now verified hash frame
  | 142,[.bytes raw] => return DeliveryArgs.policy raw
  | 143,[.nat maxBatch,.bytes raw,.flag auto,.bytes owner] =>
    return DeliveryArgs.report maxBatch raw auto owner
  | 144,[.bytes origin,.bytes settled,.nat prior,.nat after] =>
    return .flag (DeliveryArgs.completion origin settled prior after)
  | 145,[.bytes repo,cs,rs,table] => do
    return booleans (DeliveryHistory.audit (← digestLookup table) (← WireCbor.utf8 repo)
      (← vector bytes cs) (← vector bytes rs))
  | 146,[.bytes raw,rows,table] => do
    let some d := ProtocolCbor.read raw | return .null
    return booleans (RawInventory.evidence (← vector packRow rows) (← digestLookup table) d)
  | 147,[.bytes failed,.bytes recover] =>
    return (DeliveryHistory.sameAttempt failed recover).map Value.flag |>.getD .null
  | 148,[.bytes raw,.nat now,.nat kind,.flag verified,.flag live,.flag dict,parts,table] => do
    let s : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => live,fun _ => live,fun _ => live⟩
    let some c := TokenWire.accept (fun _ _ _ => verified) s now raw | return .null
    return booleans (ProjectionContext.probe (← digestLookup table) c dict (← vector bytes parts))
  | 149,[.bytes raw,.nat now,.nat kind,.flag verified,.flag live,paths] => do
    let s : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => live,fun _ => live,fun _ => live⟩
    let some c := TokenWire.accept (fun _ _ _ => verified) s now raw | return .null
    let ps ← vector (optional fun p => do WireCbor.utf8 (← bytes p)) paths
    let some valid := ps.mapM ProjectionContext.rootPath | return .null
    let some grant := ScopeRoots.policy c | return .null
    return .array [.flag c.full,.array (valid.map fun p => .flag (ScopeRoots.effective c p)),
      .array (valid.map fun p => .flag (ScopeRoots.entire grant p))]
  | 150,[.nat kind,.nat n,.bytes raw] => do
    guard (1 ≤ kind ∧ kind ≤ 6)
    let some h := ZstdHeader.parse raw.toList | return .null
    let valid := ZstdHeader.beforeDecode ⟨0,raw.size+3,n,kind⟩ h && decide (kind ≠ 5)
    return .array [.nat h.flag,.flag h.single,.nat h.plain,.nat h.window,.nat h.dictionary,
      .flag h.checksum,.nat h.consumed,.flag valid,.flag (valid && decide (h.flag = 1))]
  | 151,[.bytes raw,.nat n,.nat fp,.bytes bs] => do
    if raw.size != 2048 || n ≥ ChunkWire.maximum || (n == 0 && fp != 0) then return .null
    let s := FastCDC.scan (FastCDC.table raw) ⟨n,fp.toUInt64,[]⟩ bs.toList
    return .array [.nat s.count,.nat s.fp.toNat,.array (s.emitted.reverse.map .nat),
      .array ((FastCDC.completeCuts s).map .nat)]
  | 152,[.nat b] => do
    guard (b < 256)
    return .bytes (FastCDC.input b.toUInt8)
  | 153,[.flag req,.nat i,.nat j,.bytes job,.bytes spec,.bytes close] => do
    let some o := ProtocolCbor.read job | return .null
    let some p := ProtocolCbor.read spec | return .null
    let some s := ProtocolCbor.read close | return .null
    return booleans (AsyncDispatch.compare req i j o p s)
  | 154,[.nat i,.nat e] => do
    guard (i < 4 ∧ e < 4)
    return .nat (LedgerGraph.localStep i e)
  | 155,[.bytes repo,.bytes spec,.bytes policy,.flag narrow,left,right,receipts,d] =>
    receiptDecision repo spec policy narrow left right receipts d
  | 156,[.bytes job,.bytes expected,.bytes tree,.bytes base,.bytes wire,active,.bytes tip,rows,
        .flag outer,.flag inner] =>
    queuePass job expected tree base wire active tip rows outer inner
  | 157,[.bytes repo,.bytes raw,.bytes strict,.bytes parity,.bytes neg,
        .array [.flag a,.flag b,.flag c],lookup,.bytes job,.bytes spec,.bytes fixture,
        .nat n,.flag tests,.array [allowed,denied,.nat epoch,.nat g,.nat h]] => do
    let d ← digestLookup lookup
    let some r := WireCbor.utf8 repo | return .null
    let some q := (ProtocolCbor.read raw).bind (QualificationRecords.fields r) | return .null
    let some o := (ProtocolCbor.read job).bind WireSettlement.origin | return .null
    let some x := QualificationRecords.collect d (fun _ _ _ => a) (fun _ _ _ => b)
      (fun _ _ _ => c) q strict parity neg | return .null
    let i : QualificationRecords.Issuance := ⟨o,spec,fixture⟩
    let cut : QualificationRecords.Cut := ⟨← vector bytes allowed,← vector bytes denied,epoch,g,h⟩
    return .array [.flag (QualificationRecords.evidence q i n tests x),.flag (QualificationRecords.active cut x)]
  | 158,[.nat created,.nat now,.nat old,.nat next,rows,.flag fenced] => do
    return .flag (UploadCommit.refreshOK created now old next (← numbers rows) fenced)
  | 159,[.flag localDisk,.bytes key,.array pages] => do
    let some p := WireCbor.utf8 key | return .null
    let inventory ← deletePages pages
    return ((DeleteScan.recover localDisk inventory p).map Value.flag).getD .null
  | 160,[.nat generation,.nat high] => do
    match Incarnation.reserve ⟨generation,high⟩ with
    | none => return .null
    | some (t,idName) =>
      let restored := Incarnation.decode idName
      return .array [.bytes idName.toUTF8,.nat t.high,.nat restored.1,.nat restored.2]
  | 161,[.nat peer,.flag amended] => do
    guard (peer ≤ 8)
    let ok := PromotionGraph.admits peer
    return .array [.flag (ok amended),.flag (ok false),.flag (ok true)]
  | 162,[.flag together,.flag reverse] => some (.flag (PromotionGraph.prior together reverse))
  | 163,[.bytes cut,.bytes raw] => do
    let some (.array [.array ids,.array roles,.array excluded]) := ProtocolCbor.read cut | return .null
    let s : AdminCut.State := ⟨← ids.mapM FrameArgs.repositoryId,← roles.mapM FrameArgs.repositoryId,
      ← excluded.mapM FrameArgs.repositoryId⟩
    let some (a,b) := AdminCut.evaluate s raw | return .null
    return .array [.flag a,.flag b]
  | 164,[.bytes cut,.array votes] => do
    let some s := (ProtocolCbor.read cut).bind OwnerVotes.parse | return .null
    return .flag (OwnerVotes.validate s (← votes.mapM signedInput)).isSome
  | 165,[.nat limit,.bytes session,.bytes landed,.flag auto] => do
    let some s := (ProtocolCbor.read session).bind (RegressionWire.parse limit) | return .null
    let some (.array rows) := ProtocolCbor.read landed | return .null
    let some xs := rows.mapM RegressionHistory.row | return .null
    let result := RegressionHistory.emit s xs auto
    let outer := (ProbePath.first s.history).map Value.nat
    let inner := (ProbePath.second s.history).map Value.nat
    return .array [.array outer,.array inner,.flag (RegressionHistory.changed xs),
      ((result.bind (WireCbor.encodeAt 16)).map Value.bytes).getD .null]

  | 166,[.array [.nat gen,.nat now,.flag grant,.flag lock],
           .array [.nat g,.nat fence,.nat owner,.nat start,.nat stop],
           .array [.nat epoch,.nat sequence,.nat actor],.nat high,.nat later] => do
    let s : LeaseDrain.View := ⟨gen,now,grant,lock⟩
    let r : LeaseDrain.Row := ⟨⟨g,fence,owner⟩,start,stop⟩
    let t : ResourceFence.Token := ⟨epoch,sequence,actor⟩
    let emit (row : Option LeaseDrain.Row) := (row.map fun x => Value.array
      [.nat x.key.generation,.nat x.key.fence,.nat x.key.owner,.nat x.start,.nat x.stop]).getD .null
    return .array [.flag (LeaseDrain.current s r),emit (LeaseDrain.renew s r t later),
      emit (LeaseDrain.acquire s (some r) high actor later)]

  | 167,[.bytes raw,.bytes ext,.nat generation,.bytes event] => do
    let some (.array rows) := ProtocolCbor.read raw | return .null
    let some key := WireCbor.utf8 ext | return .null
    let some id := WireCbor.utf8 event | return .null
    let some (a,b) := ClaimBook.inspect rows key generation id | return .null
    return .array [.flag a,.flag b]
  | 168,[.bytes saved,.bytes next,.bytes sample,worker,entries,.nat cursor,
           .nat now,.nat duration,.flag admitted,.flag issuer,.nat kind,.flag actor,.flag live] => do
    let some a := (ProtocolCbor.read saved).bind Resample.read | return .null
    let some b := (ProtocolCbor.read next).bind Resample.read | return .null
    let some (.array rows) := ProtocolCbor.read sample | return .null
    let some fresh := ConsumerCut.readList rows | return .null
    let s : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => actor,fun _ => issuer,fun _ => live⟩
    let t : ReservationSweep.Tape := ⟨a.row.repo,a.row.checked,← vector (vector seen) entries⟩
    return .flag (Resample.rebind s (← ProtocolArgs.worker worker) a b fresh t cursor now duration admitted)
  | _,_ => none

def joinedDecision : Nat → List Value → Option Value
  | 169,[.bytes raw,state,prior,roots,cuts,members] =>
    return (OfflineArgs.run raw state prior roots cuts members).getD .null
  | 170,[.bytes record,.bytes manifest,.bytes booked,.bytes obs] =>
    return ((BackupBundle.run record manifest booked obs).map Value.flag).getD .null
  | 171,[.bytes origin,.array events,.array blocked,.bytes token,.nat now,.flag verified,
           .bytes key,.bytes allocation,.flag spent,.nat prior,.nat due,.nat ceiling,.nat count,
           .flag committed,.flag permission,.flag cancelled,.flag io,.nat size] => do
    let history ← events.mapM fun v => do
      let .array [.bytes raw,.flag ok] := v | none
      return (raw,ok)
    let denied ← blocked.mapM fun v => do
      let .bytes raw := v | none
      let value ← ProtocolCbor.read raw
      guard (FrameWire.subject value)
      FrameKeys.subject value
    let some s := RootProjection.project origin history | return .null
    let some path := WireCbor.utf8 key | return .null
    let some a := ExportAuthority.parse path allocation | return .null
    let ledger : ExportAuthority.Ledger := fun p => if spent && p == path then some allocation else none
    let before := ReaderPins.Row.issued ⟨7,prior⟩
    let v : ExportCommit.View :=
      ⟨⟨now,fun _ => before⟩,ceiling,due,count,committed,true,true,cancelled,io,permission,true,size⟩
    let cut := ExportAuthority.checked v (fun _ _ _ => verified) s denied token a
    return .array [.flag (ExportAuthority.allocate ledger path allocation).isSome,
      .flag (ExportCommit.release 1 cut).isSome]

  | 172,[.nat tag,.flag parsed,.flag shared,.flag existing,.flag kept,.flag outside,
           .flag named,baseOrder,leftOrder,rightOrder,base,left,right] => do
    let kinds : List MergeSearch.Construct := [.json,.toml,.rustItem,.rustUse,.importSpecifier,
      .importDeclaration,.enumVariant,.structField,.matchArm,.sequence,.array,.sql,.other]
    let facts : SyntaxSite.Input := ⟨← kinds[tag]?,parsed,shared,existing,kept,outside,named,
      ← numbers baseOrder,← numbers leftOrder,← numbers rightOrder,
      ← vector pair base,← vector pair left,← vector pair right⟩
    return .array [.flag (SyntaxSite.admissible facts),.flag (SyntaxSite.disjoint facts),
      .flag (SyntaxSite.allow facts)]
  | 173,[.flag mode,.nat uid,.nat lease,spent,.nat next,occupied,.flag fresh,.flag isolated,
           .flag reboot,.flag restricted,.nat newLease,.flag granted,.flag kept,.flag scan,.flag matchesTree] => do
    let s : SlotAudit.State := ⟨mode,uid,lease,← numbers spent,false,true⟩
    let some r := SlotAudit.retire s next (← numbers occupied) fresh isolated | return .null
    let t := if reboot then SlotAudit.reboot r else r
    let request : SlotAudit.Reset := ⟨restricted,granted,kept,scan,matchesTree⟩
    let decision := SlotAudit.handoff t request newLease
    return .array [.nat t.uid,.array (t.spent.map Value.nat),.flag t.fenced,.flag t.hints,.flag decision.isSome]
  | 174,[.bytes claim,.bytes query,.bytes input] => do
    let some hits := SearchCut.evaluate claim query input | return .null
    return .array (hits.map Value.bytes)
  | 175,[.bytes raw,table,.nat g,prior,.nat g',next] => do
    return booleans (KernelTraceWire.audit (← digestLookup table)
      ⟨g,← numbers prior⟩ ⟨g',← numbers next⟩ raw)
  | 176,[.nat g,prior,.nat g',next,.flag reset] => do
    let some events := KernelTraceWire.batch ⟨g,← numbers prior⟩ ⟨g',← numbers next⟩ reset | return .null
    return .nat events.length
  | 177,[.bytes raw,.bytes key,members,lookup,path,.flag dict] => do
    let store ← treeStore members lookup
    let some c := TokenWire.body raw | return .null
    let p ← optional (fun p => do WireCbor.utf8 (← bytes p)) path
    let some segments := ProjectionContext.rootPath p | return .null
    let some (rows,node,direct) := VisibleTree.query store key c segments dict | return .null
    return .array [rowPaths rows,.bytes node.id,.bytes node.raw,.flag direct]
  | 178,[.bytes raw,.bytes token,.nat now,.nat kind,.flag verified,.flag live,
          .nat gen,.bytes repo,.bytes change,.bytes session,.bytes owner,heads,base,fresh,
          .flag modules,members,lookup] => do
    let s : SubmitTree.Cut := ⟨← treeStore members lookup, gen,← WireCbor.utf8 repo,
       ← WireCbor.utf8 change,← vector bytes heads,← optional bytes base,
       ← WireCbor.utf8 session,← WireCbor.utf8 owner,← vector bytes fresh,modules⟩
    let registry : TokenWire.Live := ⟨fun _ => 0,fun _ => TokenWire.principal kind,
      fun _ _ => live,fun _ => live,fun _ => live⟩
    let some r := SubmitTree.issue (fun _ _ _ => verified) registry s raw token now | return .null
    return .array [.bytes r.revision,.bytes r.header,.bytes r.node.id,.bytes r.node.raw]
  | 179,[.bytes raw,.bytes key,members,lookup,.bytes path,decompressed,.bytes z1,.bytes z2] => do
    let store ← treeStore members lookup
    let some c := TokenWire.body raw | return .null
    let pairs ← vector (fun p => do
      let .array [.bytes z,.bytes plain] := p | none
      return (z,plain)) decompressed
    guard (pairs.map Prod.fst).Nodup
    let unz := fun z => (pairs.find? fun p => decide (p.1 = z)).map Prod.snd
    let some a := FrameSelection.compare store c key (← WireCbor.utf8 path) unz z1 z2 | return .null
    return .array (a.map Value.nat)
  | 180,[es,roots,claimed] => do
    return .flag (Reachability.verify (← vector pair es) (← numbers roots) (← numbers claimed))
  | 181,[record] => do
    let a ← assigned record
    let some v := LockFacts.read a | return .null
    return .array [.nat v.format,.nat v.packages.length,.nat v.edges.length,.nat v.required.length]
  | 182,[b,a,p,r,files,declared,prior,next,manifests] => do
    let some base := LockFacts.read (← assigned b) | return .null
    let some approved := LockFacts.read (← assigned a) | return .null
    let some prev := LockFacts.read (← assigned p) | return .null
    let some out := LockFacts.read (← assigned r) | return .null
    return .flag (LockFacts.accepted ⟨base,approved,prev,out,← vector manifest manifests,
      ← numbers files,← numbers declared,← numbers prior,← numbers next⟩)
  | 183,[.bytes origin,.array events,.array blocked,.bytes token,.nat now,.flag verified,
           .bytes review,.bytes repo,.bytes change,heads,.flag ready,.nat requiredRole,
           .flag human,.flag separate,members,lookup] => do
    let history ← events.mapM fun v => do
      let .array [.bytes raw,.flag ok] := v | none
      return (raw,ok)
    let denied ← blocked.mapM fun v => do
      let .bytes raw := v | none
      let value ← ProtocolCbor.read raw
      guard (FrameWire.subject value)
      FrameKeys.subject value
    let some roots := RootProjection.project origin history | return .null
    let s : ReviewGrant.Cut := ⟨roots,denied,← treeStore members lookup,← WireCbor.utf8 repo,
      ← WireCbor.utf8 change,← vector bytes heads,ready,requiredRole,⟨human,separate⟩,now⟩
    return .flag (ReviewGrant.issue s (fun _ _ _ => verified) token review).isSome
  | 184,[left,right,.nat n,.flag owner] => do
    let some yes := PolicyProjection.authorize (← policyInput left) (← policyInput right) n owner | return .null
    return .flag yes
  | 185,[.nat gen,.bytes repo,.bytes branch,tip,.bytes rev,.bytes base,.bytes final,
          .nat ceiling,.nat now,.nat window,.flag owner,left,right,disabled,waive,lookup] => do
    let pos : DualChecks.Position := ⟨gen,← WireCbor.utf8 repo,← WireCbor.utf8 branch,
      ← optional bytes tip,rev,base,final,ceiling,now,window,owner⟩
    let some exception := optional waiver waive | return .null
    return .flag (DualChecks.accept (← digestLookup lookup)
      ⟨pos,← atSide left,← atSide right,← stringList disabled,exception⟩)
  | 186,[.bytes key,.nat levels,members,lookup] => do
    let some (files,dirs) := ScopeCapacity.counts (← treeStore members lookup) key levels | return .null
    return .array [.nat files,.nat dirs,.flag (decide (files ≤ 65536 ∧ dirs ≤ 65536))]
  | 187,[.bytes key,.bytes raw,.bytes digest,selected,members,lookup] => do
    let s ← treeStore members lookup
    let some c := expansion selected | return .null
    let some y := ScopeImage.checkDigest s c key raw digest | return .null
    return .array [.nat y.files.length,.nat y.directories.length]
  | 188,[.bytes repo,.bytes rev,.bytes tree,.bytes job,.bytes settled,.bytes pub,rows,lookup,.flag verified] => do
    let some (out,_) := BuildClosure.replay (← digestLookup lookup) (← vector packRow rows)
      (fun _ _ _ => verified) (← WireCbor.utf8 repo) rev tree job settled pub | return .null
    return .array [.bytes out.key,.nat out.receipt.started,.nat out.receipt.settled,.nat out.ids.length]
  | 189,[.bytes repo,.bytes record,.bytes negative,.bytes spec,.bytes fixture,.bytes specId,
          .bytes strict,.bytes whole,selected,.flag tests,allowed,denied,.nat epoch,.nat g,.nat h,
          rows,lookup,.flag verified] => do
    let some job := (ProtocolCbor.read negative).bind WireSettlement.origin | return .null
    let some x := expansion selected | return .null
    let c : QualificationCut.Context := ⟨⟨← vector bytes allowed,← vector bytes denied,epoch,g,h⟩,
      job,fixture,specId,spec,strict,whole,x,tests⟩
    let some (_,q,_) := QualificationCut.inspect (← digestLookup lookup) (← vector packRow rows)
      (fun _ _ _ => verified) c (← WireCbor.utf8 repo) record | return .null
    return .array [.bytes q.tree,.bytes q.strictId,.bytes q.parityId,.bytes q.negativeId]
  | 190,[control,commands,repository,rows,.bytes policy,.bytes approval,.bytes approver,.bytes lander,
         .flag ready,.array [.bytes negative,.bytes spec,.bytes fixture,.bytes specId,.bytes strict,
           .bytes whole,selected,.flag tests],
         .array [.bytes header,.bytes manifest,.bytes nextApproval,.bytes failed,.bytes recovery,.bytes recoverJob],
         lookup,.flag verified] => do
    let some driver := (ProtocolCbor.read negative).bind WireSettlement.origin | return .null
    let some later := (ProtocolCbor.read recoverJob).bind WireSettlement.origin | return .null
    let some x := expansion selected | return .null
    let c : QualificationCut.Context := ⟨⟨[],[],0,0,0⟩,driver,fixture,specId,spec,strict,whole,x,tests⟩
    let q : ExampleQueue.ProofInputs := ⟨header,manifest,nextApproval,failed,recovery,later⟩
    let data : ExampleReplay.ProofInputs := ⟨← vector bytes control,← vector bytes commands,
      ← vector bytes repository,← vector packRow rows,policy,approval,approver,lander,ready,c,q⟩
    let some result := ExampleReplay.replay (← digestLookup lookup) (fun _ _ _ => verified) data | return .null
    return .array [.bytes result.revision,.bytes result.buildId,.nat result.binding.admission,
       .nat result.binding.attempt]
  | 191,[before,after] => do
    let s ← ReaperGraph.decode (← numbers before)
    let t ← ReaperGraph.decode (← numbers after)
    let v := ReaperGraph.view t
    let visible : Value := .array [.nat t.phase,.flag (t.due != 0),.flag (ReaperGraph.unresolved t != 0),
      .flag (t.copy != 0),.flag (t.present != 0)]
    return .array [visible,.flag (ReaperGraph.covered t (ReaperGraph.unresolved t)),
      .flag (t.phase == 1 || ReaperGraph.covered t t.due),.flag (ReaperGraph.view s == v)]
  | 192,[.flag localDisk,.bytes name,.bytes record,.bytes key,.nat stamp,.nat now,
             .array [catalog,.array pending,landing,backups,holds,journal,deleting]] => do
    let p ← WireCbor.utf8 key
    let x := DeleteScan.Object.mk ((← WireCbor.utf8 name).splitOn "/") record
    let rows ← pending.mapM fun row => do
      let .array [.bytes k,d] := row | none
      let expiry : Option Nat ← match d with
        | .null => some none
        | .nat n => some (some n)
        | _ => none
      return (← WireCbor.utf8 k,expiry)
    let c : OrphanCut.Cut := ⟨← stringList catalog,rows,← stringList landing,← stringList backups,
      ← stringList holds,← stringList journal,← stringList deleting⟩
    return .flag (OrphanCut.authorize localDisk c p stamp now x).isSome
  | 193,[.flag localDisk,.array pages,required,verified,previous] => do
    let db : DeleteSafety.Image := ⟨← stringList required,← stringList verified,← stringList previous⟩
    return .flag (DeleteSafety.permits localDisk (← deletePages pages) db)
  | 194,[.bytes raw,.bytes job,.nat dispatch,.nat committed,.bytes kept,.flag outer,.flag inner] => do
    let some o := DeliveryArgs.origin job | return .null
    let some k := ProtocolCbor.read kept | return .null
    let r := StopEvidence.admission (DeliveryArgs.verify outer inner) o dispatch committed raw k
    return booleans (r.map (fun x => [x.1,x.2]))
  | 195,[.nat kind,.flag same,.flag valid,.nat fence,.flag deploy,.flag effect,.flag fresh,.nat phase] => do
    guard (kind ≤ 2 ∧ fence ≤ 7 ∧ phase ≤ 3)
    return booleans (some (CleanupGraph.outputs phase kind same valid fence deploy effect fresh))
  | 196,[.bytes repo,.bytes tree,required,.array policies,.array sources,.nat stamp,.nat first,
         .bytes prior,store,lookup] => do
    let probes ← policies.mapM fun v => do
      let .array [.bytes id,.bytes spec,.bytes policy,.flag narrow,cut] := v | none
      return PromotionClock.Probe.mk (← WireCbor.utf8 id) spec policy narrow (← inputCut cut) []
    let rows ← sources.mapM fun row => do
      let .array [.bytes job,.bytes outcome,.flag verified] := row | none
      return PromotionClock.Source.mk job outcome (fun _ _ _ => verified)
    return booleans (PromotionClock.decisions (← digestLookup lookup) (← vector packRow store)
      (← WireCbor.utf8 repo) tree (← stringList required) probes rows stamp first prior)
  | 197,[.bytes repo,.bytes pins,packs,lookup,observed,.flag literal,.bytes table,.array probes] => do
    return (CatalogArgs.answer (← digestLookup lookup) (← WireCbor.utf8 repo) (← vector packRow packs)
      pins (← vector CatalogArgs.observation observed) literal table probes).getD .null
  | 198,[.bytes repo,.bytes pins,packs,.array table,.bytes gear,.array probes] => do
    let store ← vector packRow packs
    let some keys := CatalogArgs.commitments store table | return .null
    return (CatalogArgs.answer (← digestLookup keys) (← WireCbor.utf8 repo) store
      pins [] true gear probes).getD .null
  | 199,[.bytes repo,.bytes dep,.bytes step,.bytes rel,.bytes wire,lookup] => do
    let x : DeployIdentity.Operation := ⟨← WireCbor.utf8 repo,← WireCbor.utf8 dep,← WireCbor.utf8 step,← WireCbor.utf8 rel⟩
    let some input := DeployIdentity.protocol x | return .null
    let entry := DeployIdentity.project (← digestLookup lookup) x.repo wire
    return .array [.bytes (DeployIdentity.rfc x),.bytes input,.flag (entry.any fun b => decide (b.op = x))]
  | 200,[names,modes,.bytes oid,.nat parents] => do
    return booleans (some (GitAdmission.probe (← vector bytes names) (← vector nat modes) oid parents))
  | 201,[.bytes first,.bytes view1,.bytes second,.bytes view2] =>
    return booleans (ReleaseAllocation.pair first view1 second view2)
  | 202,[row] => do
    let s ← AllocationGraph.decode (← numbers row)
    return .array [.nat s.generation,.nat s.high,.flag (s.lateA != 0 || s.lateB != 0),
      .flag (AllocationGraph.done s),.flag (AllocationGraph.separate s)]
  | _,_ => none

-- Keep pattern compilation local to each operation range.
def evaluate (op : Nat) (args : List Value) : Option Value :=
  if op < 100 then kernelDecision op args
  else if op < 137 then frameDecision op args
  else if op < 169 then companionDecision op args
  else if op < 203 then joinedDecision op args
  else if op < 216 then LogOracle.compute op args
  else if op < 220 then DecisionOracle.compute op args
  else if op < 227 then TrainOracle.compute op args
  else if op < 234 then ContentOracle.compute op args
  else if op < 235 then MixedOracle.compute op args
  else if op < 237 then LookupOracle.compute op args
  else if op < 239 then EvidenceOracle.compute op args
  else if op < 240 then DelegationOracle.compute op args
  else if op < 242 then DerivedOracle.compute op args
  else if op < 243 then ReceiptOracle.compute op args
  else if op < 244 then QueueOracle.compute op args
  else if op < 252 then BoundaryOracle.compute op args
  else RefinementOracle.compute op args

def request : Value → Option Value
  | .array (.nat 1 :: .nat op :: args) => evaluate op args
  | _ => none

def response (raw : ByteArray) : Value :=
  match decode raw with
  | none => .array [.nat 1,.nat 1]
  | some value =>
    match request value with
    | none => .array [.nat 1,.nat 2]
    | some result => .array [.nat 1,.nat 0,result]

-- This is the selector layer on decoded test arguments. Projection
-- from real journal entries carries the additional FrameKeys premises.
theorem selectors (xs : List Footprints.SetPair) :
    evaluate 90 [.array (xs.map ProtocolArgs.project)] = some (.flag true) ↔
      xs.length ≤ 32 ∧ xs.Pairwise Footprints.Independent := by
  rw [← ProtocolArgs.isolationExact]
  change (Value.flag <$> ProtocolArgs.isolation (.array (xs.map ProtocolArgs.project))) = _ ↔ _
  cases ProtocolArgs.isolation (.array (xs.map ProtocolArgs.project)) with
  | none => simp
  | some value => simp

theorem transport (ok : response raw = .array [.nat 1,.nat 0,answer]) :
    ∃ op args, encode (.array (.nat 1 :: .nat op :: args)) = some raw ∧
      evaluate op args = some answer := by
  unfold response at ok
  split at ok
  · simp at ok
  · rename_i value parsed
    split at ok
    · simp at ok
    · rename_i output typed
      have eq : output = answer := by injection ok with h; simp at h; exact h
      subst output
      unfold request at typed
      split at typed
      · exact ⟨_,_,(canonical parsed).2.1,typed⟩
      · contradiction

theorem badBytes (bad : decode raw = none) :
    response raw = .array [.nat 1,.nat 1] := by simp [response,bad]

theorem badSchema (parsed : decode raw = some x) (bad : request x = none) :
    response raw = .array [.nat 1,.nat 2] := by simp [response,parsed,bad]

-- Read exactly one bounded frame even when the pipe supplies short
-- fragments. A truncated frame loses synchronization and stops the stream.
def readN (input : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  while data.size < n do
    let part ← input.read (n-data.size).toUSize
    if part.size = 0 then break
    data := data ++ part
  return data

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let length ← readN input 4
    if length.size = 0 then break
    unless length.size = 4 do throw (IO.userError "Incomplete oracle frame header")
    let n := unsigned length
    if n > maxFrame then throw (IO.userError "Oversized oracle frame")
    let raw ← readN input n
    unless raw.size = n do throw (IO.userError "Incomplete oracle frame")
    let some reply := encode (response raw) | throw (IO.userError "Unencodable oracle response")
    output.write (bigEndian 4 reply.size ++ reply)
    output.flush

#print axioms selectors
#print axioms transport
#print axioms badBytes
#print axioms badSchema
end Wvn.Oracle
