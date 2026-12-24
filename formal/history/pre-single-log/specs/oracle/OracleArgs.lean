import OracleCbor
import PackDecision
import FetchDecision
import RepoPath
import DependencyWalk
import JobKinds
import QueueJournal
import FailureProjection
import ReservationSweep
import RecoveryFrame
import EffectDecision
import CheckDecision
import ApprovalDecision
import PolicyDecision
import OpenOperations
import RestoreMaximum
import SearchDecision
/- Typed input adapters for the finite oracle. Array order, optionality
   and scalar types are fixed by runner/ORACLE.md. All decoders are total. -/
namespace Wvn.OracleArgs
open OracleCbor

def nat : Value → Option Nat
  | .nat x => some x
  | _ => none

def signed : Value → Option Int
  | .nat x => some (Int.ofNat x)
  | .neg x => some (Int.negSucc x)
  | _ => none

def flag : Value → Option Bool
  | .flag x => some x
  | _ => none

def bytes : Value → Option ByteArray
  | .bytes s => some s
  | _ => none

def octets (v : Value) : Option PackBytes.Bytes := do
  return (← bytes v).toList.map UInt8.toFin

def vector {α : Type} (f : Value → Option α) : Value → Option (List α)
  | .array xs => xs.mapM f
  | _ => none

def optional {α : Type} (f : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | x => (f x).map some

def numbers := vector nat
def count := optional nat
def pair : Value → Option (Nat × Nat)
  | .array [.nat i,.nat j] => some (i,j)
  | _ => none

def scope : Value → Option PathDecision.Scope
  | .array [.flag all,allow,deny] => return ⟨all,← numbers allow,← numbers deny⟩
  | _ => none

def source : Value → Option PathDecision.Source
  | .array [.nat r,.nat p,.nat b] => some ((r,p),b)
  | _ => none

def snapshot : Value → Option PathDecision.Snapshot
  | .array [read,write,pub,resolved,blobs,supplied,refs,desc,.flag submodules] =>
    return ⟨← scope read,← scope write,← numbers pub,← vector pair resolved,
      ← vector source blobs,← numbers supplied,← vector pair refs,← vector pair desc,submodules⟩
  | _ => none

def copyInfo : Value → Option Bonsai.CopyInfo
  | .array [.nat rev,.nat p] => some ⟨rev,p⟩
  | _ => none

def file : Value → Option Bonsai.FileChange
  | .array [.nat 0,.nat b,.flag x,.nat n,c,l] => return .upsertFile b x n (← optional copyInfo c) (← count l)
  | .array [.nat 1,.bytes t,c] => return .upsertSymlink t.toList (← optional copyInfo c)
  | .array [.nat 2,.nat oid] => some (.upsertSubmodule oid)
  | .array [.nat 3,base,sides] => return .upsertConflict (← count base) (← numbers sides)
  | .array [.nat 4] => some .delete
  | _ => none

def edit : Value → Option Bonsai.Edit
  | .array [.nat path,change] => return (path,← file change)
  | _ => none

def key : Value → Option CheckDecision.Key
  | .array [.nat repo,.nat uuid,.nat spec,.nat platform,.flag tier] =>
    some ⟨repo,uuid,spec,platform,tier⟩
  | _ => none

def check : Value → Option CheckDecision.Policy
  | .array [k,.flag strict,.flag narrow,.flag diff,minimum,age,variants,envs] =>
    return ⟨← key k,strict,narrow,diff,← count minimum,← count age,← numbers variants,← numbers envs⟩
  | _ => none

def context : Value → Option CheckDecision.Snapshot
  | .array [.nat tree,.nat base,.nat now,.nat digest,.nat earlier,.nat gen,enrolled,tainted,live] =>
    return ⟨tree,base,now,digest,earlier,gen,← numbers enrolled,← numbers tainted,← vector key live⟩
  | _ => none

def receipt : Value → Option CheckDecision.Row
  | .array [k,.flag verified,.nat exit,.flag clean,.flag full,.nat tests,.nat signer,.nat variant,
      .flag strict,.nat digest,base,.nat gen,.nat env,.nat settled,.nat root] =>
    return ⟨← key k,verified,exit,clean,full,tests,signer,variant,strict,digest,
      ← count base,gen,env,settled,root⟩
  | _ => none

def locks : Value → Option ApprovalDecision.LockGraph
  | .array [changed,declared,old,next,locals,manifests,pins,edges,base,approved,prior,required,result] =>
    return ⟨← numbers changed,← numbers declared,← numbers old,← numbers next,← numbers locals,
      ← numbers manifests,← numbers pins,← numbers edges,← numbers base,← numbers approved,
      ← numbers prior,← numbers required,← numbers result⟩
  | _ => none

def regions : List Approval.Region :=
  [.prose,.test,.assertion,.directive,.doctest,.checkedFence,.code,.policy,.driver,
   .metadata,.lockfile,.irreversible,.unknown]

def delta : Value → Option ApprovalDecision.Delta
  | .array [.nat region,.flag markdown,.flag restricted,.flag executable,.flag verified,
      .flag enabled,.flag offline,.flag bound,.flag pinned,.flag confined,.flag checks,g] =>
    return ⟨⟨← regions[region]?,markdown,restricted,executable,verified⟩,
      enabled,offline,bound,pinned,confined,checks,← locks g⟩
  | _ => none

def identity : Value → Option ApprovalDecision.Identity
  | .array [.nat repo,.nat change,.nat rev,.nat tree,.nat base] => some ⟨repo,change,rev,tree,base⟩
  | _ => none

def candidate : Value → Option ApprovalDecision.Candidate
  | .array [approval,sourceId,.flag known,.flag verified,.nat final,.nat rev,.nat target,
       direct,.flag metadata,.flag checks,.flag prose,ds] =>
    return ⟨← identity approval,← identity sourceId,known,verified,final,rev,target,← count direct,
      metadata,checks,prose,← vector delta ds⟩
  | _ => none

def definition : Value → Option PolicyDecision.Definition
  | .array [.nat uuid,.nat body,age] => return ⟨uuid,body,← count age⟩
  | _ => none

def config : Value → Option PolicyDecision.Config
  | .array [owners,.nat autonomy,.nat drivers,.nat other,defs,ready,landing,advisory] =>
    return ⟨← numbers owners,autonomy,drivers,other,← vector definition defs,← vector definition ready,
      ← vector definition landing,← vector definition advisory⟩
  | _ => none

def shard : Value → Option JournalFrame.Shard
  | .null => some .control
  | .nat r => some (.repo r)
  | _ => none

def header : Value → Option FrameDecision.Header
  | .array [sh,.nat ordinal,.nat generation,.nat clock,roster,.nat cursor,.nat current,
      .nat ceiling,.flag recovery,.nat pending] =>
    return ⟨← shard sh,ordinal,generation,clock,← numbers roster,cursor,current,ceiling,recovery,pending⟩
  | _ => none

def tags : List FrameDecision.Tag :=
  [.repo,.control,.create,.finalizeRevoke,.beginRestore,.finalizeRestore,.beginRevoke,.sync,.repoBarrier]

def item : Value → Option FrameDecision.Item
  | .array [.nat t,sh,.nat checked,.flag qualified,reads,writes] =>
    return ⟨← tags[t]?,← shard sh,checked,qualified,← numbers reads,← numbers writes⟩
  | _ => none

def subject (id : Nat) : Nat → Option Revocation.Subject
  | 0 => some (.signer id)
  | 1 => some (.sponsor id)
  | 2 => some (.runner id)
  | 3 => some (.token id)
  | 4 => some (.issuer id)
  | _ => none

def subjectTag : Revocation.Subject → Nat
  | .signer _ => 0
  | .sponsor _ => 1
  | .runner _ => 2
  | .token _ => 3
  | .issuer _ => 4

theorem subjectTags (h : subject i tag = some value) :
    subjectTag value = tag ∧ tag < 5 := by
  unfold subject at h
  split at h <;> cases h <;> exact ⟨rfl,by decide⟩

def revocation : Value → Option (Nat × Revocation.Control)
  | .array [.nat i,.flag final,.nat op,.nat kind,.nat id,.nat start] => do
    let x : Revocation.Op := ⟨op,← subject id kind,start⟩
    if final then return (i,.finalizeRevoke x)
    guard (i = start)
    return (i,.beginRevoke x)
  | _ => none

def generation : Value → Option RestoreMaximum.Header
  | .array [.nat g,b] => return ⟨g,← optional nat b⟩
  | _ => none

def domains := WireCbor.domains

def dependency : Value → Option (Nat × DependencyWalk.Row)
  | .array [.nat m,.nat repo,.nat pack,.nat kind,.nat size,.flag raw,.flag verified,chunks,dict] =>
    return (m,⟨repo,pack,kind,size,raw,verified,← numbers chunks,← count dict⟩)
  | _ => none

def fetchUse : Value → Option FetchDecision.Use
  | .array [.nat token,.nat repo,.nat root,.nat path,.nat blob,.nat now,.nat expiry,
      .flag active,.flag sponsor,.flag published,found,s] =>
    return ⟨token,repo,root,path,blob,now,expiry,active,sponsor,published,← count found,← scope s⟩
  | _ => none

def grantFields : Value → Option Fetch.BlobReadTicket
  | .array [.nat token,.nat repo,.nat root,.nat path,.nat blob,.nat expires] =>
    some ⟨token,repo,root,path,blob,expires⟩
  | _ => none

def entryKey : Value → Option QueueAdmission.Key
  | .array [.nat repo,.nat branch,.nat change,.nat admission,.nat rev] =>
    some ⟨repo,branch,change,admission,rev⟩
  | _ => none

def operation : Value → Option Revocation.Op
  | .array [.nat op,.nat kind,.nat id,.nat start] => return ⟨op,← subject id kind,start⟩
  | _ => none

def recoveryEntry : Value → Option RecoveryFrame.Row
  | .array [e,op] => return ⟨← item e,← optional operation op⟩
  | _ => none

def hold : Value → Option ReservationSweep.Hold
  | .array [.nat repo,.nat id,.nat first,.nat sampled,.nat due] =>
    some ⟨id,repo,first,sampled,due⟩
  | _ => none

def seen : Value → Option ReservationSweep.Seen
  | .array [.nat 0] => some .other
  | .array [.nat 1,.nat id] => some (.committed id)
  | .array [.nat 2,.nat id] => some (.aborted id)
  | .array [.nat 3] => some .barrier
  | .array [.nat 4] => some .unavailable
  | .array [.nat 5] => some .empty
  | _ => none

def tape : Value → Option ReservationSweep.Tape
  | .array [.nat repo,.nat first,frames] => return ⟨repo,first,← vector (vector seen) frames⟩
  | _ => none

def retry : Value → Option ReservationSweep.Retry
  | .array [.nat now,.nat lifetime,.flag passed] => some ⟨now,lifetime,passed⟩
  | _ => none

def actionValue : ReservationSweep.Action → Value
  | .wait => .array [.nat 0]
  | .inspect => .array [.nat 1]
  | .offerAbort n => .array [.nat 2,.nat n]
  | .applyCommit => .array [.nat 3]
  | .applyAbort => .array [.nat 4]
  | .projectAndRescan => .array [.nat 5]
  | .offline => .array [.nat 6]

def resolutionValue : ReservationSweep.Result → Value
  | .stale => .array [.nat 0]
  | .rescan => .array [.nat 1]
  | .offline => .array [.nat 2]
  | .commit => .array [.nat 3]
  | .abort => .array [.nat 4]
  | .rejected => .array [.nat 5]
  | .rebind r => .array [.nat 6,.array [.nat r.repo,.nat r.id,.nat r.checked,.nat r.decided,.nat r.due]]

def failureTarget : Value → Option FailureSet.Target
  | .array [key,.nat base,.nat check,.nat digest,.nat tree,.nat candidate,.nat retries] =>
    return ⟨← entryKey key,base,check,digest,tree,candidate,retries⟩
  | _ => none

def failureRow : Value → Option FailureSet.Row
  | .array [.array [key,.nat base,.nat check,.nat digest,.nat attempt],
      .nat outer,.nat actual,.nat tree,.nat candidate,.flag verified] =>
    return ⟨⟨← entryKey key,base,check,digest,attempt⟩,outer,actual,tree,candidate,verified⟩
  | _ => none

def assignment : Value → Option QueueJournal.Row
  | .array [.nat repo,.nat request,.nat value] => some ⟨repo,request,value⟩
  | _ => none

def evologOwner : Value → Option QueueDependencies.Owner
  | .array [.nat change,.nat revision,.flag landed] => some ⟨change,revision,landed⟩
  | _ => none

def stackEntry : Value → Option QueueDependencies.Entry
  | .array [.nat change,.nat base,parent] => return ⟨change,base,← count parent⟩
  | _ => none

def stopStates : List Recovery.Local := [.absent,.running,.exited,.clean,.never,.stopped]
def priorPhases : List EffectDecision.Phase := [.pending,.halted,.authorized,.applied 0]

def observation : Value → Option TargetRecovery.Observation
  | .array [obs,.flag late] => return ⟨← count obs,late⟩
  | _ => none

def resolution : Value → Option EffectDecision.Resolution
  | .array [ids,.flag reason] => return ⟨← numbers ids,reason⟩
  | _ => none

def targetEvidence : Value → Option EffectDecision.Evidence
  | .array [.nat stop,.flag never,receipt,obs,.flag native,review,allow,revoked] =>
    return ⟨← stopStates[stop]?,never,← count receipt,← optional observation obs,native,
      ← optional resolution review,← numbers allow,← numbers revoked⟩
  | _ => none

def decision : Value → Option EffectDecision.Decision
  | .array [.nat 0,.nat obs] => some (.applied obs)
  | .array [.nat 1,.flag a,.flag b] => some (.notApplied a b)
  | .array [.nat 2] => some .targetIdempotent
  | .array [.nat 3] => some .unknown
  | _ => none

def phaseValue : Option EffectDecision.Phase → Value
  | none => .null
  | some .pending => .array [.nat 0]
  | some .halted => .array [.nat 1]
  | some .authorized => .array [.nat 2]
  | some (.applied obs) => .array [.nat 3,.nat obs]

def outcomes : List PrefixSearch.Outcome :=
  [.pass,.signedFailure,.infraError,.uncertain,.indeterminate]

def results : List PrefixSearch.Result :=
  [.reconcile,.baseBranchBroken,.retry,.recheck,.flakeObserved,.evict]

theorem controlSeparate (id : Nat) : shard .null = some .control ∧ shard (.nat id) = some (.repo id) :=
  ⟨rfl,rfl⟩

theorem optionalZero : count .null = some none ∧ count (.nat 0) = some (some 0) :=
  ⟨rfl,rfl⟩

theorem rejectFlags (n : Nat) : flag (.nat n) = none ∧ nat (.flag true) = none := ⟨rfl,rfl⟩

theorem rejectedVersion (x : Value) : file (.array [.nat 5,x]) = none := rfl

theorem resultTags : results.Nodup ∧ outcomes.Nodup ∧ tags.Nodup ∧ regions.Nodup := by decide

#print axioms subjectTags
#print axioms controlSeparate
#print axioms optionalZero
#print axioms rejectFlags
#print axioms rejectedVersion
#print axioms resultTags
end Wvn.OracleArgs
