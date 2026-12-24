import IssuerPath
import EvidenceClosure

/- PS-MUT-00. A diagnostic encoding of the typed footprint keys for
   independent differential checking. It is not a new protocol record.
   The algorithm tag stays in every digest key. -/
namespace Wvn.FootprintWire
open FrameIndependence (Key Access)
open WireCbor (Data)
open SequenceWire (Digest)

abbrev Compact := List UInt8
abbrev Sample := List ByteArray × List ByteArray

def dval : Compact → Data
  | [] => .null
  | n::bs => .array [.nat n.toNat,.bytes ⟨bs.toArray⟩]

def opt (r : Option String) : Data := (r.map Data.text).getD .null

def fields : Key → String × List Data
  | .epochFenceAll => ("EpochFenceAll",[])
  | .globalId p => ("GlobalId",[.text p])
  | .globalKey d => ("GlobalKey",[dval d])
  | .keyOwner k p => ("KeyOwner",[.nat k,.text p])
  | .globalAdminSet => ("GlobalAdminSet",[])
  | .principal p => ("Principal",[.text p])
  | .tokenChain t => ("TokenChain",[.bytes ⟨t.toArray⟩])
  | .role r p k => ("Role",[opt r,.text p,.nat k])
  | .runner p => ("Runner",[.text p])
  | .runnerRepo r p => ("RunnerRepo",[.text r,.text p])
  | .idem r p id => ("Idem",[opt r,.text p,.text id])
  | .repoRoster r => ("RepoRoster",[.text r])
  | .allBranchTips r => ("RepoBranchTip",[.text r,.null])
  | .repoBranchTip r b => ("RepoBranchTip",[.text r,.text b])
  | .repoChange r c => ("RepoChange",[.text r,.text c])
  | .repoApproval r c => ("RepoApproval",[.text r,.text c])
  | .repoQueue r b => ("RepoQueue",[.text r,.text b])
  | .repoQueueSeq r => ("RepoQueueSeq",[.text r])
  | .repoTaint r s => ("RepoTaint",[.text r,(s.map dval).getD .null])
  | .repoSeq r s => ("RepoSeq",[.text r,.text s])
  | .repoExternalOp r d => ("RepoExternalOp",[.text r,dval d])
  | .tierThree r => ("RepoTier3Wildcard",[.text r])
  | .repoJob r k id n => ("RepoJob",[.text r,.nat k,.text id,.nat n])
  | .repoSettlement r d => ("RepoSettlement",[.text r,dval d])
  | .allReceipts r => ("RepoReceipt",[.text r,.null])
  | .repoReceipt r d => ("RepoReceipt",[.text r,dval d])
  | .repoScopeQual r id d plat a =>
    ("RepoScopeQual",[.text r,.text id,dval d,.text plat,.nat a])
  | .repoRelease r id => ("RepoRelease",[.text r,.text id])
  | .repoTrackVerified r name => ("RepoTrackVerified",[.text r,.text name])
  | .repoIrreversible r t n id => ("RepoIrreversible",[.text r,opt t,.nat n,.text id])
  | .repoPack r key => ("RepoPack",[.text r,.text key])
  | .repoModule r ns id => ("RepoModule",[opt r,.text ns,.text id])
  | .checkpoint n => ("Checkpoint",[.nat n])

def emit (k : Key) :=
  let (name,xs) := fields k
  JournalCbor.encodeAt 8 (.array (.text name :: xs))

local instance : DecidableEq ByteArray := fun ⟨a⟩ ⟨b⟩ =>
  if h : a = b then isTrue (by rw [h]) else isFalse (fun eq => h (congrArg ByteArray.data eq))

def present (b : ByteArray) (xs : List ByteArray) :=
  xs.any (fun x => decide (x = b))

theorem presentIff : present b xs = true ↔ b ∈ xs := by
  simp [present,List.any_eq_true]

def exactKeys (xs : List Key) (ys : List ByteArray) :=
  (xs.mapM emit).any fun zs => ys.all (fun b => present b zs) &&
    zs.all (fun b => present b ys)

def same (a : Access) (s : Sample) :=
  exactKeys a.reads s.1 && exactKeys a.writes s.2

theorem noMissing (ok : exactKeys xs ys = true) (m : k ∈ xs) :
    ∃ b ∈ ys, emit k = some b := by
  simp only [exactKeys,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,presentIff] at ok
  obtain ⟨zs,encoded,_,sub⟩ := ok
  obtain ⟨b,hit,eq⟩ := EvidenceClosure.allInputs encoded m
  exact ⟨b,sub b hit,eq⟩

theorem noAdded (ok : exactKeys xs ys = true) (m : b ∈ ys) :
    ∃ k ∈ xs, emit k = some b := by
  simp only [exactKeys,Option.any_eq_true,Bool.and_eq_true,List.all_eq_true,presentIff] at ok
  obtain ⟨zs,encoded,sub,_⟩ := ok
  exact EvidenceClosure.allOutputs encoded (sub b m)

theorem carriesAlgorithm (d : Digest) (width : d.alg ≤ 3) :
    dval (CheckedFrame.key d) = d.wire := by
  simp [dval,CheckedFrame.key,SequenceWire.Digest.wire]
  omega

#print axioms presentIff
#print axioms noMissing
#print axioms noAdded
#print axioms carriesAlgorithm

end Wvn.FootprintWire
