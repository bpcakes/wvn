import BisectPath
import WriterAuthority
import RunnerLease
import ReadCut
import IncarnationCode
import DelegationOracle
/- Executable prefix checks. External inputs are a verified prior key
   assignment, the out-of-band genesis anchor and primitive observations.
   Read freshness exposes the published trigger and the inclusive floor
   separately to make the off-by-one case observable. -/
namespace Wvn.BoundaryOracle
open OracleArgs OracleCbor
open SequenceWire (Digest)
open WireCbor (Data)
open EvidenceOracle (text resolve useRecord)
open LookupOracle (target)
open MixedOracle (input observation primitive coherent)
open WriterAuthority (Pre)

def keyInput : Value → Option (String × Digest × Data)
  | .array [node,key,vk] => return (← text node,← target key,← resolve vk)
  | _ => none

def disc (n : String) (key : Digest) (rows : List (String × Digest × Data)) :=
  (rows.find? fun item => decide (item.1 = n ∧ item.2.1 = key)).map fun item => item.2.2

def prior : Value → Option (Nat × Data)
  | .array [.nat i,e] => return (i,← resolve e)
  | _ => none

def authenticated (s : Pre) (src : CheckedFrame.Source) (samples : List MixedOracle.Observation)
    (u : EvidenceOracle.SignatureUse) :=
  let hash := primitive samples
  coherent samples && (CheckedFrame.read hash src).any (fun v =>
    (WriterAuthority.authenticated hash (EvidenceOracle.verify u) s v).isSome)

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 244,[frame,anchor,previous,live,observations,use] => do
    let keys ← vector keyInput live
    let pre : Pre := ⟨← optional text previous,fun n kid => disc n kid keys,← target anchor⟩
    return .flag (authenticated pre (← input frame) (← vector MixedOracle.observation observations) (← useRecord use))
  | 245,[.nat epoch,serial] => do
    let key ← text serial
    let (writer,n) := IncarnationCode.read key
    if !WireFields.ulid key || writer ≥ 2^63 || n ≥ 2^64 then return .null
    return .array [.flag (IncarnationCode.validFor epoch key),.nat writer,.nat n]
  | 246,[.nat seen,.nat len,.nat start,.nat now,.nat ack,.nat drift] =>
    some (.array [.flag (ReadCut.needsInline seen len),.flag (ReadCut.inclusiveFloor seen len),
      .flag (ReadLease.eligible ⟨start,len,1,false⟩ now (seen+1)),
      .flag (ReadCut.excludes start drift ack)])
  | 247,[.nat i,.bytes bs] => some (.flag (RunnerLease.test i bs))
  | 248,[.bytes bs,specId,.nat cut,dispatches,observations] => do
    let rows ← vector MixedOracle.observation observations
    let ps ← vector prior dispatches
    let targetId ← target specId
    return .flag (coherent rows && (RunnerLease.check (primitive rows) ps cut targetId bs).isSome)
  | 249,[.nat owner,.nat writer,.nat born,.nat expires,.nat now,.nat clock] =>
    some (.flag (PublicationCut.sessionOK owner writer born expires now clock))
  | 250,[.bytes inputs,.bytes session,.bytes out] =>
    some (((BisectWire.inspect inputs session out).map Value.flag).getD .null)
  | 251,[.bytes inputs,.bytes journal,.bytes session,.bytes out] =>
    some (((BisectPath.check inputs journal session out).map Value.flag).getD .null)
  | _,_ => none

theorem writer (ok : authenticated s src rows u = true) :
    coherent rows = true ∧ ∃ v k, CheckedFrame.read (primitive rows) src = some v ∧
      WriterAuthority.authenticated (primitive rows) (EvidenceOracle.verify u) s v = some k := by
  simp only [authenticated,Bool.and_eq_true,Option.any_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨h,v,read,k,yes⟩ := ok
  exact ⟨h,v,k,read,yes⟩

theorem resolved (ok : disc n kid keys = some vk) :
    (n,kid,vk) ∈ keys := by
  simp only [disc,Option.map_eq_some_iff] at ok
  obtain ⟨⟨a,b,c⟩,hit,rfl⟩ := ok
  have eq := List.find?_some hit
  simp only [decide_eq_true_eq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact List.mem_of_find?_eq_some hit

theorem expired (h : e ≤ stamp) :
    compute 249 [.nat o,.nat w,.nat start,.nat e,.nat now,.nat stamp] = some (.flag false) := by
  change some (Value.flag (PublicationCut.sessionOK o w start e now stamp)) = _
  rw [PublicationCut.closedSession (Or.inl h)]

#print axioms writer
#print axioms resolved
#print axioms expired

end Wvn.BoundaryOracle
