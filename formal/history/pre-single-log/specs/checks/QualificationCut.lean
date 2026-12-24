import ScopeImage
import QualificationRecords
import EvidenceCut
import RepoEvent
/- sharded WIRE-REP-11. A sufficient certificate for the raw singleton case.
   Require both evidence Trees and all three signed records from this
   one list. The issued negative job, policy expansion and live cut are
   explicit inputs until the command-to-job binding is specified. -/
namespace Wvn.QualificationCut
open WireCbor QualificationRecords EvidenceCut

structure Context where
  cut : Cut
  negativeJob : WireSettlement.Origin
  fixture : ByteArray
  jobSpec : ByteArray
  spec : ByteArray
  strictManifest : ByteArray
  wholeManifest : ByteArray
  expansion : ScopeImage.Expansion
  tests : Bool

structure Retained where
  strict : ByteArray
  parity : ByteArray
  driver : ByteArray

def physical (v : View) (q : Request) : Option Retained := do
  guard (closedTree v q.tree && closedTree v q.fixture)
  return ⟨← signed v .receipt q.strictId,← signed v .receipt q.parityId,
    ← signed v .settlement q.negativeId⟩

theorem selfContained (ok : physical v q = some r) :
    closedTree v q.tree = true ∧ closedTree v q.fixture = true ∧
    signed v .receipt q.strictId = some r.strict ∧ signed v .receipt q.parityId = some r.parity ∧
    signed v .settlement q.negativeId = some r.driver := by
  simp [physical,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,b⟩,_,s,_,p,_,n,rfl⟩ := ok
  exact ⟨a,b,s,p,n⟩

def minimum (d : Digest) (q : Request) (raw : ByteArray) : Option Nat := do
  let body ← ProtocolCbor.read raw
  guard (CheckWire.spec body && decide (q.spec = d (preimage .checkSpec raw)))
  let .array [_,.text name,_,.flag true,_,_,_,_,_,n,_] := body | none
  guard (name = q.check)
  return (← WireSettlement.optional PolicyWire.integer n).getD 0

def approved (v : View) (c : Context) (q : Request) (x : Triple) (atTime : Nat) :=
  let neg := Issuance.mk c.negativeJob c.jobSpec c.fixture
  !c.expansion.whole && active c.cut x &&
    (minimum v.digest q c.spec).any (fun n => evidence q neg n c.tests x) &&
    decide (x.strict.settled ≤ atTime ∧ x.parity.settled ≤ atTime) &&
    (ScopeImage.checkDigest (treeStore v) c.expansion q.tree c.strictManifest x.strict.scope).isSome &&
    (ScopeImage.checkDigest (treeStore v) ⟨true,[],[]⟩ q.tree c.wholeManifest x.parity.scope).isSome

theorem current (yes : approved v c q x atTime = true) :
    active c.cut x = true ∧ x.strict.settled ≤ atTime ∧ x.parity.settled ≤ atTime ∧
    ∃ n, minimum v.digest q c.spec = some n ∧
      evidence q ⟨c.negativeJob,c.jobSpec,c.fixture⟩ n c.tests x = true := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at yes
  cases h : minimum v.digest q c.spec with
  | none => simp [h] at yes
  | some n =>
    simp only [h,Option.any_some] at yes
    exact ⟨yes.1.1.1.1.2,yes.1.1.2.1,yes.1.1.2.2,n,rfl,yes.1.1.1.2⟩

theorem actual (yes : approved v c q x atTime = true) :
    ∃ a b, ScopeImage.checkDigest (treeStore v) c.expansion q.tree c.strictManifest x.strict.scope = some a ∧
      ScopeImage.checkDigest (treeStore v) ⟨true,[],[]⟩ q.tree c.wholeManifest x.parity.scope = some b := by
  simp only [approved,Bool.and_eq_true,Option.isSome_iff_exists] at yes
  obtain ⟨a,h⟩ := yes.1.2
  obtain ⟨b,g⟩ := yes.2
  exact ⟨a,b,h,g⟩

def inspect (d : Digest) (store : List RawInventory.Pack) (verify : WireSettlement.Verify)
    (c : Context) (repo : String) (wire : ByteArray) : Option (View × Request × Triple) := do
  let event ← RepoEvent.singleton repo 10 wire
  let q ← fields repo event.payload
  let .array [_,_,_,_,_,_,_,_,_,_,_,pins,_,_,_,_] := event.payload | none
  let v ← openPins d store pins
  let retained ← physical v q
  let x ← collect d verify verify verify q retained.strict retained.parity retained.driver
  guard (approved v c q x event.time)
  return (v,q,x)

theorem oneList (ok : inspect d store verify c repo wire = some (v,q,x)) :
    ∃ event pins r, RepoEvent.singleton repo 10 wire = some event ∧
    fields repo event.payload = some q ∧ openPins d store pins = some v ∧
    physical v q = some r ∧ collect d verify verify verify q r.strict r.parity r.driver = some x ∧
    approved v c q x event.time = true := by
  simp [inspect,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨event,read,_,body,more⟩ := ok
  split at more
  · simp [Option.bind_eq_some_iff] at more
    obtain ⟨_,pins,r,ph,_,sig,yes,rfl,rfl,rfl⟩ := more
    exact ⟨event,_,r,read,body,pins,ph,sig,yes⟩
  · contradiction

#print axioms selfContained
#print axioms current
#print axioms actual
#print axioms oneList
end Wvn.QualificationCut
