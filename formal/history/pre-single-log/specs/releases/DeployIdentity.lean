import JobEntryWire
import RepoEvent
/- RFC §9.4 and sharded WIRE-REP-09 spell different preimages. Compare
   the exact bytes before passing the value to the primitive interface.
   Never fall back to accepting either result on a read. -/
namespace Wvn.DeployIdentity
open WireCbor WireSettlement

structure Operation where
  repo : String
  deployment : String
  step : String
  release : String
  deriving DecidableEq

def tuple (x : Operation) := Data.array [.nat 1,.text x.repo,.text x.deployment,.text x.step,.text x.release]

def body (x : Operation) : Option ByteArray := do
  let raw ← encodeAt 16 (tuple x)
  let .array [.nat 1,.text repo,.text dep,.text step,.text target] ← ProtocolCbor.read raw | none
  guard (x = ⟨repo,dep,step,target⟩)
  return raw

def rfc (x : Operation) := preimage .externalOperation
  (x.repo.toUTF8 ++ x.deployment.toUTF8 ++ x.step.toUTF8 ++ x.release.toUTF8)

def protocol (x : Operation) := (body x).map (preimage .externalOperation)

theorem canonical (ok : body x = some raw) : ProtocolCbor.Canonical raw (tuple x) := by
  simp [body,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,read,rest⟩ := ok
  split at rest
  · simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ProtocolCbor.exact.mp read
  · contradiction

theorem fields (a : body x = some raw) (b : body y = some raw) : x = y := by
  have eq := Option.some.inj ((ProtocolCbor.exact.mpr (canonical a)).symm.trans
    (ProtocolCbor.exact.mpr (canonical b)))
  cases x
  cases y
  simpa [tuple] using eq

def operation (o : Origin) (dep rel : String) : Operation := ⟨o.repo,dep,o.key,rel⟩

theorem retry {x y : Origin} (a : x.repo = y.repo) (b : x.key = y.key) :
    protocol (operation x dep rel) = protocol (operation y dep rel) := by
  simp [operation,a,b]

def sample : Operation := ⟨"ds","01ARZ3NDEKTSV4RRFFQ69G5FAV","apply/main","01ARZ3NDEKTSV4RRFFQ69G5FAW"⟩

theorem admitted : WireFields.identifier true sample.repo = true ∧
    WireFields.ulid sample.deployment = true ∧ WireFields.identifier false sample.step = true ∧
    WireFields.ulid sample.release = true := by decide

def mismatch (x : Operation) := (encodeAt 16 (tuple x)).any fun raw =>
  decide (preimage .externalOperation raw ≠ rfc x)

theorem disagreement : mismatch sample = true := by decide

structure Bound where
  origin : Origin
  op : Operation
  env : String
  id : ByteArray

def project (d : ByteArray → ByteArray) (repo : String) (wire : ByteArray) : Option Bound := do
  let e ← RepoEvent.singleton repo 8 wire
  let .array [j,.array [.text dep,.text env,.text rel,.bytes id]] := e.payload | none
  let o ← origin j
  let op := operation o dep rel
  let input ← protocol op
  guard (o.kind = 3 ∧ o.repo = repo ∧ id = d input)
  return ⟨o,op,env,id⟩

theorem unique (ok : project d repo wire = some b) :
    b.origin.kind = 3 ∧ b.op.repo = repo ∧ b.op.step = b.origin.key ∧
      ∃ raw, ProtocolCbor.Canonical raw (tuple b.op) ∧ b.id = d (preimage .externalOperation raw) := by
  simp [project,Option.bind_eq_some_iff] at ok
  obtain ⟨e,_,h⟩ := ok
  split at h
  · simp [protocol,guard,Option.bind_eq_some_iff] at h
    obtain ⟨o,_,_,⟨raw,good,rfl⟩,⟨kind,h,hash⟩,rfl⟩ := h
    exact ⟨kind,h,rfl,raw,canonical good,hash⟩
  · contradiction

#print axioms canonical
#print axioms fields
#print axioms retry
#print axioms admitted
#print axioms disagreement
#print axioms unique
end Wvn.DeployIdentity
