import RunnerLease
import QueueEvidence
import RecordEquality

/- PS-WIRE-CHK-03..04 and PS-WIRE-LOG-04. Join the authenticated
   settlement payload to the immutable inputs of an issued lease. Compare RPC and journal evidence when both are available. ColdJob
   authenticates the embedded inputs directly for any terminal kind. -/
namespace Wvn.LeaseSettlement
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open RecordEquality (same equal)

structure Request where
  origin : Data
  inputs : Data
  target : Data
  effective : Bool
  owner : String
  job : String
  signer : Digest
  attempt : Nat
  candidate : Digest
  base : Option Digest
  driver : Digest
  scope : Digest
  spec : Digest
  taint : Nat
  upstream : Option Digest

def read (d : Digest) : Data → Option Request
  | .array [_,o,_,inputs@(.array [candidate,base,driver,scope,_,.flag effective,.nat taint,q,_,source]),_,_,_,_] => do
    let .array [.text repo,_,.text name,.nat a,_,kid,_,_] := o | none
    return ⟨o,inputs,q,effective,repo,name,← Digest.read kid,a,← Digest.read candidate,← SequenceWire.readDigest base,
      ← Digest.read driver,← Digest.read scope,d,taint,← ReceiptBytes.binding source⟩
  | _ => none

def queued (r : Request) : Data → Bool
  | .null => true
  | v => (QueueEvidence.parse v).any fun t =>
      decide (t.key.repo = r.owner ∧ t.attempt = r.attempt ∧ t.key.checkId = r.job ∧
        t.key.spec = r.spec ∧ t.merged = r.candidate ∧ t.key.scope = r.scope)

def failed (r : Request) : Data → Bool
  | .array [_,candidate,base,spec,scope,q,_,_,_,_,_,_] =>
      decide (Digest.read candidate = some r.candidate ∧ SequenceWire.readDigest base = some r.base ∧
        Digest.read spec = some r.spec ∧ Digest.read scope = some r.scope) && (same 32 r.target q && queued r q)
  | _ => false

def passed (r : Request) : Data → Bool
  | .array [.bytes bs,_] =>
    ((RecordCbor.decode bs).bind ReceiptBytes.parse).any fun c =>
      decide (c.repo = r.owner ∧ c.signer = r.signer ∧ c.checkId = r.job ∧ c.spec = r.spec ∧
        c.root = r.candidate ∧ c.scope = r.scope ∧ c.strict = r.effective ∧ c.generation = r.taint ∧ c.upstream = r.upstream)
  | _ => false

def outcome (r : Request) : Data → Bool
  | .array [.nat 0,rec] => passed r rec
  | .array [.nat 1,f] => failed r f
  | .array [.nat 2,_] => true
  | .array [.nat 3,x] => SignedRecords.tombstone x
  | _ => false

def agrees (r : Request) : Data → Bool
  | .array [.nat 1,o,inputs,result] => same 32 r.origin o && same 32 r.inputs inputs && outcome r result
  | _ => false

def check (h : Hash) (prior : List (Nat × Data)) (cut : Nat) (spec : Digest)
    (lease msg : ByteArray) : Option Request := do
  let _ ← RunnerLease.check h prior cut spec lease
  let r ← read spec (← RecordCbor.decode lease)
  let data ← RecordCbor.decode msg
  guard (SignedRecords.settlement data && agrees r data)
  return r

variable {h : Hash}

theorem witness (ok : check h prior cut spec lease msg = some r) :
    ∃ k d result, RunnerLease.check h prior cut spec lease = some k ∧
      RecordCbor.decode lease = some d ∧ read spec d = some r ∧
      RecordCbor.decode msg = some (.array [.nat 1,r.origin,r.inputs,result]) ∧
      outcome r result = true ∧
      RunnerLease.binds h "wvn-job-req-v1" k.request k.preimage = true ∧
      RunnerLease.dispatchAt k.job k.strict k.dupSafe k.position prior cut k.expected = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨k,admit⟩,d,raw,_,projection,m,decoded,⟨_,yes⟩,rfl⟩ := ok
  unfold agrees at yes
  split at yes
  · simp only [Bool.and_eq_true] at yes
    obtain ⟨⟨eq,input⟩,ok⟩ := yes
    rw [equal eq,equal input]
    exact ⟨k,d,_,admit,raw,projection,decoded,ok,(RunnerLease.admissible admit).2.2⟩
  · contradiction

theorem failure (ok : failed r (.array [v,c,b,k,d,q,x,y,z,f,l,m]) = true) :
    Digest.read c = some r.candidate ∧ SequenceWire.readDigest b = some r.base ∧
    Digest.read k = some r.spec ∧ Digest.read d = some r.scope ∧ same 32 r.target q = true ∧ queued r q = true := by
  simpa [failed,and_assoc] using ok

theorem sameBase (ok : check h prior cut spec lease msg = some r)
    (report : RecordCbor.decode msg = some (.array [.nat 1,o,inputs,.array [.nat 1,
      .array [v,c,b,k,d,q,x,y,z,f,l,m]]])) :
    o = r.origin ∧ inputs = r.inputs ∧ SequenceWire.readDigest b = some r.base ∧ queued r q = true := by
  obtain ⟨_,_,_,_,_,_,read,accepted,_⟩ := witness ok
  rw [report] at read
  cases read
  change failed r (.array [v,c,b,k,d,q,x,y,z,f,l,m]) = true at accepted
  obtain ⟨_,base,_,_,_,target⟩ := failure accepted
  exact ⟨rfl,rfl,base,target⟩

theorem pass (ok : passed r (.array [.bytes bs,s]) = true) :
    ∃ c, ((RecordCbor.decode bs).bind ReceiptBytes.parse) = some c ∧
      c.repo = r.owner ∧ c.signer = r.signer ∧ c.checkId = r.job ∧ c.spec = r.spec ∧
      c.root = r.candidate ∧ c.scope = r.scope ∧ c.strict = r.effective ∧ c.generation = r.taint ∧ c.upstream = r.upstream := by
  simpa [passed,Option.any_eq_true] using ok
theorem matched (h : queued r q = true) (atTarget : QueueEvidence.parse q = some t) :
    t.key.repo = r.owner ∧ t.attempt = r.attempt ∧ t.key.checkId = r.job ∧
    t.key.spec = r.spec ∧ t.merged = r.candidate ∧ t.key.scope = r.scope := by
  unfold queued at h
  split at h
  · contradiction
  · simpa [atTarget] using h

-- A report that copies the original job key but changes a null base to
-- a Tree cannot be an observation of that original lease.
theorem wrongBase (miss : SequenceWire.readDigest b ≠ some r.base) :
    failed r (.array [v,c,b,k,d,q,x,y,z,f,l,m]) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact miss (failure h).2.1

#print axioms witness
#print axioms failure
#print axioms sameBase
#print axioms pass
#print axioms matched
#print axioms wrongBase

end Wvn.LeaseSettlement
