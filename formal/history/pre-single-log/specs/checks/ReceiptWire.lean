import WireSettlement
import RevisionWire
/- sharded WIRE-CHK-01 and sharded WIRE-SFR-01. The verifier is an interface to
   the signature primitive. A signed settlement and its embedded Receipt
   have separate preimages and must agree on the signer and job key. -/
namespace Wvn.ReceiptWire
open WireCbor WireFields WireSettlement

def pairs (limit : Nat) (key value : Data → Bool) : Data → Bool
  | .map xs => decide (xs.length ≤ limit) && xs.all (fun e => key e.1 && value e.2)
  | _ => false

def metadata := pairs 65536 segmentId (text 0 4096)

def artifact : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes repr,.flag chunks,.nat n,k,m]] =>
    TreeWire.file b repr chunks n && segmentId k && metadata m
  | .array [.nat 1,.array [uri,alg,digest,k,m]] =>
    text 1 4096 uri && num 0 1 alg && octets 32 digest && segmentId k && metadata m
  | _ => false

def artifacts := pairs 4096 slashId artifact

structure Receipt where
  repo : String
  signer : ByteArray
  check : String
  spec : ByteArray
  assurance : Nat
  platform : String
  variant : String
  tree : ByteArray
  scope : ByteArray
  base : Option ByteArray
  strict : Bool
  taint : Nat
  env : ByteArray
  tests : Nat
  outputs : Data
  log : Option ByteArray
  started : Nat
  settled : Nat

def Receipt.wire (x : Receipt) : Data :=
  .array [.nat 1,.text x.repo,.bytes x.signer,.text x.check,.bytes x.spec,.nat x.assurance,
    .text x.platform,.text x.variant,.bytes x.tree,.bytes x.scope,field (x.base.map Data.bytes),
    .flag x.strict,.nat x.taint,.bytes x.env,.nat 0,.flag true,.flag true,.nat x.tests,
    x.outputs,field (x.log.map Data.bytes),.nat x.started,.nat x.settled]

def fields : Data → Option Receipt
  | .array [.nat 1,.text r,.bytes s,.text c,.bytes d,.nat a,.text p,.text v,.bytes t,.bytes scope,
      b,.flag strict,.nat taint,.bytes env,.nat 0,.flag true,.flag true,.nat tests,
      out,l,.nat start,.nat stop] => do
    return ⟨r,s,c,d,a,p,v,t,scope,← optional blob b,strict,taint,env,tests,out,
      ← optional blob l,start,stop⟩
  | _ => none

def Receipt.valid (x : Receipt) :=
  identifier true x.repo && scopedName x.check && identifier true x.platform &&
    identifier true x.variant && artifacts x.outputs &&
    (x.base.all fun b => decide (b.size = 32)) && (x.log.all fun b => decide (b.size = 32)) &&
    decide (x.assurance < 2 ∧ x.signer.size = 32 ∧ x.spec.size = 32 ∧ x.tree.size = 32 ∧
      x.scope.size = 32 ∧ x.env.size = 32 ∧ x.tests < 2^32 ∧ x.taint < JournalFrame.maxSQL ∧
      x.started ≤ x.settled ∧ x.settled < JournalFrame.maxSQL)

theorem roundtrip (x : Receipt) : fields x.wire = some x := by
  rcases x with ⟨_,_,_,_,_,_,_,_,_,_|_,_,_,_,_,_,_|_,_,_⟩ <;> rfl

theorem inverse (ok : fields d = some r) : r.wire = d := by
  fun_cases fields d
  · simp [fields,Option.bind_eq_some_iff] at ok
    obtain ⟨b,hb,l,hl,rfl⟩ := ok
    have inv : ∀ {d a}, blob d = some a → Data.bytes a = d := by
      intro v a h; cases v <;> simp_all [blob]
    simp [Receipt.wire,optInverse inv hb,optInverse inv hl]
  · simp_all [fields]

def read (raw : ByteArray) : Option Receipt := do
  guard (1 ≤ raw.size ∧ raw.size ≤ 262144)
  let r ← fields (← ProtocolCbor.read raw)
  guard (r.valid = true)
  return r

theorem exact : read raw = some r ↔
    (1 ≤ raw.size ∧ raw.size ≤ 262144) ∧ ProtocolCbor.Canonical raw r.wire ∧ r.valid = true := by
  constructor
  · intro h
    simp [read,guard,Option.bind_eq_some_iff] at h
    obtain ⟨size,d,canonical,shape,ok⟩ := h
    exact ⟨size,inverse shape ▸ ProtocolCbor.exact.mp canonical,ok⟩
  · rintro ⟨size,syntaxOk,valid⟩
    simp [read,guard,size,ProtocolCbor.exact.mpr syntaxOk,roundtrip,valid]

theorem freshBounds {r : Receipt} (ok : read raw = some r) :
    r.taint < JournalFrame.maxSQL ∧ r.started ≤ r.settled ∧ r.settled < JournalFrame.maxSQL := by
  have v := (exact.mp ok).2.2
  simp only [Receipt.valid,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.2.2.2.2.2.2.2.2

def signed (verify : Verify) : Data → Option Receipt
  | .array [.bytes raw,.bytes sig] => do
    let r ← read raw
    guard (sig.size = 64 ∧ verify r.signer (preimage .receipt raw) sig = true)
    return r
  | _ => none

theorem signedExact : signed verify outer = some r ↔
    ∃ raw sig, outer = .array [.bytes raw,.bytes sig] ∧ read raw = some r ∧
      sig.size = 64 ∧ verify r.signer (preimage .receipt raw) sig = true := by
  constructor
  · intro ok
    fun_cases signed verify outer
    · simp [signed,guard,Option.bind_eq_some_iff] at ok
      exact ⟨_,_,rfl,ok⟩
    · simp_all [signed]
  · rintro ⟨raw,sig,rfl,good,width,yes⟩
    simp [signed,guard,good,width,yes]

def matchesOrigin (o : Origin) (r : Receipt) :=
  decide (r.signer = o.signer ∧ r.repo = o.repo ∧ r.check = o.key)

inductive Result where
  | passed (r : Receipt)
  | failed (report : Report)
  | cancelled (clean : Bool) (reason : String)

def Result.kind : Result → Nat
  | .passed _ => 0
  | .failed _ => 1
  | .cancelled _ _ => 2

def outcome (verify : Verify) (o : Origin) : Data → Option Result
  | .array [.nat 0,inner] => do
    let r ← signed verify inner
    guard (matchesOrigin o r = true)
    return .passed r
  | .array [.nat 1,failed] => do
    let r ← report (.array [.nat 1,o.wire,.array [.nat 1,failed]])
    guard (r.valid = true)
    return .failed r
  | .array [.nat 2,.array [.nat 1,.flag clean,.text reason]] => do
    guard (reason.utf8ByteSize ≤ 4096)
    return .cancelled clean reason
  | _ => none

theorem boundPass (ok : outcome verify o answer = some (.passed r)) :
    ∃ inner, answer = .array [.nat 0,inner] ∧ signed verify inner = some r ∧
      r.signer = o.signer ∧ r.repo = o.repo ∧ r.check = o.key := by
  fun_cases outcome verify o answer <;>
    simp [outcome,matchesOrigin,guard,Option.bind_eq_some_iff] at ok ⊢
  exact ok

def settle (verify : Verify) (raw : ByteArray) : Option (Origin × Result) := do
  let .array [.bytes body,.bytes sig] ← ProtocolCbor.read raw | none
  guard (sig.size = 64 ∧ 1 ≤ body.size ∧ body.size ≤ 524288)
  let .array [.nat 1,job,answer] ← ProtocolCbor.read body | none
  let o ← origin job
  guard (o.valid = true ∧ verify o.signer (preimage .settlement body) sig = true)
  return (o,← outcome verify o answer)

theorem verified (ok : settle verify raw = some (o,a)) :
    ∃ body sig answer, ProtocolCbor.Canonical raw (envelope body sig) ∧
      (sig.size = 64 ∧ 1 ≤ body.size ∧ body.size ≤ 524288) ∧
      ProtocolCbor.Canonical body (.array [.nat 1,o.wire,answer]) ∧
      (o.valid = true ∧ verify o.signer (preimage .settlement body) sig = true) ∧
      outcome verify o answer = some a := by
  simp [settle,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,q⟩ := ok
  split at q
  · simp [guard,Option.bind_eq_some_iff] at q
    obtain ⟨size,b,inner,e⟩ := q
    split at e
    · simp [Option.bind_eq_some_iff] at e
      obtain ⟨j,job,good,op,rfl⟩ := e
      refine ⟨_,_,_,ProtocolCbor.exact.mp h,size,?_,good,op⟩
      rw [originInverse job]
      exact ProtocolCbor.exact.mp inner
    · contradiction
  · contradiction

#print axioms roundtrip
#print axioms inverse
#print axioms exact
#print axioms freshBounds
#print axioms signedExact
#print axioms boundPass
#print axioms verified
end Wvn.ReceiptWire
