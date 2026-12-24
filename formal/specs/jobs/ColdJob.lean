import RunnerLease
import RecordEquality

/- PS-WIRE-LOG-04, PS-WIRE-CHK-03..04. Reconstruct the job request
   using only the signed payload, the entry and the resolved CheckSpec.
   No RPC reply or authority carried over from a previous boot is needed.
   Byte identity, both signatures, grant resolution, index and time cuts
   are checked by the surrounding predicates. -/
namespace Wvn.ColdJob
open WireCbor (Data)
open SequenceWire (Digest)
open RecordEquality (same equal)
open EntryMerkle (Hash)

structure Request where
  origin : Data
  inputs : Data
  repo : Data
  kind : Nat
  name : Data
  attempt : Data
  key : Data
  request : Digest
  epoch : Nat
  candidate : Data
  base : Data
  spec : Data
  scope : Data
  strict : Bool
  taint : Nat
  target : Data
  upstream : Data
  preimage : Data

def parse : Data → Data → Option Request
  | o@(.array [repo,.nat k,key,a,_,kid,req,.nat ep]),
    i@(.array args) => do
    let [cand,base,_,scope,spec,.flag strict,.nat taint,q,_,upstream] := args | none
    return ⟨o,i,repo,k,key,a,kid,← Digest.read req,ep,cand,base,spec,scope,strict,taint,q,upstream,
      .array ([.nat 1,repo,.nat k,key] ++ args)⟩
  | _,_ => none

def queued (r : Request) : Data → Bool
  | .null => true
  | .array [repo,_,_,_,_,cand,job,spec,scope,_,a] =>
    decide (r.kind = 0) && same 32 repo r.repo && same 32 job r.name &&
      same 32 spec r.spec && same 32 cand r.candidate && same 32 scope r.scope && same 32 a r.attempt
  | _ => false

def receipt (r : Request) : Data → Bool
  | .array [_,repo,kid,job,spec,_,_,_,root,scope,_,.flag strict,.nat taint,_,_,_,_,_,_,_,_,_,upstream] =>
    same 32 repo r.repo && same 32 kid r.key && same 32 job r.name && same 32 spec r.spec &&
      same 32 root r.candidate && same 32 scope r.scope && same 32 upstream r.upstream && decide (strict = r.strict ∧ taint = r.taint)
  | _ => false

def terminal (r : Request) (k : Nat) : Data → Bool
  | .array [.nat 0,.array [.bytes bs,_]] =>
    decide (k = 0) && (RecordCbor.decode bs).any (receipt r)
  | .array [.nat 1,.array [_,candidate,base,spec,scope,q,_,_,_,_,_,_]] =>
    decide (k = 1) && same 32 candidate r.candidate && same 32 base r.base &&
      same 32 spec r.spec && same 32 scope r.scope && same 32 q r.target
  | .array [.nat 2,_] => decide (k = 2)
  | .array [.nat 3,.array [.nat 1,.nat _,.flag true]] => decide (k = 3)
  | _ => false

def authorized (h : Hash) (origin target : Data) (k : Nat) (msg : Data) : Option Request := do
  guard (SignedRecords.settlement msg)
  let .array [_,o,fields,result] := msg | none
  let r ← parse o fields
  guard (same 32 o origin && same 32 target r.target && queued r target)
  guard (RunnerLease.binds h "wvn-job-req-v1" r.request r.preimage)
  guard (terminal r k result)
  return r

def atRecord (h : Hash) (entry msg : Data) : Option Request := do
  guard (LogSchemas.inspect entry = some 14)
  let .array [_,_,.array [_,o,.nat k,_,target,_]] := entry | none
  authorized h o target k msg

def dispatch (r : Request) :=
  Data.array [r.repo,.nat 13,.array [r.origin,r.inputs]]

abbrev Prior := Nat × Nat × Data

def earlier (r : Request) (cut : Nat) (history : List Prior) :=
  history.any fun (ordinal,ep,d) =>
    decide (ordinal < cut ∧ ep = r.epoch) && same 32 d (dispatch r)

def stateful (r : Request) (spec : Data) : Option Bool := do
  let .array [_,name,_,.flag strict,_,_,.flag safe,_,_,_,_] := spec | none
  guard (r.kind = 0 → same 32 name r.name = true)
  return AttemptChain.dispatchNeeded r.kind (strict && r.strict) safe

def check (h : Hash) (e m spec : ByteArray) (cut epoch : Nat) (history : List Prior) : Option Request := do
  let r ← atRecord h (← RecordCbor.decode e) (← RecordCbor.decode m)
  guard (0 < r.epoch ∧ r.epoch ≤ epoch ∧ epoch < LogBounds.M ∧ cut < LogBounds.M-2)
  let cfg ← RecordCbor.decode spec
  guard (SignedRecords.spec cfg)
  let id ← Digest.read r.spec
  guard (RunnerLease.binds h "wvn-check-spec-v1" id cfg)
  let needed ← stateful r cfg
  guard (earlier r cut history = needed)
  return r

variable {h : Hash}

theorem verified (ok : authorized h o q k m = some r) :
    SignedRecords.settlement m = true ∧
    q = r.target ∧ queued r q = true ∧
    RunnerLease.binds h "wvn-job-req-v1" r.request r.preimage = true ∧
    ∃ v fields result, m = .array [v,o,fields,result] ∧
      parse o fields = some r ∧ terminal r k result = true := by
  simp [authorized,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨valid,rest⟩ := ok
  split at rest
  · simp [Option.bind_eq_some_iff] at rest
    obtain ⟨_,read,⟨origin,target,queue⟩,signed,answer,rfl⟩ := rest
    cases equal origin
    exact ⟨valid,equal target,queue,signed,_,_,_,rfl,read,answer⟩
  · contradiction

theorem hashBound (ok : authorized h o q k m = some r) :
    ∃ raw, JournalCbor.encodeAt 32 r.preimage = some raw ∧
    h r.request.alg ("wvn-job-req-v1".toUTF8.push 0 ++ raw) = some r.request.bytes :=
  RunnerLease.encoded (verified ok).2.2.2.1

theorem deterministic (ok : terminal r k (.array [.nat 1,.array
    [v,c,b,s,d,t,x,y,z,f,l,u]]) = true) :
    k = 1 ∧ c = r.candidate ∧ b = r.base ∧ s = r.spec ∧ d = r.scope ∧ t = r.target := by
  simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨tag,tree⟩,base⟩,spec⟩,scope⟩,target⟩ := ok
  exact ⟨tag,equal tree,equal base,equal spec,equal scope,equal target⟩

theorem neverStarted (ok : terminal r 3 out = true) :
    ∃ t, out = .array [.nat 3,.array [.nat 1,.nat t,.flag true]] := by
  unfold terminal at ok
  split at ok <;> simp_all

theorem dispatchBeforeRetry
    (valid : authorized h o q 3 payload = some req) :
    ∃ v fields t, payload = .array [v,o,fields,.array [.nat 3,.array [.nat 1,.nat t,.flag true]]] ∧
      parse o fields = some req := by
  obtain ⟨_,_,_,_,v,fields,out,eq,parseRow,yes⟩ := verified valid
  obtain ⟨t,rfl⟩ := neverStarted yes
  exact ⟨v,fields,t,eq,parseRow⟩

theorem dispatched (ok : earlier r cut history = true) :
    ∃ i < cut, (i,r.epoch,dispatch r) ∈ history := by
  simp only [earlier,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨i,e,d⟩,mem,⟨lt,rfl⟩,eq⟩ := ok
  cases equal eq
  exact ⟨i,lt,mem⟩

theorem contract (ok : check h e m spec cut epoch history = some r) :
    r.epoch ≤ epoch ∧
    ∃ cfg needed, RecordCbor.decode spec = some cfg ∧ stateful r cfg = some needed ∧
      earlier r cut history = needed ∧
      (needed = true → ∃ i < cut, (i,r.epoch,dispatch r) ∈ history) := by
  simp [check,guard,Option.bind_eq_some_iff,-Bool.exists_bool] at ok
  obtain ⟨_,_,_,_,_,_,⟨_,ep,_,_⟩,cfg,read,_,_,_,_,need,how,yes,rfl⟩ := ok
  exact ⟨ep,cfg,need,read,how,yes,fun used => dispatched (yes.trans used)⟩

theorem preimage (ok : parse (.array [repo,.nat k,name,a,runner,kid,req,.nat ep])
    (.array [cand,b,driver,scope,spec,.flag strict,.nat t,q,ext,u]) = some r) :
    r.preimage = .array [.nat 1,repo,.nat k,name,cand,b,driver,scope,spec,.flag strict,.nat t,q,ext,u] ∧
    r.target = q ∧ r.epoch = ep := by
  simp [parse,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl⟩

#print axioms verified
#print axioms hashBound
#print axioms deterministic
#print axioms neverStarted
#print axioms dispatchBeforeRetry
#print axioms dispatched
#print axioms contract
#print axioms preimage

end Wvn.ColdJob
