import CompanionRecords
import AttemptChain
import EntryMerkle
/- PS-WIRE-CHK-04 and PS-WIRE-LOG-04. Separate the RPC codec from
   verifying the CheckSpec and request commitments, the prior dispatch
   and the authorized runner. A null response carries no lease. -/
namespace Wvn.RunnerLease
open RecordCbor SignedRecords
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)

def candidate := fields [segment,slash,digest,digest,bytes 32 32]
def regenContext := fields [maybe,digest,digest]
def reply := fields [version,origin,optional integer,leaseInputs,spec,integer,optional candidate,optional regenContext]

theorem width (ok : reply x = true) : ∃ xs, x = .array xs ∧ xs.length = 8 := shape ok
def calls : List Test := [
  fields [version,segment,digest,segment,bit,many 1 64 segment,u32,u32], optional reply,
  fields [version,segment,bit,many 1 4096 digest],
  fields [version,many 0 4096 (fields [digest,num 0 255,bytes 0 134217728])],
  fields [version,origin,integer], fields [version,flag,integer],
  fields [version,origin], signedRecovery,
  fields [version,signedSettlement,optional target,many 0 256 packMeta],
  fields [version,integer,digest], CompanionRecords.submit]

def test (i : Nat) (bs : ByteArray) :=
  (calls[i]?).any fun shape => (decode bs).any shape

def dispatchAt (k : Nat) (strict dupSafe : Bool) (atIndex : Option Nat)
    (earlier : List (Nat × Data)) (cut : Nat) (dispatch : Data) :=
  if AttemptChain.dispatchNeeded k strict dupSafe then
    atIndex.any fun i => decide (i < cut) &&
      earlier.any fun (j,d) => i == j && EntryLinks.eqBytes d dispatch
  else atIndex.isNone

structure Key where
  alg : Nat
  request : Digest
  specId : Digest
  job : Nat
  strict : Bool
  dupSafe : Bool
  spec : Data
  expected : Data
  preimage : Data
  position : Option Nat

def optionalNumber : Data → Option (Option Nat)
  | .null => some none
  | .nat x => some (some x)
  | _ => none

def parse (raw : Data) (specId : Digest) : Option Key := do
  let .array [_,o,dispatch,inputs,c,_,opened,regen] := raw | none
  let .array args := inputs | none
  let [_,_,_,_,id',.flag effective,_,queue,external,binding] := args | none
  guard (EntryLinks.agree binding .null = EntryLinks.agree opened .null)
  let .array [r,.nat k,key,_,_,_,req,_] := o | none
  guard (k = 1 ∨ EntryLinks.agree regen .null = true)
  let .array [_,id,.array _,.flag strict,_,_,.flag dup,_,_,_,_] := c | none
  guard (Digest.read id' = some specId ∧ (k = 0 → EntryLinks.agree id key = true))
  guard (EntryLinks.localTarget r queue && EntryLinks.effect [.nat k] external)
  let d ← Digest.read req
  guard (d.alg = specId.alg)
  return ⟨d.alg,d,specId,k,strict && effective,dup,c,.array [r,.nat 13,.array [o,inputs]],
    .array ([.nat 1,r,.nat k,key] ++ args),← optionalNumber dispatch⟩

theorem skipIff (ok : dispatchAt k (strict && effective) dupSafe pos prior cut entry = true) :
    pos = none ↔ k = 0 ∧ effective = true ∧ strict = true ∧ dupSafe = true := by
  unfold dispatchAt AttemptChain.dispatchNeeded at ok
  cases strict <;> cases effective <;> cases dupSafe <;> cases pos <;> simp_all <;> grind

def binds (hash : Hash) (name : String) (d : Digest) (value : Data) : Bool :=
  (JournalCbor.encodeAt 32 value).any fun bs => decide
    (evaluate hash d.alg (name.toUTF8.push 0 ++ bs) = some d)

def check (hash : Hash) (prior : List (Nat × Data)) (cut : Nat) (specId : Digest) (raw : ByteArray) :
    Option Key := do
  let data ← decode raw
  guard (reply data)
  let k ← parse data specId
  guard (binds hash "wvn-check-spec-v1" k.specId k.spec)
  guard (binds hash "wvn-job-req-v1" k.request k.preimage)
  guard (dispatchAt k.job k.strict k.dupSafe k.position prior cut k.expected)
  return k

theorem dispatchIff (ok : dispatchAt k a b pos prior cut entry = true) :
    pos = none ↔ k = 0 ∧ a = true ∧ b = true := by
  rw [← AttemptChain.skipOnly]
  unfold dispatchAt at ok
  cases h : AttemptChain.dispatchNeeded k a b <;> cases pos <;> simp_all

theorem earlier (ok : dispatchAt k a b (some i) prior cut entry = true) :
    i < cut ∧ ∃ x, (i,x) ∈ prior ∧ EntryLinks.eqBytes x entry = true := by
  simp [dispatchAt] at ok
  grind

theorem encoded {hash : Hash} (ok : binds hash domain digestId data = true) :
    ∃ bytes, JournalCbor.encodeAt 32 data = some bytes ∧
      hash digestId.alg (domain.toUTF8.push 0 ++ bytes) = some digestId.bytes := by
  simp only [binds,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨b,h,e⟩ := ok
  exact ⟨b,h,(EntryMerkle.observed e).2.1⟩

theorem admissible {hash : Hash} (ok : check hash prior cut specId bs = some k) :
    (∃ data, decode bs = some data ∧ reply data = true ∧ parse data specId = some k) ∧
    binds hash "wvn-check-spec-v1" k.specId k.spec = true ∧
    binds hash "wvn-job-req-v1" k.request k.preimage = true ∧
    dispatchAt k.job k.strict k.dupSafe k.position prior cut k.expected = true := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,c,_,p,s,q,a,rfl⟩ := ok
  exact ⟨⟨d,h,c,p⟩,s,q,a⟩

theorem parity : AttemptChain.dispatchNeeded 0 true true = false ∧
    AttemptChain.dispatchNeeded 0 false true = true := by decide

#print axioms width
#print axioms skipIff
#print axioms dispatchIff
#print axioms earlier
#print axioms encoded
#print axioms admissible
#print axioms parity

end Wvn.RunnerLease
