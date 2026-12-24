import ReceiptBytes
import AttemptChain

/- PS-WIRE-CHK-03..04 and PS-MUT-CHK-01. Use the complete
   JobOriginKey retained by the dispatch. The Runner owns the
   local ledger. Its durability, truthful cleanup flag and inability
   to start tombstoned work are explicit provider obligations. -/
namespace Wvn.RecoveryReply
open WireCbor (Data)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash)
open AttemptChain (Stop)

def signer : Data → Option Digest
  | .array [_,_,_,_,_,key,_,_] => Digest.read key
  | _ => none

def status (expected : Data) : Data → Option Data
  | .array [.nat 1,o,_,r] => do
    guard (RecordEquality.same 32 expected o)
    return r
  | _ => none

def read (hash : Hash) (verify : Verify) (expected vk : Data) (raw : ByteArray) : Option Data := do
  let response ← ReceiptBytes.envelope SignedRecords.signedRecovery raw
  let kid ← signer expected
  guard (SignatureBinding.accept hash verify SignatureBinding.recoveryDomain response.body kid vk response.signature)
  status expected response.value

-- For Settled, the final flag is interpreted as cleanup_verified.
def stop : Data → Option Stop
  | .array [.nat 1,.array [.flag true]] => some (.neverStarted true true)
  | .array [.nat 2,.array [.nat terminal,.nat _,.flag cleaned]] => some (.settled true cleaned terminal)
  | _ => none

def permits (running : Bool) (reply : Data) :=
  (stop reply).any (AttemptChain.proof running)

theorem binding (ok : status expected v = some result) :
    ∃ ms, v = .array [.nat 1,expected,ms,result] := by
  unfold status at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨eq,rfl⟩ := ok
    rw [RecordEquality.equal eq]
    exact ⟨_,rfl⟩
  · contradiction

theorem signed {h : Hash} {v : Verify} (ok : read h v expected vk raw = some result) :
    ∃ env kid ms, ReceiptBytes.envelope SignedRecords.signedRecovery raw = some env ∧
      signer expected = some kid ∧ env.value = .array [.nat 1,expected,ms,result] ∧
      SignatureBinding.accept h v SignatureBinding.recoveryDomain env.body kid vk env.signature = true := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨env,a,kid,b,valid,matchOrigin⟩ := ok
  obtain ⟨ms,eq⟩ := binding matchOrigin
  exact ⟨env,kid,ms,a,b,eq,valid⟩

-- Stopping a local attempt does not authorize an automatic replacement.
-- Recovery.retry also checks JobKind, terminal kind and the fsync fence.
theorem stopOnly (ok : permits running reply = true) :
    (reply = .array [.nat 1,.array [.flag true]] ∧ running = false) ∨
    ∃ kind code, reply = .array [.nat 2,.array [.nat kind,.nat code,.flag true]] := by
  unfold permits stop at ok
  split at ok
  · simp_all [AttemptChain.proof]
  · simp_all [AttemptChain.proof]
  · contradiction

theorem closes (ok : permits running r = true)
    (live : s.live = some (origin,running)) :
    ∃ proof, stop r = some proof ∧
      AttemptChain.step s (.close origin proof) = some {s with live := none} := by
  cases h : stop r with
  | none => simp [permits,h] at ok
  | some p =>
    have yes : AttemptChain.proof running p = true := by simpa [permits,h] using ok
    exact ⟨p,rfl,by simp [AttemptChain.step,live,yes]⟩

theorem deny :
    permits false (.array [.nat 0,.array []]) = false ∧
    permits true (.array [.nat 1,.array [.flag true]]) = false ∧
    permits false (.array [.nat 1,.array [.flag false]]) = false ∧
    permits true (.array [.nat 2,.array [.nat 1,.nat 0,.flag false]]) = false := by decide

#print axioms binding
#print axioms signed
#print axioms stopOnly
#print axioms closes
#print axioms deny

end Wvn.RecoveryReply
