import RecoveryReply
import RunnerLedger

/- PS-MUT-CHK-01. The automatic trace is indexed per logical job,
   or per external_op_id for ExternalEffect. Classify from the
   authenticated DispatchStatefulJob. Only a stop that permits
   replacement releases the reservation in this trace. Final settlement
   and operator reconciliation have no automatic release action. -/
namespace Wvn.Recovery
open AttemptChain (Origin Stop proof)
open RunnerLedger (State Event init)
open LogReplay (replay)
open WireCbor (Data)
open SequenceWire (Digest)
open LogBounds (M)

inductive Account where
  | ordinary (repo : String) (kind : Nat) (key : String)
  | effect (operation : Digest)
  deriving DecidableEq

def account (repo : String) (kind : Nat) (key : String) (effect : Option Digest) :=
  if kind < 3 then some (Account.ordinary repo kind key)
  else if kind = 3 then effect.map Account.effect else none

theorem sameEffect (r s a b : String) (d : Digest) :
    account r 3 a (some d) = account s 3 b (some d) := rfl

theorem required (ok : account r 3 job op = some k) :
    ∃ d, op = some d ∧ k = .effect d := by
  simpa [account,Option.map_eq_some_iff,eq_comm] using ok

-- Verified, durable and cleanup bits are observations of the runner
-- ledger and the signed report, or a separately confirmed revocation.
def retry (kind : Nat) (started : Bool) (why : Stop) :=
  decide (kind ≤ 3) && proof started why && match why with
  | .neverStarted _ _ => true
  | .settled _ _ terminal => decide (kind < 3 ∧ (terminal = 1 ∨ terminal = 2))
  | .revoked _ _ _ => decide (kind < 3)

theorem external : retry 3 started why = true ↔
    started = false ∧ why = .neverStarted true true := by
  cases why <;> simp [retry,proof] <;> grind

theorem hermetic (small : k < 3) (ok : retry k started why = true) :
    (started = false ∧ why = .neverStarted true true) ∨
    why = .settled true true 1 ∨ why = .settled true true 2 ∨ why = .revoked true true true := by
  cases why <;> simp [retry,proof] at * <;> grind

def increasing (a b : Nat) := decide (0 < a ∧ a < b ∧ b < M)

-- Authorization and the public key come from the historical Runner cut.
def reported (h : EntryMerkle.Hash) (v : SignatureBinding.Verify)
    (origin vk : Data) (raw : ByteArray) (active authorized : Bool) (next : Nat) :
    Option Bool := do
  guard authorized
  let .array [_,.nat k,_,.nat old,_,_,_,_] := origin | none
  let status ← RecoveryReply.read h v origin vk raw
  return increasing old next && (RecoveryReply.stop status).any (retry k active)

variable {h : EntryMerkle.Hash} {v : SignatureBinding.Verify}

theorem signedExternal
    (ok : reported h v (.array [r,.nat 3,j,.nat old,w,k,d,e]) vk raw started allowed n = some true) :
    allowed = true ∧ started = false ∧ old < n ∧ n < M ∧
    RecoveryReply.read h v (.array [r,.nat 3,j,.nat old,w,k,d,e]) vk raw =
      some (.array [.nat 1,.array [.flag true]]) := by
  simp [reported,guard,increasing,Option.bind_eq_some_iff,Option.any_eq_true,external] at ok
  obtain ⟨yes,row,read,⟨_,fresh,cap⟩,parsed,notStarted⟩ := ok
  unfold RecoveryReply.stop at parsed
  split at parsed <;> first | exact ⟨yes,notStarted,fresh,cap,read⟩ | cases parsed

def base (k : Nat) := if k = 3 then RunnerLedger.strict else RunnerLedger.step

def allows (k : Nat) (s : State) : Event → Bool
  | .message (.dispatch o) => decide (o.kind = k ∧ k ≤ 3)
  | .message (.close o why) => s.ledger.live.any fun z =>
      decide (z.1 = o ∧ o.kind = k) && retry k z.2 why
  | _ => true

def step (k : Nat) (s : State) (e : Event) :=
  if allows k s e then base k s e else none

theorem projected (ok : replay (step k) s es = some t) : replay (base k) s es = some t := by
  induction es generalizing s with
  | nil => exact ok
  | cons e es ih =>
    obtain ⟨m,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [e]) (after := es) ok
    have act : step k s e = some m := left
    unfold step at act
    split at act
    · simpa [replay,act] using ih right
    · contradiction

theorem one (ok : step k s e = some t) : RunnerLedger.step s e = some t := by
  unfold step base at ok
  split at ok
  · split at ok
    · exact RunnerLedger.strictRefines ok
    · exact ok
  · contradiction

theorem dispatch (ok : step k s (.message (.dispatch o)) = some t) :
    o.kind = k ∧ s.ledger.live = none ∧ (∀ n ∈ s.ledger.seen, n < o.attempt) ∧
      t.ledger.seen = o.attempt :: s.ledger.seen := by
  have act := one ok
  simp [RunnerLedger.step,Option.bind_eq_some_iff] at act
  obtain ⟨_,started,rfl⟩ := act
  have eq : o.kind = k := by
    by_cases g : o.kind = k
    · exact g
    · simp [step,allows,g] at ok
  exact ⟨eq,(AttemptChain.stopFirst started).1,(AttemptChain.increasing started).2.2⟩

theorem externalClose (ok : step 3 s (.message (.close o reason)) = some t) :
    s.ledger.live = some (o,false) ∧ reason = .neverStarted true true := by
  unfold step at ok
  split at ok
  · rename_i h
    simp [allows,Option.any_eq_true,external] at h
    obtain ⟨_,a,⟨rfl,_⟩,rfl,rfl⟩ := h
    exact ⟨a,rfl⟩
  · contradiction

theorem externalBound (ok : replay (step 3) init es = some t) :
    t.calls.length ≤ 1 := RunnerLedger.requestLimit (projected ok)

theorem ordinaryBound (small : k < 3) (ok : replay (step k) init es = some t) :
    t.calls.Nodup := by
  have run := projected ok
  rw [base,if_neg (by omega)] at run
  exact RunnerLedger.oncePerAttempt run

#print axioms sameEffect
#print axioms required
#print axioms external
#print axioms hermetic
#print axioms signedExternal
#print axioms projected
#print axioms one
#print axioms dispatch
#print axioms externalClose
#print axioms externalBound
#print axioms ordinaryBound

end Wvn.Recovery
