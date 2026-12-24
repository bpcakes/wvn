import JobEntryWire
import RecoverWire
import ProjectionLimits
/- sharded WIRE-SFR-01, sharded WIRE-REP-10, sharded MUT-CHK-02..03 and RFC §6.4.
   Test whether cleanup is recoverable from a terminal record. The
   stronger rule treats terminal cleanup as a precondition to append. -/
namespace Wvn.StopEvidence
open WireCbor WireSettlement ReceiptWire

def clean : Result → Bool
  | .passed _ => true
  | .failed r => r.clean
  | .cancelled yes _ => yes

def projected (o : Origin) (r : Result) (retained : Data) : Data :=
  .array [o.wire,.nat r.kind,retained]

def reportFor (o : Origin) (cleaned : Bool) : Report :=
  ⟨o,none,1,cleaned,true,0,none,""⟩

theorem both (valid : o.valid = true) (verified : Bool) :
    (reportFor o verified).valid = true := by
  simp [reportFor,Report.valid,valid]
  decide

theorem failures (valid : o.valid = true) (earlier : before < after) :
    (reportFor o true).wire ≠ (reportFor o false).wire ∧
    projected o (.failed (reportFor o true)) .null = projected o (.failed (reportFor o false)) .null ∧
    JobEntryWire.closes o before after (projected o (.failed (reportFor o false)) .null) = true := by
  refine ⟨distinctPayloads (by simp [reportFor]),rfl,?_⟩
  simp [JobEntryWire.closes,projected,Result.kind,originRound,earlier,JobEntryWire.payload,valid,JobEntryWire.retention]

theorem cancellations (valid : o.valid = true) (earlier : before < after) :
    projected o (.cancelled true reason) .null = projected o (.cancelled false reason) .null ∧
    JobEntryWire.closes o before after (projected o (.cancelled false reason) .null) = true := by
  refine ⟨rfl,?_⟩
  simp [JobEntryWire.closes,projected,Result.kind,originRound,earlier,JobEntryWire.payload,valid,JobEntryWire.retention]

theorem erased (o : Origin) : ¬∃ read : Data → Bool, ∀ r, read (projected o r .null) = clean r :=
  ProjectionLimits.determined (erase := fun r => projected o r .null)
    (x := .cancelled true "") (y := .cancelled false "") rfl (by decide)

-- Compare the bare structural admission to the admission guarded by
-- verified terminal cleanup. No grant to retry a deployment follows
-- from this local decision alone.
def admission (verify : Verify) (o : Origin) (dispatch settleAt : Nat)
    (raw : ByteArray) (kept : Data) : Option (Bool × Bool) := do
  let (job,answer) ← settle verify raw
  guard (job = o)
  let bare := JobEntryWire.closes o dispatch settleAt (projected o answer kept)
  return (bare,bare && clean answer)

theorem certifies (ok : admission verify o dispatch n raw kept = some (b,true)) :
    b = true ∧ dispatch < n ∧ ∃ r, settle verify raw = some (o,r) ∧ clean r = true ∧
      JobEntryWire.retention o.kind r.kind kept = true := by
  unfold admission at ok
  obtain ⟨⟨job,r⟩,signed,h⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Option.bind_eq_some_iff] at h
  obtain ⟨rfl,g,yes,cleanup⟩ := h
  obtain ⟨lt,_,_,_,retained⟩ := JobEntryWire.exactOrigin yes
  exact ⟨g.symm.trans yes,lt,r,signed,cleanup,retained⟩

-- A reboot preserves the established stop fact, including a tombstone
-- committed before the runner signed NeverStarted.
def evidence (s : RecoverWire.State) := RecoverWire.stopped s

theorem ledger (seen : (l : RecoverWire.Ledger) k = some s)
    (stop : evidence s = true) (future : List RecoverWire.Event) :
    future.foldl RecoverWire.step l k = some s ∧ s ≠ .running := by
  have terminal : RecoverWire.finalState s := by
    cases s <;> simp_all [RecoverWire.finalState,evidence,RecoverWire.stopped]
  exact ⟨RecoverWire.permanentAfter seen terminal future,by intro eq; cases eq; exact terminal⟩

#print axioms both
#print axioms failures
#print axioms cancellations
#print axioms erased
#print axioms certifies
#print axioms ledger
end Wvn.StopEvidence
