import RetractEpoch
import ScopeCapacity

/- PS-WIRE-LOG-05. Compare an explicit inclusive range with the
   endpoint check. The compact form requires exactly the two
   endpoints on overflow and invalidates every scope. Both revert
   shapes invalidate the entire suffix. The caller
   supplies the independently derived landed chain and affected set. -/
namespace Wvn.RetractionRange
open WireCbor (Data)
open SequenceWire (Digest)
open RetractEpoch (Change)

structure Binding where
  start : Digest
  tips : List Digest
  change : Change

def parse (raw : ByteArray) : Option Binding := do
  let value ← RecordCbor.decode raw
  guard (LogSchemas.retract value)
  let .array [rev,.array ids,_,_] := value | none
  return ⟨← Digest.read rev,← ids.mapM Digest.read,← RetractEpoch.parse value⟩

def binds (r : Binding) (actual : List Digest) :=
  decide (actual.head? = some r.start ∧ r.tips.head? = some r.start ∧
    r.tips.getLast? = actual.getLast? ∧ 1 ≤ r.tips.length ∧ r.tips.length ≤ 65536)

def complete (r : Binding) (actual affected : List Digest) :=
  binds r actual && decide (r.tips = actual) && RetractEpoch.covers r.change affected

def suffix (r : Binding) (actual affected : List Digest) :=
  binds r actual && RetractEpoch.covers r.change affected &&
  if actual.length ≤ 65536 then decide (r.tips = actual)
  else r.change.all && decide (r.tips.length = 2)

def admitted := suffix

theorem scopeCut (ok : admitted r actual affected = true) :
    actual.head? = some r.start ∧ RetractEpoch.covers r.change affected = true := by
  simp only [admitted,suffix,binds,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.2⟩

theorem single (one : r.tips = [r.start]) (accepted : admitted r actual affected = true) :
    actual = [r.start] := by
  simp only [admitted,suffix,Bool.and_eq_true] at accepted
  split at accepted
  · rw [← of_decide_eq_true accepted.2,one]
  · simp [one] at accepted

theorem bounded (ok : complete r actual affected = true) : actual.length ≤ 65536 := by
  simp only [complete,binds,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← ok.1.2]
  exact ok.1.1.2.2.2.2

theorem noList (uniq : actual.Nodup) (long : 65536 < actual.length)
    (all : ∀ i ∈ actual, i ∈ r.tips) : binds r actual = false := by
  have cap := ScopeCapacity.enough uniq all
  simp only [binds,decide_eq_false_iff_not]
  omega

theorem short (small : actual.length ≤ 65536) :
    admitted r actual affected = complete r actual affected := by
  simp only [admitted,suffix,complete,if_pos small]
  rw [Bool.and_assoc,Bool.and_assoc,Bool.and_comm (RetractEpoch.covers _ _)]

theorem global (long : 65536 < actual.length) (ok : admitted r actual affected = true) :
    r.change.all = true ∧ r.change.scopes = [] ∧ r.tips.length = 2 ∧
    r.tips.head? = actual.head? ∧ r.tips.getLast? = actual.getLast? := by
  simp only [admitted,suffix,binds,Bool.and_eq_true,decide_eq_true_eq,if_neg (Nat.not_le.mpr long)] at ok
  have empty := ok.1.2
  simp [RetractEpoch.covers,ok.2.1] at empty
  exact ⟨ok.2.1,empty,ok.2.2,ok.1.1.2.1.trans ok.1.1.1.symm,ok.1.1.2.2.1⟩

theorem allScopes (long : 65536 < actual.length) (ok : admitted r actual affected = true)
    (advance : RetractEpoch.update s r.change k = some t) :
    RetractEpoch.total t = RetractEpoch.total s + 1 := by
  simpa [(global long ok).1] using (RetractEpoch.exact advance).2

theorem endpoints (a b c d : Digest) :
    let r : Binding := ⟨a,[a,c],⟨false,[]⟩⟩
    binds r [a,b,c] = true ∧ complete r [a,b,c] [d] = false ∧
    admitted r [a,b,c] [d] = false := by
  simp [binds,complete,admitted,suffix,RetractEpoch.covers]

-- Negative control for the disallowed simultaneous local and Repository bump.
def listed (before : RetractEpoch.Counts) (c : Change) (k : Digest) :=
  before.epoch + (if c.all then 1 else 0) +
  before.localGen + (c.scopes.filter (fun x => decide (x = k))).length

theorem disagreement (x : Digest) :
    RetractEpoch.covers ⟨true,[x]⟩ [x] = false ∧
    RetractEpoch.update ⟨5,3⟩ ⟨true,[x]⟩ x = some ⟨6,3⟩ ∧
    listed ⟨5,3⟩ ⟨true,[x]⟩ x = 10 ∧ RetractEpoch.total ⟨6,3⟩ = 9 := by
  refine ⟨by simp [RetractEpoch.covers],?_,by simp [listed],rfl⟩
  simp only [RetractEpoch.update,if_true]
  rfl

#print axioms scopeCut
#print axioms single
#print axioms bounded
#print axioms noList
#print axioms short
#print axioms global
#print axioms allScopes
#print axioms endpoints
#print axioms disagreement

end Wvn.RetractionRange
