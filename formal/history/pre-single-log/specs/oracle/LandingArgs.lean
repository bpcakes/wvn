import LandingEdge
import OracleArgs
/- Test-only order of tags and state fields for the SweepRace graph. -/
namespace Wvn.LandingArgs
open LandingEdge OracleCbor

def phases : List Phase :=
  [.ready,.held,.read,.offer,.rescan,.project,.clear,.released,.finished,.offline]

def cells : List Cell := [.empty,.commit,.abort,.other,.revoke,.barrier,.unobserved,.rejected]

def events : List Event :=
  [.reserve,.crash,.loseOwner,.tick,.compete .other,.compete .revoke,.compete .barrier,
    .commit,.replay,.retry,.reject,.inspect,.decideRead,.abort,.project,.clear,.delayed,.staleInspect]

def state : Value → Option State
  | .array [.nat p,.flag b,.nat now,.nat x,.nat y,.nat k,.flag h,.nat read,.nat result,
      .flag retried,.nat cap,.flag late,.nat cursor,.nat atTime,.nat expiry,.nat sampled,
      .flag owner,.nat attempts,.flag orphan] =>
    return ⟨← phases[p]?,b,now,← cells[x]?,← cells[y]?,k,h,← cells[read]?,← cells[result]?,
      retried,cap,late,cursor,atTime,expiry,sampled,owner,attempts,orphan⟩
  | _ => none

def wire (s : State) : Value :=
  .array [.nat (phases.idxOf s.phase),.flag s.boot,.nat s.now,
    .nat (cells.idxOf s.first),.nat (cells.idxOf s.second),.nat s.checked,.flag s.held,
    .nat (cells.idxOf s.seen),.nat (cells.idxOf s.outcome),.flag s.retried,
    .nat s.captured,.flag s.late,.nat s.cursor,.nat s.decided,.nat s.expiry,
    .nat s.sampled,.flag s.owner,.nat s.retries,.flag s.orphan]

def run (n : Nat) (s : Value) : Option Value := do
  let pre ← state s
  let action ← events[n]?
  return ((step pre action).map wire).getD .null

theorem phaseRound (p : Phase) : phases[phases.idxOf p]? = some p := by cases p <;> decide

theorem cellRound (c : Cell) : cells[cells.idxOf c]? = some c := by cases c <;> decide

theorem roundtrip (s : State) : state (wire s) = some s := by
  simp [state,wire,phaseRound,cellRound]

theorem tags : events.Nodup ∧ phases.Nodup ∧ cells.Nodup := by decide

theorem accepts (h : step s e = some t) (tag : events[n]? = some e) :
    run n (wire s) = some (wire t) := by simp [run,roundtrip,tag,h]

theorem faithful (result : run n (wire s) = some (wire t)) :
    ∃ e, events[n]? = some e ∧ step s e = some t := by
  simp [run,roundtrip,Option.bind_eq_some_iff] at result
  obtain ⟨e,good,eq⟩ := result
  refine ⟨e,good,?_⟩
  cases h : step s e with
  | none => simp [h,wire] at eq
  | some u =>
    have same : wire u = wire t := by simpa [h] using eq
    rw [←roundtrip u,same,roundtrip]

#print axioms phaseRound
#print axioms cellRound
#print axioms roundtrip
#print axioms tags
#print axioms accepts
#print axioms faithful
end Wvn.LandingArgs
