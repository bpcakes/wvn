import TrainInputs
import LogOracle

namespace Wvn.TrainOracle
open OracleCbor OracleArgs TrainInputs

def natList (xs : List Nat) := Value.array (xs.map .nat)
def verdict : Option (Regression.ReleaseCheckRegressed × Option Nat) → Value
  | none => .null
  | some (.exactRevision i,r) => .array [.nat i,.nat i,LogOracle.optionNat r]
  | some (.ambiguousCulpritRange lo hi,r) => .array [.nat lo,.nat hi,LogOracle.optionNat r]

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 220,[.nat kind,.flag strict,.flag dupSafe,jobs] => do
    guard (kind ≤ 3)
    let history ← vector event jobs
    let final := LogReplay.replay AttemptChain.step AttemptChain.initial history
    return .array [.flag (AttemptChain.dispatchNeeded kind strict dupSafe),
      (final.map fun x => natList x.started.reverse).getD .null]
  | 221,[request,records,.nat retries,.flag pass] => do
    let current ← target request
    let fail ← vector failure records
    let initial : QueuePeriod.Period := ⟨current,[]⟩
    let endState := fail.foldl (fun s r => QueuePeriod.record s r pass) initial
    return .array [natList (QueuePeriod.identifiers endState.failures).reverse,
      .flag (QueuePeriod.ready endState retries pass)]
  | 222,[tips,wins,keys] => do
    let before ← vector tip tips
    let targets ← vector window wins
    let indices ← vector pair keys
    guard ((before.map Prod.fst).Nodup)
    let some after := BranchCommit.commit (fun k => before.lookup k) targets | return .null
    return .array (indices.map (fun k => LogOracle.optionNat (after k)))
  | 223,[xs,tips,.nat maxBatch,policy] => do
    let h : SearchDecision.History := ⟨← vector (optional flag) xs,← numbers tips,maxBatch⟩
    return verdict (PolicyBisect.run ⟨h,← numbers policy⟩)
  | 224,[pol,snap,active,tomb,.nat a,.nat b,items] => do
    return .flag (IndexedCheck.decideRows (← check pol) (← context snap)
      (← vector row active) (← numbers tomb) a b (← vector evidence items))
  | 225,[active,erased,targets,retired,added] => do
    return .flag (RedactionClosure.acceptable (← vector row active) (← numbers erased)
      ⟨← numbers targets,← numbers retired,← vector row added⟩)
  | 226,[.nat build,checks,.flag verified,ids,passed,failed] => do
    let required ← numbers checks
    let good ← vector pair passed
    let bad ← vector pair failed
    let b : ReleaseEvidence.Bundle := ⟨0,0,build,0,[],required,[]⟩
    let d : ReleaseHistory.Decision := ⟨verified,← numbers ids⟩
    return .flag (ReleaseHistory.valid b d (fun c e pass =>
      decide ((c,e) ∈ (if pass then good else bad))))
  | _,_ => none

theorem badVerdict : verdict none = .null := rfl
theorem noAutomatic :
    verdict (some (.ambiguousCulpritRange a b,none)) = .array [.nat a,.nat b,.null] := rfl

#print axioms badVerdict
#print axioms noAutomatic

end Wvn.TrainOracle
