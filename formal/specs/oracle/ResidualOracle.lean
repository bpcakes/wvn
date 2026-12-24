import ReceiptOracle
import ResidualPlan
/- Two cuts are exposed separately. The diff probe consumes flat,
   prevalidated Trees and parser observations. The signed-output probe
   reads the policy, claim and job origin from the Pack catalog. -/
namespace Wvn.ResidualOracle
open OracleArgs OracleCbor
open ResidualPlan (Generator Plan Workspace Lock)

def path : Value → Option RepositoryAccess.Path
  | .bytes s => RepoPath.normalized s
  | _ => none

def artifact : Value → Option ReceiptBytes.Artifact
  | .bytes raw => do
    let x ← RecordCbor.decode raw
    guard (CoreTree.entry x)
    ResidualFiles.plain x
  | _ => none

def manifest : Value → Option Workspace
  | .array [.bytes node,name,file] => return ⟨node,← path name,← artifact file⟩
  | _ => none

def lock : Value → Option Lock
  | .array [name,a,b,nodes,graphs] =>
    return ⟨← path name,← artifact a,← artifact b,← vector manifest nodes,← vector bytes graphs⟩
  | _ => none

def named : Value → Option (String × ReceiptBytes.Artifact)
  | .array [p,a] => return (ScopeMaterial.path (← path p),← artifact a)
  | _ => none

def generator : Value → Option Generator
  | .array [.bytes raw,outputs,locks,.flag isolated,metadata] => do
    let spec ← RecordCbor.decode raw
    guard (CompanionRecords.regenerator spec)
    return ⟨← RegeneratedCut.parse spec,← vector named outputs,← vector lock locks,
      isolated,← vector path metadata⟩
  | _ => none

def plan : Value → Option Plan
  | .array [.flag enabled,prose,blocked,irreversible,jobs] =>
    return ⟨enabled,← vector path prose,← vector path blocked,← vector path irreversible,← vector generator jobs⟩
  | _ => none

def check (before after : ByteArray) (settings : Value) : Bool :=
  let tree := fun x => (RecordCbor.decode x).bind BonsaiProjection.flatten
  (plan settings).any fun s => (tree before).any fun old => (tree after).any fun new =>
    ResidualPlan.accepts s ⟨old,new⟩

theorem reviewed (yes : check before after settings = true) :
    ∃ plan' xs ys, plan settings = some plan' ∧
      (RecordCbor.decode before).bind BonsaiProjection.flatten = some xs ∧
      (RecordCbor.decode after).bind BonsaiProjection.flatten = some ys ∧
      ResidualPlan.accepts plan' ⟨xs,ys⟩ = true := by
  simp only [check,Option.any_eq_true] at yes
  obtain ⟨s,a,old,b,new,c,h⟩ := yes
  exact ⟨s,old,new,a,b,c,h⟩

#print axioms reviewed

end Wvn.ResidualOracle
