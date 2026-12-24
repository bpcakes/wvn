import KernelEvent
import ScopeColumns
import ScopePaging
import OracleArgs
/- PS-PROJ-00 and PS-WIRE-CHK-02. Transport byte strings for text
   keep the small outer oracle codec independent of the embedded profile. -/
namespace Wvn.DecisionOracle
open OracleArgs OracleCbor

def query : Value → Option KernelEvent.Query
  | .array [.nat alg,.bytes state,.bytes id] => some (alg,state,id)
  | _ => none

def text (x : Value) : Option String := do WireCbor.utf8 (← bytes x)

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 216,[.bytes raw,known] => do
    return .flag (KernelEvent.inspect (← vector query known) raw)
  | 217,[.nat i,.nat a,.nat j,.nat b] =>
    let before : KernelEvent.Stamp := ⟨i,a⟩
    let after : KernelEvent.Stamp := ⟨j,b⟩
    some (.flag (KernelEvent.legal before && KernelEvent.legal after && KernelEvent.follows before after))
  | 218,[.flag whole,rules,path] => do
    return .flag (ScopeColumns.includePath whole (← vector text rules) (← vector text path))
  | 219,[.nat f,.nat d] =>
    some (.array [.flag (ScopePaging.enough f d),.nat (ScopePaging.pageCount f d)])
  | _,_ => none

theorem pageCount :
    compute 219 [.nat 4194304,.nat 8388607] = some (.array [.flag false,.nat 128]) := by
  rw [compute,show ScopePaging.enough 4194304 8388607 = false by decide,
    show ScopePaging.pageCount 4194304 8388607 = 128 by decide]

theorem event (ok : vector query xs = some points) :
    compute 216 [.bytes eventBytes,xs] = some (.flag (KernelEvent.inspect points eventBytes)) := by
  simp [compute,ok]

#print axioms pageCount
#print axioms event

end Wvn.DecisionOracle
