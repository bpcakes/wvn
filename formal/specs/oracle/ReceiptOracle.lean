import ReceiptRule
import EvidenceOracle

/- One candidate decision over canonical, indexed records. Caller inputs
   are the prior and live Repository snapshots, the authenticated slot,
   policy, and external hash, verification and codec observations. -/
namespace Wvn.ReceiptOracle
open OracleArgs OracleCbor
open ReceiptRule
open LookupOracle (target sample sourcePack codec consistent)
open EvidenceOracle (text useRecord SignatureUse)
open SignatureBinding (Verify)
open EvidenceClosure (Reader)
open ReceiptCut (Entry)

def table (uses : List SignatureUse) : Verify :=
  fun i pk ctx msg sig => uses.any (fun u => EvidenceOracle.verify u i pk ctx msg sig)

def identity : Value → Option Identity
  | .array [r,c,d,p,.nat a] => return ⟨← text r,← text c,← target d,← text p,a⟩
  | _ => none

def grant : Value → Option Enrollment
  | .array [r,n,d,p,.nat a] => return ⟨← text r,← text n,← target d,← text p,a⟩
  | _ => none

def snapshot : Value → Option Snapshot
  | .array [.nat t,c,d,b,k,.nat u,.nat v,live,q] =>
    return ⟨t,← target c,← target d,← target b,← target k,u,v,← vector grant live,← vector identity q⟩
  | _ => none

def policy : Value → Option Policy
  | .array [key,.bytes spec,variants,envs,tests,age] =>
    return ⟨← identity key,spec,← vector text variants,← vector target envs,
      ← optional nat tests,← optional nat age⟩
  | _ => none

def entry : Value → Option Entry
  | .array [.bytes raw,key,prior,extra,.nat ep,.nat now] => do
    let src := ReceiptCut.Sources.mk (← vector sourcePack prior) (← vector bytes extra)
    return ⟨raw,← EvidenceOracle.resolve key,src,ep,now⟩
  | _ => none

def no : Value := .array [.flag false,.flag false]

def result (r : Reader) (v : Verify) (p : Policy) (s : Snapshot) (env : ByteArray) (e : Entry) :=
  match ReceiptCut.checked r v e with
  | none => no
  | some (item,c) =>
    .array [.flag true,.flag (decide (e.recorded ≤ s.now ∧ s.now < LogBounds.M) &&
       permits r p s env item c)]

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 242,[cfg,snap,.bytes env,event,live,removed,observations,decode,.bytes gear,uses] => do
    guard (gear.size = 2048)
    let e ← entry event
    let p ← policy cfg
    let s ← snapshot snap
    let obs ← vector MixedOracle.observation observations
    let samples ← vector sample decode
    let signatures ← vector useRecord uses
    let tombstones ← vector target removed
    let inputs ← vector sourcePack live
    let hash := MixedOracle.primitive obs
    if !(MixedOracle.coherent obs && consistent samples) then return no
    let some item := ReceiptBytes.slot e.raw | return no
    let some ps := PackLookup.catalog hash item.repo inputs | return no
    if !(decide (ps.map CatalogFrame.Pack.key).Nodup) then return no
    let r : Reader := ⟨hash,codec samples,FastCDC.table gear,ps,tombstones⟩
    return result r (table signatures) p s env e
  | _,_ => none

variable {v : Verify}

theorem correct :
    result r v p s env e = .array [.flag true,.flag true] ↔ reuse r v p s env e = true := by
  cases h : ReceiptCut.checked r v e <;> simp [result,h,no,reuse]

theorem liveRow (ok : result r v p s env e = .array [.flag true,.flag true]) :
    ∃ item c spec, ReceiptCut.checked r v e = some (item,c) ∧ configured r.hash p = some spec ∧
        Eligible r p s spec env item c := (sameRow.mp (correct.mp ok)).2

theorem primitive (ok : table observations i pk ctx msg sig = true) :
    ∃ u ∈ observations, u.accepted = true ∧ u.alg = i ∧ u.publicKey = pk ∧
      u.context = ctx ∧ u.message = msg ∧ u.signature = sig := by
  simpa only [table,List.any_eq_true,EvidenceOracle.verify,Bool.and_eq_true,decide_eq_true_eq] using ok

#print axioms correct
#print axioms liveRow
#print axioms primitive

end Wvn.ReceiptOracle
