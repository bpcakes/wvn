import ReceiptOracle
import QueueEvidence

/- PS-MUT-QUE-01. Verify exactly the evidence submitted for a check
   eviction. The caller supplies the live merged QueueTarget, active
   CheckSatisfied veto, post-Pass period floor and eligible Runner set.
   Each historical slot is checked at its own catalog cut. -/
namespace Wvn.QueueOracle
open OracleArgs OracleCbor
open WireCbor (Data)
open QueueEvidence
open EvidenceClosure (Reader)
open SignatureBinding (Verify)
open ReceiptRule (Enrollment)
open SequenceWire (Digest)

structure Report where
  ordinal : Nat
  signer : Enrollment
  entry : ReceiptCut.Entry

def report : Value → Option Report
  | .array [.nat i,g,e] => return ⟨i,← ReceiptOracle.grant g,← ReceiptOracle.entry e⟩
  | _ => none

def reason (k : Key) (ids : List Digest) : Data → Bool
  | .array [.text repo,.nat 16,.array
      (.array [.nat 2,.array [.text branch,.text change,.nat q,
        .array [.nat 1,.array [.text name,spec,scope,base,.array settlements]]]] :: _)] =>
    decide (repo = k.repo ∧ branch = k.branch ∧ change = k.change ∧ q = k.admission ∧
      name = k.checkId ∧ Digest.read spec = some k.spec ∧ Digest.read scope = some k.scope ∧
      SequenceWire.readDigest base = some k.base ∧ settlements.mapM Digest.read = some ids)
  | _ => false

def evict (k : Key) (ids : List Digest) (raw : ByteArray) :=
  (RecordCbor.decode raw).any fun e =>
    decide (LogSchemas.inspect e = some 16) && reason k ids e

structure Period where
  live : Target
  first : Nat
  decision : Nat
  retries : Nat
  veto : Bool
  runners : List Enrollment
  bytes : ByteArray

def period : Value → Option Period
  | .array [.bytes live,.nat lo,.nat hi,.nat n,.flag veto,rs,.bytes e] =>
    return ⟨← target live,lo,hi,n,veto,← vector ReceiptOracle.grant rs,e⟩
  | _ => none

def eligible (p : Period) (x : Report) :=
  decide (x.signer ∈ p.runners ∧ p.first ≤ x.ordinal ∧ x.ordinal < p.decision ∧
      p.decision < LogBounds.M-2)

def accepts (r : Reader) (v : Verify) (p : Period) (xs : List Report) :=
  decide (xs.length ≤ 9) && xs.all (eligible p) &&
    (xs.mapM (fun x => admission r v x.signer x.entry)).any fun ws =>
      ready p.live p.retries p.veto ws &&
        evict p.live.key (ws.map Witness.settlement) p.bytes

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 243,[state,events,packs,removed,inputs,samples,sigs] => do
    let p ← period state
    let rows ← vector report events
    let obs ← vector MixedOracle.observation inputs
    let ds ← vector LookupOracle.sample samples
    let uses ← vector EvidenceOracle.useRecord sigs
    let src ← vector LookupOracle.sourcePack packs
    let tombstones ← vector LookupOracle.target removed
    let hash := MixedOracle.primitive obs
    if !(MixedOracle.coherent obs && LookupOracle.consistent ds) then return .flag false
    let some ps := PackLookup.catalog hash p.live.key.repo src | return .flag false
    if !decide (ps.map CatalogFrame.Pack.key).Nodup then return .flag false
    -- Failed outcomes have no InternalBlob artifact list.
    let r : Reader := ⟨hash,LookupOracle.codec ds,fun _ => 0,ps,tombstones⟩
    return .flag (accepts r (ReceiptOracle.table uses) p rows)
  | _,_ => none

variable {v : Verify}

theorem onePeriod (ok : accepts r v p xs = true) :
    p.veto = false ∧ xs.length ≤ 9 ∧
    ∃ ws : List Witness, ws.length = p.retries+1 ∧ (ws.map Witness.settlement).Nodup ∧
      (ws.map (fun x => x.target.attempt)).Nodup ∧
      evict p.live.key (ws.map Witness.settlement) p.bytes = true ∧
      ∀ w ∈ ws, w.target.key = p.live.key ∧ ∃ x ∈ xs, eligible p x = true ∧
        admission r v x.signer x.entry = some w := by
  simp only [accepts,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨size,active⟩,ws,checkedRows,left,right⟩ := ok
  obtain ⟨veto,_,_,count,distinct,diff,all⟩ := allSame left
  refine ⟨veto,size,ws,count,distinct,diff,right,?_⟩
  intro w m
  obtain ⟨x,hit,proof⟩ := EvidenceClosure.allOutputs checkedRows m
  exact ⟨all w m,x,hit,active x hit,proof⟩

theorem vetoed (p : Period) : accepts r v {p with veto := true} xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.false_ne_true (onePeriod ok).1.symm

theorem earlier (h : eligible p x = true) :
    x.signer ∈ p.runners ∧ p.first ≤ x.ordinal ∧ x.ordinal < p.decision ∧
      p.decision < LogBounds.M-2 := of_decide_eq_true h

theorem committed (h : evict k ids raw = true) :
    ∃ e, RecordCbor.decode raw = some e ∧ LogSchemas.inspect e = some 16 ∧ reason k ids e = true := by
  simpa only [evict,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using h

#print axioms onePeriod
#print axioms vetoed
#print axioms earlier
#print axioms committed

end Wvn.QueueOracle
