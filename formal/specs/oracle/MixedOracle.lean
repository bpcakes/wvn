import SequenceBridge
import OracleArgs
/- PS-WIRE-JF-01 and PS-PROJ-07. Opcode 234 exercises the mixed-frame
   sequence projection. Hash results come from a finite external table
   keyed by algorithm and the *full* Lean-produced message. -/
namespace Wvn.MixedOracle
open OracleArgs OracleCbor
open SequenceBridge

abbrev Observation := Nat × ByteArray × ByteArray

def seed : Value → Option (String × ByteArray)
  | .array [.bytes name,.bytes bytes] => do return (← WireCbor.utf8 name,bytes)
  | _ => none

def input : Value → Option CheckedFrame.Source
  | .array [.nat alg,.bytes raw,rows] => do return ⟨alg,raw,← vector seed rows⟩
  | _ => none

def observation : Value → Option Observation
  | .array [.nat alg,.bytes preimage,.bytes digest] => some (alg,preimage,digest)
  | _ => none

def primitive (rows : List Observation) (alg : Nat) (msg : ByteArray) :=
  (rows.find? fun row => decide (row.1 = alg ∧ row.2.1 = msg)).map fun row => row.2.2

def coherent (rows : List Observation) :=
  rows.all fun row => decide (primitive rows row.1 row.2.1 = some row.2.2)

def out (k : SequenceFold.Counter) (r : Result) : Value :=
  .array [.nat r.cursor.len,.nat r.cursor.epoch,.nat r.cursor.clock,
    .nat (r.view.seq k),.nat r.view.effects.length,
    .array (((ledger r).filterMap (SequenceOrder.pick k)).map .nat)]

def decideHistory (k : SequenceFold.Counter) (anchor : SequenceWire.Digest)
    (log : List CheckedFrame.Source) (rows : List Observation) : Value :=
  if coherent rows then ((run (primitive rows) anchor log).map (out k)).getD .null else .null

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 234,[.bytes repo,.bytes name,.array [.nat alg,.bytes id],frames,samples] => do
    let k := (← WireCbor.utf8 repo,← WireCbor.utf8 name)
    return decideHistory k ⟨alg,id⟩ (← vector input frames) (← vector observation samples)
  | _,_ => none

theorem consistent (ok : coherent rows = true) (one : (a,m,x) ∈ rows) (two : (a,m,y) ∈ rows) :
    x = y := by
  simp only [coherent,List.all_eq_true,decide_eq_true_eq] at ok
  exact Option.some.inj ((ok _ one).symm.trans (ok _ two))

theorem exactInput (h : primitive rows a msg = some d) : (a,msg,d) ∈ rows := by
  simp only [primitive,Option.map_eq_some_iff] at h
  obtain ⟨⟨alg,body,res⟩,p,rfl⟩ := h
  have item := List.mem_of_find?_eq_some p
  have same := List.find?_some p
  simp only [decide_eq_true_eq] at same
  obtain ⟨rfl,rfl⟩ := same
  exact item

theorem answer (ok : SequenceBridge.run (primitive rows) anchor log = some r)
    (good : coherent rows = true) (k : SequenceFold.Counter) :
    decideHistory k anchor log rows = .array
      [.nat log.length,.nat r.cursor.epoch,.nat r.cursor.clock,.nat (r.view.seq k),
        .nat r.view.effects.length,.array ((List.range' 1 (r.view.seq k)).map .nat)] := by
  simp [decideHistory,good,ok,out,cursorAtEnd ok,(historyExact ok k).1]

theorem bad (fail : SequenceBridge.run (primitive rows) anchor log = none) :
    decideHistory k anchor log rows = .null := by
  simp [decideHistory,fail]

#print axioms consistent
#print axioms exactInput
#print axioms answer
#print axioms bad

end Wvn.MixedOracle
