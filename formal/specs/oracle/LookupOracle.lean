import FileRead
import MixedOracle

/- Repository-local lookup with explicit hash and single-frame codec
   observations. An absent observation never means successful decoding. -/
namespace Wvn.LookupOracle
open OracleArgs OracleCbor
open SequenceWire (Digest)
open MixedOracle (Observation primitive observation coherent)
open CatalogFrame (Source)
open PackLookup (Codec)

structure Sample where
  dictionary : Option ByteArray
  payload : ByteArray
  limit : Nat
  used : Nat
  plain : ByteArray

def sample : Value → Option Sample
  | .array [dict,.bytes data,.nat n,.nat count,.bytes plain] => do
    return ⟨← optional bytes dict,data,n,count,plain⟩
  | _ => none

def codec (rows : List Sample) : Codec := fun dict payload limit =>
  (rows.find? fun row => decide (row.dictionary = dict ∧ row.payload = payload ∧
    row.limit = limit)).map fun row => (row.used,row.plain)

def consistent (rows : List Sample) :=
  rows.all fun row => decide (codec rows row.dictionary row.payload row.limit = some (row.used,row.plain))

def sourcePack : Value → Option Source
  | .array [.bytes metadata,.bytes data] => do return ⟨← RecordCbor.decode metadata,data⟩
  | _ => none

def target : Value → Option Digest
  | .array [.nat alg,.bytes bs] => some ⟨alg,bs⟩
  | _ => none

def width (x : ByteArray) : Value := .nat x.size

def result (input : Value) (test : List Source → Option ByteArray) : Value :=
  ((vector sourcePack input).bind test |>.map width).getD .null

def run (r : String) (rows : List Observation) (samples : List Sample)
    (test : EntryMerkle.Hash → Codec → PackLookup.Cut → Option ByteArray) (inputs : List Source) := do
  guard (coherent rows ∧ consistent samples)
  let hash := primitive rows
  let ps ← PackLookup.catalog hash r inputs
  test hash (codec samples) ps

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 235,[.bytes repo,ps,hashes,decodes,member,.nat k] => do
    let d ← target member
    let check := run (← WireCbor.utf8 repo) (← vector MixedOracle.observation hashes) (← vector sample decodes)
      (fun hash decode cut => PackLookup.member hash decode cut d k)
    return result ps check
  | 236,[.bytes repo,ps,hashes,decodes,blob,representation,.nat size,.bytes gear] => do
    guard (gear.size = 2048)
    let key ← target blob
    let rep ← target representation
    let check := run (← WireCbor.utf8 repo) (← vector MixedOracle.observation hashes) (← vector sample decodes)
      (fun hash decode cut => FileRead.read hash decode (FastCDC.table gear) cut key rep size)
    return result ps check
  | _,_ => none

theorem decoded (ok : codec rows dict msg n = some (used,plain)) :
    ∃ row ∈ rows, row.dictionary = dict ∧ row.payload = msg ∧ row.limit = n ∧
      row.used = used ∧ row.plain = plain := by
  simp only [codec,Option.map_eq_some_iff,Prod.mk.injEq] at ok
  obtain ⟨row,p,amount,data⟩ := ok
  have same := List.find?_some p
  simp only [decide_eq_true_eq] at same
  obtain ⟨d,m,t⟩ := same
  exact ⟨row,List.mem_of_find?_eq_some p,d,m,t,amount,data⟩

theorem justified {bytes : ByteArray} (ok : run repo observations calls f inputs = some bytes) :
    coherent observations = true ∧ consistent calls = true ∧
      ∃ ps, PackLookup.catalog (primitive observations) repo inputs = some ps ∧
        f (primitive observations) (codec calls) ps = some bytes := by
  simp [run,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem exactLength {check : List Source → Option ByteArray} (prepared : vector sourcePack ps = some inputs)
    (hit : check inputs = some data) : result ps check = .nat data.size := by
  simp [result,prepared,hit,width]

#print axioms decoded
#print axioms justified
#print axioms exactLength

end Wvn.LookupOracle
