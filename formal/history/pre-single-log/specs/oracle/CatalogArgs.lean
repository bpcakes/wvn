import CatalogTree
import OracleArgs
/- Differential probes for a selected inventory. The optional dictionary,
   complete compressed bytes and complete returned bytes are explicit.
   A missing digest or codec observation fails the selected read. -/
namespace Wvn.CatalogArgs
open OracleCbor OracleArgs

abbrev Observation := (Option ByteArray × ByteArray) × PayloadWire.Decoded

def observation : Value → Option Observation
  | .array [dict,.bytes src,out,.nat window,.nat size,.nat consumed,.nat frames] => do
    return ((← optional bytes dict,src),⟨← octets out,window,size,consumed,frames⟩)
  | _ => none

def inflate (xs : List Observation) : MemberDecode.Inflate :=
  fun key raw => (xs.find? fun p => decide (p.1 = (key,raw))).map Prod.snd

theorem requested {key : Option ByteArray} (ok : inflate xs key raw = some result) :
    ((key,raw),result) ∈ xs := by
  obtain ⟨⟨p,b⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have yes := List.find?_some h
  simp at yes
  subst p
  exact List.mem_of_find?_eq_some h

def query (v : MemberDecode.View) (g : FastCDC.Gear) (repo : String) : Value → Option Value
  | .array [.nat 0,.bytes b,.bytes r,.flag c,.nat n] => do
    let x ← CatalogClosure.file v g ⟨b,r,c,n⟩
    return .array [.nat x.size,.bytes (v.digest x)]
  | .array [.nat 1,.nat kind,.bytes id] => do
    let x ← MemberDecode.get v kind id
    return .array [.nat x.size,.bytes (v.digest (MemberDecode.identify kind x))]
  | .array [.nat 2,.bytes root] => do
    let tree ← CatalogTree.read v g root
    return .array [.nat tree.rows.length,.bytes tree.node.id]
  | .array [.nat 3,.bytes rev,.bytes root] => do
    let tree ← CatalogTree.revision v g repo rev root
    return .array [.nat tree.rows.length,.bytes tree.node.id]
  | _ => none

def answer (d : RawInventory.Hash) (repo : String) (store : List RawInventory.Pack)
    (raw : ByteArray) (xs : List Observation) (literal : Bool) (table : ByteArray)
    (queries : List Value) : Option Value := do
  let .array ps ← ProtocolCbor.read raw | none
  guard (table.size = 2048 ∧ (xs.map Prod.fst).Nodup ∧ queries.length ≤ 64)
  let v ← MemberDecode.inventory d repo store ps (inflate xs) literal
  return .array (queries.map fun q => (query v (FastCDC.table table) repo q).getD .null)

theorem opened (yes : answer d repo store raw xs literal table inputs = some x) :
    ∃ ps v, ProtocolCbor.Canonical raw (.array ps) ∧
      MemberDecode.inventory d repo store ps (inflate xs) literal = some v ∧
      table.size = 2048 ∧ (xs.map Prod.fst).Nodup := by
  simp [answer,Option.bind_eq_some_iff] at yes
  obtain ⟨_,doc,more⟩ := yes
  split at more
  · simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨⟨size,distinct,_⟩,v,h,_⟩ := more
    exact ⟨_,v,ProtocolCbor.exact.mp doc,h,size,distinct⟩
  · contradiction

-- Shared Pack ranges let a raw 256 KiB boundary case fit the
-- existing oracle frame without submitting the same data four times.
-- Both lengths are checked before copying. The digest interface is
-- still keyed by the exact preimage.
def segment (store : List RawInventory.Pack) (remaining : Nat) : Value → Option ByteArray
  | .bytes bs => if bs.size ≤ remaining then some bs else none
  | .array [.nat i,.nat start,.nat len] => do
    let p ← store[i]?
    guard (start ≤ p.raw.size ∧ len ≤ p.raw.size-start ∧ len ≤ remaining)
    return ⟨p.raw.data.extract start (start+len)⟩
  | _ => none

theorem limits (ok : segment store n (.array [.nat i,.nat start,.nat size]) = some b) :
    ∃ p, store[i]? = some p ∧ start+size ≤ p.raw.size ∧ size ≤ n ∧
      b = ⟨p.raw.data.extract start (start+size)⟩ ∧ b.size = size := by
  simp [segment,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,h,⟨a,c,l⟩,rfl⟩ := ok
  exact ⟨p,h,by omega,l,rfl,by simp [ByteArray.size]; change start ≤ p.raw.data.size at a; change size ≤ p.raw.data.size - start at c; omega⟩

def join (store : List RawInventory.Pack) : Nat → List Value → Option ByteArray
  | _,[] => some ByteArray.empty
  | remaining,x::xs => do
    let head ← segment store remaining x
    let tail ← join store (remaining-head.size) xs
    return head ++ tail

def commitments (store : List RawInventory.Pack) (pairs : List Value) : Option Value := do
  guard (pairs.length ≤ 16)
  let rows ← pairs.mapM fun pair => do
    let .array [.array parts,digest] := pair | none
    guard (parts.length ≤ 8)
    return Value.array [.bytes (← join store OracleCbor.maxFrame parts),digest]
  return .array rows

#print axioms requested
#print axioms opened
#print axioms limits
end Wvn.CatalogArgs
