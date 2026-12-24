import PackBytes
import RecordCbor

/- PS-WIRE-PACK-01 and PS-WIRE-PACK-02. The content ID width is
   independent of the 32-byte Pack checksum. Arithmetic is evaluated only
   after the selected bounds have been checked. -/
namespace Wvn.CorePack
open PackBytes (Bytes Octet split splitExact putLE readLE magic)
open RecordCbor (hashWidth)

structure Footer where
  category : Nat
  alg : Nat
  count : Nat
  offset : Nat
  index : Nat
  checksum : Bytes
  deriving DecidableEq

def widths : List Nat := [8,1,1,1,1,4,8,8,32]

def fields (f : Footer) : List Bytes :=
  [magic,putLE 1 f.category,[1],putLE 1 f.alg,[0],putLE 4 f.count,
   putLE 8 f.offset,putLE 8 f.index,f.checksum]

def valid (f : Footer) (size : Nat) :=
  decide (1 ≤ f.category ∧ f.category ≤ 2 ∧ 1 ≤ f.alg ∧ f.alg ≤ 3 ∧
    1 ≤ f.count ∧ f.count ≤ 262144 ∧ f.checksum.length = 32 ∧
    size ≥ 64 ∧ f.offset ≤ size-64 ∧ f.offset ≤ 134217728 ∧
    size-64-f.offset = f.index ∧ f.index = 1024 + (hashWidth f.alg + 17)*f.count)

def candidate : List Bytes → Option Footer
  | [_,k,_,a,_,n,off,len,sum] =>
    some ⟨readLE k,readLE a,readLE n,readLE off,readLE len,sum⟩
  | _ => none

def parse (raw : Bytes) (size : Nat) : Option Footer := do
  let parts ← split widths raw
  let f ← candidate parts
  guard (valid f size = true ∧ fields f = parts)
  return f

theorem widthsBound (f : Footer) (ok : valid f size = true) :
    hashWidth f.alg = 32 ∨ hashWidth f.alg = 48 ∨ hashWidth f.alg = 64 := by
  simp only [valid,decide_eq_true_eq] at ok
  unfold hashWidth
  (repeat' split) <;> omega

theorem total (ok : valid f size = true) :
    size = f.offset + f.index + 64 ∧ 1024 < f.index ∧
    f.index ≤ 21234688 ∧ size ≤ 155452480 := by
  have widths := widthsBound f ok
  simp only [valid,decide_eq_true_eq] at ok
  rcases widths with e|e|e <;> rw [e] at ok <;> omega

theorem candidateRoundtrip (ok : valid f size = true) : candidate (fields f) = some f := by
  have bound := total ok
  simp only [valid,decide_eq_true_eq] at ok
  simp only [candidate,fields]
  rw [PackBytes.roundTrip (show f.category < 256^1 by omega),
      PackBytes.roundTrip (show f.alg < 256^1 by omega),
      PackBytes.roundTrip (show f.count < 256^4 by omega),
      PackBytes.roundTrip (show f.offset < 256^8 by omega),
      PackBytes.roundTrip (show f.index < 256^8 by omega)]

theorem widthsExact (ok : valid f size = true) : (fields f).map List.length = widths := by
  have shape := (of_decide_eq_true ok).2.2.2.2.2.2.1
  simp [fields,widths,magic,PackBytes.putLength,shape]

theorem parseIff : parse raw size = some f ↔ valid f size = true ∧ (fields f).flatten = raw := by
  constructor
  · intro h
    simp [parse,guard,bind,pure,failure,Option.bind_eq_some_iff] at h
    obtain ⟨parts,read,_,v,rfl⟩ := h
    exact ⟨v,((splitExact _ _ _).mp read).2⟩
  · rintro ⟨v,rfl⟩
    have read := (splitExact widths _ (fields f)).mpr ⟨widthsExact v,rfl⟩
    simp [parse,guard,read,v,candidateRoundtrip v]

theorem sixtyFour (ok : parse raw size = some f) : raw.length = 64 := by
  obtain ⟨v,rfl⟩ := parseIff.mp ok
  rw [List.length_flatten,widthsExact v]; rfl

theorem versionByte (ok : parse raw size = some f) :
    raw[9]? = some 1 ∧ raw[10]? = some ⟨f.alg%256,Nat.mod_lt _ (by decide)⟩ ∧ raw[11]? = some 0 := by
  obtain ⟨_,rfl⟩ := parseIff.mp ok
  exact ⟨rfl,rfl,rfl⟩

def member (pack tag : Nat) :=
  match pack with
  | 1 => [1,2,6,7,8,9,10,11,12,13,14,15,16].contains tag
  | 2 => [3,4,5].contains tag
  | _ => false

theorem partition : member 1 k = true ∨ member 2 k = true ↔ 1 ≤ k ∧ k ≤ 16 := by
  simp [member]
  omega

theorem uniquePack (tree : member 1 k = true) : member 2 k = false := by
  simp [member] at *
  omega

structure Row where
  offset : Nat
  compressed : Nat
  plain : Nat
  kind : Nat
  deriving DecidableEq, Repr

def rowFields (r : Row) : List Bytes :=
  [putLE 8 r.offset,putLE 4 r.compressed,putLE 4 r.plain,putLE 1 r.kind]

def cap : Nat → Nat
  | 1 | 6 => 52428800
  | 14 | 15 => 33554432
  | 16 => 25165824
  | 3 => 262144
  | 5 => 65536
  | 2 | 4 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => 4194304
  | _ => 0

def rowAt (f : Footer) (r : Row) :=
  member f.category r.kind && decide (
    3 ≤ r.compressed ∧ r.offset ≤ f.offset ∧ r.compressed ≤ f.offset-r.offset ∧
    (r.plain < 2^32 ∧ r.plain ≤ cap r.kind) ∧ (r.kind = 3 → r.plain ≤ 262144) ∧
    (r.kind = 4 → 1 ≤ r.plain ∧ r.plain ≤ 4194304) ∧ (r.kind = 5 → r.plain ≤ 65536))

theorem rowRead (h : rowAt f r = true) :
    3 ≤ r.compressed ∧ r.offset+r.compressed ≤ f.offset ∧ r.plain < 2^32 := by
  simp only [rowAt,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

theorem allocation (h : rowAt f r = true) :
    r.plain ≤ cap r.kind ∧ r.plain ≤ 52428800 := by
  simp only [rowAt,Bool.and_eq_true,decide_eq_true_eq] at h
  have limit : r.plain ≤ cap r.kind := by omega
  refine ⟨limit,?_⟩
  unfold cap at limit
  split at limit <;> omega

theorem rowSize (r : Row) : (rowFields r).flatten.length = 17 := by
  simp [rowFields,PackBytes.putLength]

theorem upperLimit : valid ⟨1,3,262144,134217728,21234688,List.replicate 32 0⟩ 155452480 = true := by decide

#print axioms widthsBound
#print axioms total
#print axioms candidateRoundtrip
#print axioms widthsExact
#print axioms parseIff
#print axioms sixtyFour
#print axioms versionByte
#print axioms partition
#print axioms uniquePack
#print axioms rowRead
#print axioms allocation
#print axioms rowSize
#print axioms upperLimit

end Wvn.CorePack
