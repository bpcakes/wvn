import CoreCuts
import SequenceWire

/- PS-WIRE-PACK-03. Member identifiers retain their own hash family.
   Authentication is supplied by the primitive interface. Chunks repeat
   when a file contains repeated byte ranges. -/
namespace Wvn.CoreManifest
open SequenceWire (Digest)
open WireCbor (Data)
open CoreCuts

structure Piece where
  key : Digest
  size : Nat
  deriving DecidableEq

structure Manifest where
  whole : Digest
  total : Nat
  pieces : List Piece
  deriving DecidableEq

def part : Data → Option Piece
  | .array [d,.nat n] => do return ⟨← Digest.read d,n⟩
  | _ => none

def fields : Data → Option Manifest
  | .array [.nat 1,w,.nat n,.array xs] => do return ⟨← Digest.read w,n,← xs.mapM part⟩
  | _ => none

def Piece.wire (c : Piece) := Data.array [c.key.wire,.nat c.size]
def Manifest.wire (m : Manifest) := Data.array [.nat 1,m.whole.wire,.nat m.total,
    .array (m.pieces.map Piece.wire)]

-- A maximum-width manifest has 16,384 entries. Avoid a right fold
-- over their sizes in the interpreted service.
def totalBytes (xs : List Piece) :=
  xs.foldl (fun n p => n + p.size) 0

theorem accumulator (xs : List Piece) (n : Nat) :
    xs.foldl (fun k p => k + p.size) n = n + (xs.map Piece.size).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons p tail ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem total (xs : List Piece) : totalBytes xs = (xs.map Piece.size).sum := by
  simp only [totalBytes,accumulator,Nat.zero_add]

def valid (m : Manifest) :=
  RecordCbor.digest m.whole.wire &&
    decide (262145 ≤ m.total ∧ m.total < LogBounds.M ∧
      1 ≤ m.pieces.length ∧ m.pieces.length ≤ 16384 ∧
      totalBytes m.pieces = m.total) &&
    m.pieces.all (fun c => RecordCbor.digest c.key.wire &&
      decide (1 ≤ c.size ∧ c.size ≤ 4194304)) &&
    m.pieces.dropLast.all (fun c => decide (262144 ≤ c.size))

def parse (raw : ByteArray) : Option Manifest := do
  let m ← fields (← RecordCbor.decode raw)
  guard (valid m)
  return m

theorem pieces (xs : List Piece) : (xs.map Piece.wire).mapM part = some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.mapM_cons,Piece.wire,part,SequenceWire.readKey,ih]

theorem roundTrip (m : Manifest) : fields m.wire = some m := by
  simp only [Manifest.wire,fields,pieces,SequenceWire.readKey]; rfl

theorem hashInverse (ok : Digest.read x = some d) : d.wire = x := by
  fun_cases Digest.read x <;> simp_all [Digest.read] <;> subst d <;> rfl

theorem partInverse (ok : part x = some c) : c.wire = x := by
  fun_cases part x
  · simp [part,Option.bind_eq_some_iff] at ok
    obtain ⟨_,read,rfl⟩ := ok
    simp [Piece.wire,hashInverse read]
  · simp_all [part]

theorem chunksInverse {ds : List Data} (ok : ds.mapM part = some parts) :
    parts.map Piece.wire = ds := by
  induction ds generalizing parts with
  | nil => simp at ok; simp [←ok]
  | cons d ds ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨c,h,rest,k,rfl⟩ := ok
    simp [partInverse h,ih k]

theorem inverse (ok : fields x = some m) : m.wire = x := by
  fun_cases fields x
  · simp [fields,Option.bind_eq_some_iff] at ok
    obtain ⟨_,h,_,k,rfl⟩ := ok
    simp [Manifest.wire,hashInverse h,chunksInverse k]
  · simp_all [fields]

theorem exactInput : parse bytes = some m ↔
    RecordCbor.decode bytes = some m.wire ∧ valid m = true := by
  constructor
  · intro h
    simp [parse,guard,bind,pure,failure,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,read,valid⟩ := h
    exact ⟨by rw [inverse read]; exact hd,valid⟩
  · rintro ⟨h,ok⟩
    simp [parse,guard,h,roundTrip,ok]

abbrev Bytes := List UInt8
abbrev Resolve := Digest → Option Bytes
abbrev Check := Digest → Bytes → Bool

def fetch (get : Resolve) (auth : Check) (piece : Piece) : Option Bytes := do
  let bytes ← get piece.key
  guard (bytes.length = piece.size ∧ auth piece.key bytes = true)
  return bytes

def assemble (get : Resolve) (auth : Check) (gear : FastCDC.Gear) (m : Manifest) :
    Option Bytes := do
  guard (valid m = true)
  let chunks ← m.pieces.mapM (fetch get auth)
  let bytes := chunks.flatten
  guard (auth m.whole bytes = true ∧ cuts gear bytes = m.pieces.map Piece.size)
  return bytes

theorem authenticated {get : Resolve} (ok : assemble get auth gear m = some bytes) :
    valid m = true ∧ auth m.whole bytes = true ∧
    cuts gear bytes = m.pieces.map Piece.size ∧ bytes.length = m.total ∧
    bytes.length ≤ 68719476736 ∧
    ∃ chunks, m.pieces.mapM (fetch get auth) = some chunks ∧ chunks.flatten = bytes := by
  simp [assemble,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨good,chunks,h,⟨signed,segments⟩,rfl⟩ := ok
  have shape := good
  simp only [valid,total,Bool.and_eq_true,decide_eq_true_eq] at shape
  have bounds := shape.1.1.2
  have limit : (cuts gear chunks.flatten).length ≤ ChunkWire.pieces := by
    rw [segments,List.length_map]
    exact bounds.2.2.2.1
  refine ⟨good,signed,segments,?_,fileLimit limit,chunks,h,rfl⟩
  rw [←countBytes gear,segments,bounds.2.2.2.2]

theorem everyPart {get : Resolve} (ok : fetch get auth x = some bytes) :
    get x.key = some bytes ∧ bytes.length = x.size ∧ auth x.key bytes = true := by
  simpa [fetch,guard,Option.bind_eq_some_iff] using ok

#print axioms accumulator
#print axioms total
#print axioms pieces
#print axioms roundTrip
#print axioms hashInverse
#print axioms partInverse
#print axioms chunksInverse
#print axioms inverse
#print axioms exactInput
#print axioms authenticated
#print axioms everyPart

end Wvn.CoreManifest
