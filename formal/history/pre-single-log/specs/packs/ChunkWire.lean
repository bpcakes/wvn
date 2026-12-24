import WireFields
/- sharded WIRE-PACK-03. A syntactically valid ChunkManifest is a sequence,
   not a set. Repeated content IDs must count again in the byte stream.
   Boundary selection and hashing are separate functions. -/
namespace Wvn.ChunkWire
open WireCbor WireFields

abbrev threshold := 262144
abbrev maximum := 4194304
abbrev pieces := 16384

structure Piece where
  id : ByteArray
  size : Nat
  deriving DecidableEq

structure Manifest where
  whole : ByteArray
  size : Nat
  chunks : List Piece

def Piece.wire (c : Piece) := Data.array [.bytes c.id,.nat c.size]

def part : Data → Option Piece
  | .array [.bytes d,.nat n] => some ⟨d,n⟩
  | _ => none

def Manifest.wire (m : Manifest) : Data :=
  .array [.nat 1,.bytes m.whole,.nat m.size,.array (m.chunks.map Piece.wire)]

def fields : Data → Option Manifest
  | .array [.nat 1,.bytes d,.nat n,.array xs] => return ⟨d,n,← xs.mapM part⟩
  | _ => none

def allowed (p : Piece) := decide (p.id.size = 32 ∧ 0 < p.size ∧ p.size ≤ maximum)

def good (m : Manifest) : Bool :=
  decide (m.whole.size = 32 ∧ threshold < m.size ∧ m.size < JournalFrame.maxSQL ∧
    0 < m.chunks.length ∧ m.chunks.length ≤ pieces ∧
    (m.chunks.map Piece.size).sum = m.size) &&
  m.chunks.all allowed && m.chunks.dropLast.all (fun p => decide (threshold ≤ p.size))

def parse (raw : ByteArray) : Option Manifest := do
  let m ← fields (← ProtocolCbor.read raw)
  guard (good m = true)
  return m

theorem each (xs : List Piece) : (xs.map Piece.wire).mapM part = some xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [List.mapM_cons,ih,Piece.wire,part]

theorem roundtrip (m : Manifest) : fields m.wire = some m := by
  simp only [Manifest.wire,fields,each]; rfl

theorem partsInverse {xs : List Data} {ps : List Piece} (ok : xs.mapM part = some ps) : ps.map Piece.wire = xs := by
  induction xs generalizing ps with
  | nil => simp at ok; simp [← ok]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨p,h,rest,r,rfl⟩ := ok
    have eq : p.wire = x := by
      fun_cases part x <;> simp_all [part] <;> subst p <;> rfl
    simp [eq,ih r]

theorem inverse (ok : fields x = some m) : m.wire = x := by
  fun_cases fields x
  · simp [fields,Option.bind_eq_some_iff] at ok
    obtain ⟨ps,h,rfl⟩ := ok
    simp [Manifest.wire,partsInverse h]
  · simp_all [fields]

theorem accepts : parse raw = some m ↔ ProtocolCbor.Canonical raw m.wire ∧ good m = true := by
  constructor
  · intro h
    simp [parse,guard,Option.bind_eq_some_iff] at h
    obtain ⟨v,r,f,y⟩ := h
    exact ⟨by rw [inverse f]; exact ProtocolCbor.exact.mp r,y⟩
  · rintro ⟨c,v⟩
    simp [parse,ProtocolCbor.exact.mpr c,roundtrip,v,guard]

theorem budget (ok : good m = true) :
    threshold < m.size ∧ m.chunks.length ≤ pieces ∧ (m.chunks.map Piece.size).sum = m.size ∧
    (∀ p ∈ m.chunks, p.id.size = 32 ∧ 0 < p.size ∧ p.size ≤ maximum) ∧
    (∀ p ∈ m.chunks.dropLast, threshold ≤ p.size) := by
  simp [good,allowed] at ok
  exact ⟨ok.1.1.2.1,ok.1.1.2.2.2.2.1,ok.1.1.2.2.2.2.2,ok.1.2,ok.2⟩

theorem capped (ok : good m = true) : m.size ≤ 68719476736 := by
  obtain ⟨_,cnt,eq,valid,_⟩ := budget ok
  have bound : ∀ xs : List Piece, (∀ p ∈ xs, p.size ≤ maximum) →
        (xs.map Piece.size).sum ≤ xs.length * maximum := by
    intro xs
    induction xs with
    | nil => simp
    | cons h t ih =>
      simp only [List.forall_mem_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      intro h
      have := ih h.2
      omega
  have := bound m.chunks (fun p hp => (valid p hp).2.2)
  unfold pieces at cnt
  unfold maximum at this
  omega

-- Resolve each ordered occurrence independently under the same Repository
-- and verify all IDs and lengths. FastCDC instantiates the cut function.
abbrev Hash := List UInt8 → ByteArray
abbrev Resolve := ByteArray → Option (List UInt8)
abbrev Cut := List UInt8 → List Nat

def resolve (get : Resolve) (digest : Hash) (c : Piece) : Option (List UInt8) := do
  let b ← get c.id
  guard (b.length = c.size ∧ digest b = c.id)
  return b

def assemble (get : Resolve) (digest : Hash) (cuts : Cut) (m : Manifest) : Option (List UInt8) := do
  guard (good m = true)
  let parts ← m.chunks.mapM (resolve get digest)
  let all := parts.flatten
  guard (digest all = m.whole ∧ cuts all = m.chunks.map Piece.size)
  return all

theorem sizes {get : Resolve} {rows : List Piece} {ps : List (List UInt8)} (ok : rows.mapM (resolve get d) = some ps) :
    ps.map List.length = rows.map Piece.size ∧ ps.map d = rows.map Piece.id := by
  induction rows generalizing ps with
  | nil => simp at ok; simp [← ok]
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨p,h,rest,r,rfl⟩ := ok
    simp [resolve,guard,Option.bind_eq_some_iff] at h
    simp [h,ih r]

theorem complete {get : Resolve} (ok : assemble get d cuts m = some bytes) :
    bytes.length = m.size ∧ d bytes = m.whole ∧ cuts bytes = m.chunks.map Piece.size ∧
    ∃ ps : List (List UInt8), bytes = ps.flatten ∧ ps.map List.length = m.chunks.map Piece.size ∧
      ps.map d = m.chunks.map Piece.id := by
  simp [assemble,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨g,parts,h,⟨whole,cut⟩,rfl⟩ := ok
  refine ⟨?_,whole,cut,parts,rfl,sizes h⟩
  rw [List.length_flatten,(sizes h).1,(budget g).2.2.1]

#print axioms each
#print axioms roundtrip
#print axioms partsInverse
#print axioms inverse
#print axioms accepts
#print axioms budget
#print axioms capped
#print axioms sizes
#print axioms complete
end Wvn.ChunkWire
