import PackWire
/- sharded CORE-04 and §3.1. SegmentId is a logical identifier. Directly
   embedding it as a host directory name assumes more than this grammar.
   sharded WIRE-DEL-01 uses two private components on LocalPackStore.
   S3 keys and the logical catalog are unchanged. -/
namespace Wvn.LocalNames

def fold (n : Nat) := if 65 ≤ n ∧ n ≤ 90 then n+32 else n
def host (xs : List Nat) := xs.map fold

theorem alias :
    WireFields.identifier true "." = true ∧ WireFields.identifier true ".." = true ∧
    WireFields.identifier true "R" = true ∧ WireFields.identifier true "r" = true ∧
    host [82] = host [114] ∧ (82 : Nat) ≠ 114 := by decide

-- Two streams of lowercase ASCII nibbles. No path separator, dot
-- component or upper/lower-case alias. Each stream has at most 128
-- bytes, even though a single hexadecimal name can need 256.
def high (x : UInt8) := 97 + x.toNat / 16
def low (x : UInt8) := 97 + x.toNat % 16

def localName (raw : List UInt8) := (raw.map high,raw.map low)

def restore : List Nat → List Nat → List UInt8
  | h::hs,l::ls => ((h-97)*16 + (l-97)).toUInt8 :: restore hs ls
  | _,_ => []

theorem recover (xs : List UInt8) :
    restore (localName xs).1 (localName xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    have head : ((high h - 97)*16 + (low h - 97)).toUInt8 = h := by
      have eq : (high h - 97)*16 + (low h - 97) = h.toNat := by unfold high low; omega
      simp [eq]
    simp only [localName,List.map_cons,restore,head]
    exact congrArg (List.cons h) ih

def Safe (xs : List Nat) :=
  1 ≤ xs.length ∧ xs.length ≤ 128 ∧ (∀ n ∈ xs, 97 ≤ n ∧ n ≤ 112) ∧ host xs = xs

theorem component {xs : List UInt8} (size : 1 ≤ xs.length ∧ xs.length ≤ 128)
    (fn : UInt8 → Nat) (range : ∀ b, 97 ≤ fn b ∧ fn b ≤ 112) :
    Safe (xs.map fn) := by
  refine ⟨by simpa using size.1,by simpa using size.2,?_,?_⟩
  · intro n hit
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hit
    exact range b
  · unfold host
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    have bound := range b
    simp [fold,show ¬ fn b ≤ 90 by omega]

theorem legal {id : String} (ok : WireFields.identifier true id = true) :
    Safe (localName id.toUTF8.data.toList).1 ∧ Safe (localName id.toUTF8.data.toList).2 := by
  have info := WireFields.idExact.mp ok
  have size : 1 ≤ id.toUTF8.data.toList.length ∧ id.toUTF8.data.toList.length ≤ 128 := by
    simpa [ByteArray.size] using And.intro info.1 info.2.1
  constructor
  · apply component size high
    intro b
    have := b.toNat_lt
    unfold high
    omega
  · apply component size low
    intro b
    unfold low
    omega

def stored (id : String) :=
  let pair := localName id.toUTF8.data.toList
  (host pair.1,host pair.2)

theorem asBytes {id : String} (ok : WireFields.identifier true id = true) :
    restore (stored id).1 (stored id).2 = id.toUTF8.data.toList := by
  have ⟨l,r⟩ := legal ok
  simp only [stored,l.2.2.2,r.2.2.2,recover]

theorem injective (left : WireFields.identifier true a = true)
    (right : WireFields.identifier true b = true) (h : stored a = stored b) :
    a.toUTF8.data.toList = b.toUTF8.data.toList := by
  rw [←asBytes left,h,asBytes right]

theorem noAlias (u : WireCbor.utf8 rawA = some a) (v : WireCbor.utf8 rawB = some b)
    (left : WireFields.identifier true a = true) (right : WireFields.identifier true b = true)
    (h : stored a = stored b) : rawA = rawB ∧ a = b := by
  obtain ⟨le,eu⟩ := WireCbor.roundtrip u
  obtain ⟨ri,ev⟩ := WireCbor.roundtrip v
  have eq := injective left right h
  rw [eu,ev] at eq
  have same : rawA = rawB := ByteArray.ext (by simpa using congrArg List.toArray eq)
  exact ⟨same,Option.some.inj (le.symm.trans (same ▸ ri))⟩

theorem width : 255 < 2 * (128 : Nat) ∧ (128 : Nat) ≤ 255 := by decide

#print axioms alias
#print axioms recover
#print axioms component
#print axioms legal
#print axioms asBytes
#print axioms injective
#print axioms noAlias
#print axioms width
end Wvn.LocalNames
