import CorePack
import ZstdHeader
/- PS-WIRE-PACK-01. Recognize frame headers independently of the payload
   decoder. The external codec must consume exactly one checked frame. -/
namespace Wvn.CoreEnvelope
open CorePack (Footer Row rowAt)
open RecordCbor (hashWidth)

abbrev Bytes := List UInt8
structure Envelope where
  flags : Nat
  dictionary : Option Bytes
  data : Bytes
  deriving DecidableEq

def zipped (plain : Nat) (bs : Bytes) :=
  match ZstdHeader.parse bs with
  | none => false
  | some z => decide (z.flag ≤ 2 ∧ z.plain = plain ∧ z.window ≤ 8388608)

theorem explicitSize (ok : zipped n bs = true) :
    ∃ z, ZstdHeader.parse bs = some z ∧ z.flag ≤ 2 ∧ z.window ≤ 8388608 ∧
      ZstdHeader.size z.flag z.single z.word = some n ∧
      (ZstdHeader.width z.flag z.single = 1 ∨ ZstdHeader.width z.flag z.single = 2 ∨
       ZstdHeader.width z.flag z.single = 4) := by
  unfold zipped at ok
  split at ok
  · contradiction
  · rename_i z h
    obtain ⟨le,rfl,cap⟩ := of_decide_eq_true ok
    have read := (ZstdHeader.decoded h).1
    refine ⟨z,h,le,cap,read,?_⟩
    have cases : z.flag = 0 ∨ z.flag = 1 ∨ z.flag = 2 := by omega
    rcases cases with eq | eq | eq
    · cases single : z.single
      · rw [eq,single,ZstdHeader.absent] at read; contradiction
      · simp [eq,ZstdHeader.width]
    · simp [eq,ZstdHeader.width]
    · simp [eq,ZstdHeader.width]

def parse (f : Footer) (r : Row) (bs : Bytes) : Option Envelope := do
  guard (rowAt f r = true ∧ bs.length = r.compressed)
  let 1::flags::kind::data := bs | none
  guard (kind.toNat = r.kind)
  if flags = 0 then
    guard (data.length = r.plain)
    return ⟨0,none,data⟩
  guard (r.kind ≠ 5 ∧ 64 < r.plain ∧ data.length < r.plain)
  if flags = 1 then
    guard (zipped r.plain data = true)
    return ⟨1,none,data⟩
  let width := hashWidth f.alg
  guard (flags = 3 ∧ 0 < width ∧ width < data.length)
  let body := data.drop width
  guard (zipped r.plain body = true)
  return ⟨3,some (data.take width),body⟩

theorem rawDictionary (ok : parse f r bytes = some env) (dict : r.kind = 5) :
    env.flags = 0 ∧ env.dictionary = none ∧ env.data.length = r.plain ∧ r.plain ≤ 65536 := by
  unfold parse at ok
  simp only [guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,check,body⟩ := ok
  have limits : rowAt f r = true ∧ bytes.length = r.compressed := by
    split at check <;> simp_all
  have interval := limits.1
  simp only [rowAt,Bool.and_eq_true,decide_eq_true_eq] at interval
  have bound := interval.2.2.2.2.2.2.2 dict
  split at body
  · rename_i flag kind data
    by_cases kindOK : kind.toNat = 5
    · by_cases mode : flag = 0
      · by_cases length : data.length = r.plain
        · simp [dict,kindOK,mode,length] at body
          subst env
          exact ⟨rfl,rfl,length,bound⟩
        · simp [dict,kindOK,mode,length] at body
      · simp [dict,kindOK,mode] at body
    · simp [dict,kindOK] at body
  · contradiction

theorem decodedBounds (ok : parse f r bytes = some env) :
    rowAt f r = true ∧ bytes.length = r.compressed := by
  unfold parse at ok
  by_cases h : rowAt f r = true ∧ bytes.length = r.compressed
  · exact h
  · simp [guard,h,failure] at ok

theorem allocated (ok : parse f r bytes = some env) :
    r.plain ≤ CorePack.cap r.kind ∧ r.plain ≤ 52428800 :=
  CorePack.allocation (decodedBounds ok).1

-- The encoded width includes any dictionary ID. The three-byte prefix
-- is outside both lengths in the strict shrinkage comparison.
theorem shrinks (ok : parse f r bytes = some env) (compressed : env.flags ≠ 0) :
    r.kind ≠ 5 ∧ 64 < r.plain ∧ bytes.length - 3 < r.plain := by
  unfold parse at ok
  simp only [guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,body⟩ := ok
  split at body
  · rename_i flag kind data eq
    simp only [Option.bind_eq_some_iff] at body
    obtain ⟨_,_,rest⟩ := body
    split at rest
    · simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨_,_,out⟩ := rest
      cases Option.some.inj out
      exact False.elim (compressed rfl)
    · simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨_,_,_,h,_⟩ := rest
      split at h
      · simpa using ‹r.kind ≠ 5 ∧ 64 < r.plain ∧ data.length < r.plain›
      · contradiction
  · contradiction

-- Explicit examples distinguish a one-byte field, the biased two-byte
-- encoding, a four-byte field and forbidden absent and eight-byte fields.
theorem widths :
    zipped 88 [40,181,47,253,32,88,1,0,0] = true ∧
    zipped 256 [40,181,47,253,96,0,0,1,0,0] = true ∧
    zipped 65792 [40,181,47,253,160,0,1,1,0,1,0,0] = true ∧
    zipped 0 [40,181,47,253,0,0,1,0,0] = false ∧
    zipped 88 [40,181,47,253,224,88,0,0,0,0,0,0,0,1,0,0] = false := by decide

def mode (kind plain flags encoded : Nat) :=
  if kind = 5 ∨ plain ≤ 64 ∨ plain ≤ encoded then 0 else flags

theorem rawFallback (h : kind = 5 ∨ plain ≤ 64 ∨ plain ≤ encoded) :
    mode kind plain flags encoded = 0 := if_pos h

theorem shrinking (nonzero : mode kind plain flags encoded ≠ 0) :
    kind ≠ 5 ∧ 64 < plain ∧ encoded < plain := by
  unfold mode at nonzero
  split at nonzero <;> omega

#print axioms explicitSize
#print axioms rawDictionary
#print axioms decodedBounds
#print axioms allocated
#print axioms shrinks
#print axioms widths
#print axioms rawFallback
#print axioms shrinking

end Wvn.CoreEnvelope
