import CoreManifest
import RunnerLease

/- Exercise real canonical records through compact test inputs. Neither
   the four MiB oracle envelope nor its choice of scalar representations
   is an admission rule for stored records or fetched frames. -/
namespace Wvn.LargeRecords
open SequenceWire (Digest)
open WireCbor (Data)
open CoreManifest (Manifest)
open JournalCbor (encodeAt)

def bytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def record (n : Nat) : Data :=
  .array [.nat 1,.array [.array [.array [.nat 1,.bytes (bytes 32)],.nat 1,.bytes (bytes n)]]]

def response (n : Nat) : Option Nat := do
  guard (n ≤ 134217729)
  let raw ← encodeAt 32 (record n)
  guard (RunnerLease.test 3 raw)
  return raw.size

def manifest (alg n : Nat) : Manifest :=
  let d : Digest := ⟨alg,bytes (RecordCbor.hashWidth alg)⟩
  ⟨d,n * 4194304,List.replicate n ⟨d,4194304⟩⟩

def census (alg count : Nat) : Option Nat := do
  guard (1 ≤ alg ∧ alg ≤ 3 ∧ count ≤ 16385)
  let raw ← encodeAt 32 (manifest alg count).wire
  guard (CoreManifest.parse raw = some (manifest alg count))
  return raw.size

theorem ceiling (ok : census a n = some size) :
    1 ≤ n ∧ n ≤ 16384 ∧ n * 4194304 ≤ 68719476736 ∧
    ∃ raw, encodeAt 32 (manifest a n).wire = some raw ∧ raw.size = size ∧
      CoreManifest.parse raw = some (manifest a n) := by
  simp [census,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,raw,encode,h,rfl⟩ := ok
  have fit := (CoreManifest.exactInput.mp h).2
  simp only [CoreManifest.valid,Bool.and_eq_true,decide_eq_true_eq,manifest,
    List.length_replicate] at fit
  exact ⟨by omega,by omega,by omega,raw,encode,rfl,h⟩

#print axioms ceiling

end Wvn.LargeRecords
