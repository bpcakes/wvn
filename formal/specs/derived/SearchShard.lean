import TrigramCoverage
/- PS-WIRE-DER-01. The first byte fixes a 65,536-value universe for
   trigrams. Document partitioning bounds posting cardinality, but it
   provides no analogous bound on the number of symbols in one file. -/
namespace Wvn.SearchShard
open TrigramCoverage

def suffixCode (g : Gram) := g.2.1*256 + g.2.2
def inBucket (n : Nat) (g : Gram) := g.1 = n ∧ g.2.1 < 256 ∧ g.2.2 < 256

theorem injective (x : inBucket n a) (y : inBucket n b)
    (same : suffixCode a = suffixCode b) : a = b := by
  simp only [inBucket,suffixCode] at *
  apply Prod.ext (x.1.trans y.1.symm)
  apply Prod.ext <;> omega

theorem trigrams {xs : List Gram} (good : ∀ g ∈ xs, inBucket n g) (unique : xs.Nodup) :
    xs.length ≤ 65536 := by
  have nd : (xs.map suffixCode).Nodup := by
    simp only [List.Nodup,List.pairwise_map]
    exact unique.imp_of_mem (fun {x y} mx my ne eq => ne (injective (good _ mx) (good _ my) eq))
  have sub : ∀ x ∈ xs.map suffixCode, x ∈ List.range 65536 := by
    intro x hit
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp hit
    have := good g k
    simp only [List.mem_range,suffixCode]
    unfold inBucket at this
    omega
  simpa using ScopeCapacity.enough nd sub

def shard (doc : Nat) := (doc/65536,doc%65536)

theorem index (bound : d < 1048576) :
    (shard d).1 < 16 ∧ (shard d).2 < 65536 ∧ (shard d).1*65536 + (shard d).2 = d := by
  unfold shard
  omega

theorem postings (indices : List Nat) (uniq : indices.Nodup)
    (localId : ∀ x ∈ indices, x < 65536) : indices.length ≤ 65536 := by
  simpa using ScopeCapacity.enough uniq (ys := List.range 65536)
    (fun x mem => List.mem_range.mpr (localId x mem))

-- One same-prefix name per line at distinct in-file offsets. This
-- observation set fits a small file and every per-symbol integer.
def position (i : Nat) := 16*i
def locations := (List.range 65537).map position

theorem smallFile :
    65537 * 16 = (1048592 : Nat) ∧ 65537 * 16 < (4194304 : Nat) ∧
    ∀ x ∈ locations, x+8 < 2^32 := by
  refine ⟨rfl,by decide,?_⟩
  intro x mem
  simp only [locations,List.mem_map,List.mem_range,position] at mem
  obtain ⟨n,h,rfl⟩ := mem
  omega

theorem noSingleSegment {recorded : List Nat}
    (complete : ∀ n ∈ locations, n ∈ recorded) : 65536 < recorded.length := by
  have nd : locations.Nodup := by
    simp only [locations,List.Nodup,List.pairwise_map]
    exact List.nodup_range.imp (by unfold position; intro a b; omega)
  have lower := ScopeCapacity.enough nd complete
  simp only [locations,List.length_map,List.length_range] at lower
  omega

theorem pages (xs : List Nat) :
    BundleStream.assemble 0 (BundleStream.pages 0 xs) = some xs :=
  BundleStream.lossless 0 xs

theorem twoShards : shard 65535 = (0,65535) ∧ shard 65536 = (1,0) ∧
    shard 1048575 = (15,65535) := by decide

#print axioms injective
#print axioms trigrams
#print axioms index
#print axioms postings
#print axioms smallFile
#print axioms noSingleSegment
#print axioms pages
#print axioms twoShards

end Wvn.SearchShard
