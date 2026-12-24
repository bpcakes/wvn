import CoreDerived
import ScopeCapacity
import BundleStream

/- PS-WIRE-DER-01. Use printable ASCII only. At most 41^3 distinct
   words are needed. Concatenate a distinct three-byte word for each
   required key in one legal WholeBlob. Overlapping triples only add keys. -/
namespace Wvn.TrigramCoverage

abbrev Gram := Nat × Nat × Nat

def word (i : Nat) : Gram := (48 + i/1681,48 + i/41%41,48 + i%41)
def bytes (g : Gram) := [g.1,g.2.1,g.2.2]
def body (xs : List Nat) := xs.flatMap (fun x => bytes (word x))
def occurs (g : Gram) (data : List Nat) :=
  ∃ left right, data = left ++ bytes g ++ right

theorem printable (hi : i < 65537) : ∀ b ∈ bytes (word i), 48 ≤ b ∧ b ≤ 88 := by
  intro b hit
  simp [bytes,word] at hit
  omega

theorem unique (eq : word i = word j) : i = j := by
  simp [word] at eq
  omega

theorem present (hit : i ∈ xs) : occurs (word i) (body xs) := by
  induction xs with
  | nil => contradiction
  | cons n xs ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨[],body xs,rfl⟩
    · obtain ⟨left,right,eq⟩ := ih m
      refine ⟨bytes (word n) ++ left,right,?_⟩
      simp [body] at eq ⊢
      rw [eq]

theorem length (xs : List Nat) : (body xs).length = xs.length*3 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (bytes (word i) ++ body xs).length = (xs.length+1)*3
    rw [List.length_append,ih]
    simp [bytes,Nat.add_mul,Nat.add_comm]

theorem distinct (xs : List Nat) (ok : xs.Nodup) : (xs.map word).Nodup := by
  simp only [List.Nodup,List.pairwise_map] at *
  exact ok.imp fun diff same => diff (unique same)

def exampleIds := List.range 65537

theorem whole : (body exampleIds).length = 196611 ∧ (body exampleIds).length ≤ 262144 := by
  rw [length,exampleIds,List.length_range]
  decide

theorem segmentLimit (keys : List Gram)
    (all : ∀ g, occurs g (body exampleIds) → g ∈ keys) : 65536 < keys.length := by
  have large := ScopeCapacity.enough
    (distinct exampleIds List.nodup_range) (ys := keys) (by
      intro g h
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
      exact all _ (present m))
  rw [List.length_map,exampleIds,List.length_range] at large
  omega

theorem partitioned (keys : List Gram) :
    BundleStream.assemble 0 (BundleStream.pages 0 keys) = some keys :=
  BundleStream.lossless 0 keys

#print axioms printable
#print axioms unique
#print axioms present
#print axioms length
#print axioms distinct
#print axioms whole
#print axioms segmentLimit
#print axioms partitioned

end Wvn.TrigramCoverage
