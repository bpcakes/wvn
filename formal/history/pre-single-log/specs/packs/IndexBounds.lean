import PackLayout
/- Arithmetic of §3.1 item 2, prior to narrowing to any machine integer.
   Parameter w represents the fanout word width. PackFormat instantiates
   the directory at the specified width of 4 and checks the footer fields. -/
namespace Wvn.IndexBounds
open Range

def directory (word entries : Nat) := 256 * word + (32 + 8 + 4 + 4 + 1) * entries
def tail (word entries : Nat) := directory word entries + 64
def footer (kind count offset length padding : Nat) :=
  8 + kind + count + offset + length + 32 + padding

theorem widths : footer 1 4 8 8 3 = 64 ∧ ∀ padding, 64 < footer 1 8 8 8 padding := by
  constructor
  · decide
  · intro padding
    unfold footer
    omega

theorem uniqueCount {w n m : Nat} : tail w n = tail w m ↔ n = m := by
  unfold tail directory
  omega

-- layout describes a possible size tuple, without making any claims
-- about a particular compressor. Each compressed frame uses >= 1 byte.
def layout (w data count total : Nat) :=
  0 < count ∧ count ≤ data ∧ data + tail w count = total

theorem sizeOnly (w : Nat) (request : Nat → Nat) :
    ∃ data n total, layout w data n total ∧ request total ≠ tail w n := by
  let size := 100 + tail w 2
  by_cases same : request size = tail w 2
  · refine ⟨149,1,size,?_,?_⟩
    · unfold layout size tail directory
      omega
    · rw [same]
      exact fun h => (by decide : (2:Nat) ≠ 1) (uniqueCount.mp h)
  · exact ⟨100,2,size,⟨by decide,by decide,rfl⟩,same⟩

-- The catalog discloses the precise offset and tail length. The
-- alternative upper-bound result is independent of the catalog path.
variable {B : Type}

theorem exactRead (data index endBytes : List B) {w n : Nat}
    (size : index.length = directory w n) (fixed : endBytes.length = 64) :
    let bytes := data ++ (index ++ endBytes)
    get bytes (bytes.length - tail w n) (tail w n) = index ++ endBytes := by
  have len : tail w n = (index ++ endBytes).length := by simp [tail,size,fixed]
  dsimp only
  rw [len,List.length_append,Nat.add_sub_cancel,Range.get,List.drop_left,List.take_length]

theorem boundedRead (data index endBytes : List B) {w n maxEntries : Nat}
    (size : index.length = directory w n) (fixed : endBytes.length = 64)
    (bound : n ≤ maxEntries) :
    let bytes := data ++ (index ++ endBytes)
    let suffix := bytes.drop (bytes.length - tail w maxEntries)
    suffix.drop (suffix.length - tail w n) = index ++ endBytes := by
  have width : tail w n ≤ tail w maxEntries := by unfold tail directory; omega
  have len : tail w n = (index ++ endBytes).length := by simp [tail,size,fixed]
  generalize index ++ endBytes = finalBytes at *
  dsimp only
  rw [List.length_drop,List.drop_drop,List.length_append]
  have eq : data.length + finalBytes.length - tail w maxEntries +
      (data.length + finalBytes.length - (data.length + finalBytes.length - tail w maxEntries)
        - tail w n) = data.length := by omega
  rw [eq,List.drop_left]

structure Bounds where
  total : Nat
  offset : Nat
  length : Nat
  count : Nat
  word : Nat

def recognized (b : Bounds) :=
  b.word > 0 ∧ b.total < 2^64 ∧ b.length = directory b.word b.count ∧
  b.offset + b.length + 64 = b.total

structure Record where
  offset : Nat
  packed : Nat
  plain : Nat
  kind : Nat

-- Check the subtraction before the addition. This prevents a narrowed
-- length from wrapping into the index or footer.
def checked (b : Bounds) (r : Record) :=
  r.packed > 0 ∧ r.packed < 2^32 ∧ r.plain < 2^32 ∧ r.kind < 2^8 ∧
  r.offset ≤ b.offset ∧ r.packed ≤ b.offset - r.offset

theorem safeSum {b : Bounds} {r : Record} (header : recognized b) (row : checked b r) :
    r.offset < 2^64 ∧ r.offset + r.packed < 2^64 ∧
    r.offset + r.packed ≤ b.offset ∧ b.offset + b.length ≤ b.total ∧
    b.total - tail b.word b.count = b.offset := by
  unfold recognized at header
  unfold checked at row
  unfold tail
  omega

theorem readSize {b : Bounds} {r : Record} (header : recognized b)
    (row : checked b r) (bytes : List B) (size : bytes.length = b.total) :
    (get bytes r.offset r.packed).length = r.packed := by
  have h := safeSum header row
  rw [Range.get,List.length_take,List.length_drop]
  omega

-- The two arrays following the fanout must have the same entry count.
-- Row i has an independent 32-byte identifier and 17-byte metadata record.
theorem indexes {w n i : Nat} (valid : i < n) :
    256*w + 32*i + 32 ≤ 256*w + 32*n ∧
    256*w + 32*n + 17*i + 17 ≤ directory w n := by
  unfold directory
  omega

#print axioms widths
#print axioms uniqueCount
#print axioms sizeOnly
#print axioms exactRead
#print axioms boundedRead
#print axioms safeSum
#print axioms readSize
#print axioms indexes
end Wvn.IndexBounds
