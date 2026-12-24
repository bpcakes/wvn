import IndexBounds
import Delivery
/- Cold-hydration bound, §4.2 and M1. Normalize every requested
   byte into its enclosing 16 MiB window, including repeated or overlapping
   ranges, at wvnd. The last window is clipped to the payload. Only the
   authorized projection may leave wvnd. A distinct optional request reads
   the tail. Pack ordinals correspond to immutable physical instances. -/
namespace Wvn.Windows
open Delivery
def width : Nat := 16 * 1024 * 1024
def limit : Nat := 128 * 1024 * 1024
def key (pack slot : Nat) := pack * 9 + slot
def choices (pack : Nat) := (List.range 9).map (key pack)

theorem disjoint {pack other slot next : Nat}
    (i : slot < 9) (j : next < 9) (same : key pack slot = key other next) :
    pack = other ∧ slot = next := by
  unfold key at same
  omega

theorem slotBound {size atByte : Nat} (under : size ≤ limit) (inPayload : atByte < size) :
    atByte / width < 8 := by
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < width)).mpr
    (Nat.lt_of_lt_of_le inPayload under)

variable {B : Type}
def window (bytes : List B) (slot : Nat) := Range.get bytes (width*slot) width

theorem clipped (bytes : List B) (slot : Nat) :
    (window bytes slot).length = min width (bytes.length - width*slot) := by
  simp [window,Range.get]

-- Byte lookup is exact on both sides of a range boundary and at EOF.
theorem lookup (bytes : List B) (atByte : Nat) :
    (window bytes (atByte / width))[atByte % width]? = bytes[atByte]? := by
  unfold window Range.get
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide : width > 0)),
    List.getElem?_drop,Nat.div_add_mod]

-- Any frame, including a frame that straddles a window boundary, can
-- be reconstructed by exact indexed reads. No coalescing gap is emitted.
theorem frame (bytes : List B) (offset length : Nat) {assembled : List B}
    (fetched : ∀ i, assembled[i]? = if i < length then
      (window bytes ((offset+i) / width))[(offset+i) % width]? else none) :
    assembled = Range.get bytes offset length := by
  apply List.ext_getElem?
  intro i
  rw [fetched,lookup,Range.get,List.getElem?_take,List.getElem?_drop]

inductive Need where
  | payload (pack atByte : Nat)
  | index (pack : Nat)

def route : Need → Nat
  | .payload p x => key p (x / width)
  | .index p => key p 8

def valid (sizes : Nat → Nat) (packs : List Nat) : Need → Prop
  | .payload p x => p ∈ packs ∧ x < sizes p
  | .index p => p ∈ packs

theorem planned {packs : List Nat} {sizes : Nat → Nat}
    (bounded : ∀ p, p ∈ packs → sizes p ≤ limit) {n : Need} (ok : valid sizes packs n) :
    route n ∈ (packs.map choices).flatten := by
  cases n with
  | index p =>
    exact List.mem_flatten.mpr ⟨choices p,List.mem_map_of_mem ok,
      List.mem_map_of_mem (List.mem_range.mpr (by decide : 8 < 9))⟩
  | payload p x =>
    obtain ⟨present,within⟩ := ok
    have bound := slotBound (bounded p present) within
    exact List.mem_flatten.mpr ⟨choices p,List.mem_map_of_mem present,
      List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_lt bound))⟩

-- Counts distinct requests in one cache generation, including the tail.
-- The hard payload cap is a premise. A target size alone does not imply it.
theorem cold (requests : List Need) (packs : List Nat) (sizes : Nat → Nat)
    (bounded : ∀ p, p ∈ packs → sizes p ≤ limit)
    (eligible : ∀ n, n ∈ requests → valid sizes packs n) :
    (flights (requests.map route)).length ≤ packs.length * 9 := by
  have cap : ∀ xs, xs ∈ packs.map choices → xs.length ≤ 9 := by
    intro xs present
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp present
    simp [choices]
  have coverage : ∀ k, k ∈ requests.map route → k ∈ (packs.map choices).flatten := by
    intro k hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    exact planned bounded (eligible _ mem)
  simpa only [List.length_map] using
    hydrationBound (requests.map route) (packs.map choices) 9 cap coverage

theorem beyondCap (p : Nat) : route (.payload p limit) = route (.index p) := by
  rfl

#print axioms disjoint
#print axioms slotBound
#print axioms clipped
#print axioms lookup
#print axioms frame
#print axioms planned
#print axioms cold
#print axioms beyondCap
end Wvn.Windows
