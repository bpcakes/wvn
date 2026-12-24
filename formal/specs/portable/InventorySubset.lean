import InventoryBounds

/- PS-CORE-03 and PS-WIRE-REL-01. The count budgets do not imply
   monotonicity of greedy column filling under a Repository filter.
   Counts and byte sums let the proof work with 2^32 logical rows.
   The first two page cuts are also exercised byte for byte. -/
namespace Wvn.InventorySubset
open OracleCbor (lead)
open WireCapacity (metadata reference)
open MetaBudget (Costs column page)
open PageAdmission (monotoneHeader totalEq)

def size (index p e r pb eb rb : Nat) :=
  2+(lead 0 index).size+(lead 4 p).size+pb+
    (lead 4 e).size+eb+(lead 4 r).size+rb

theorem measured (i : Nat) (x : Costs) :
    page i x = size i x.packs.length x.erased.length x.refs.length
      x.packs.sum x.erased.sum x.refs.sum := by
  have one : (lead 4 5).size = 1 ∧ (lead 0 1).size = 1 := by decide
  simp only [size,page,column,totalEq,one.1,one.2]
  omega

-- The first key belongs to a one-byte foreign Repository. All other
-- keys and all 47-byte redaction rows belong to a four-byte Repository.
-- The numerical layout fields are [size, count, offset, index length].
def stored := 198 + 206 + 65534*209
def restricted := 206 + 65535*209
def first (packBytes tombs : Nat) := size 0 65536 tombs 0 packBytes (47*tombs) 0

theorem rows :
    metadata 1 32 false 8 = 198 ∧ metadata 4 32 false 10 = 206 ∧
    metadata 4 32 false 13 = 209 ∧ 1+5+WireCapacity.digest 32+5 = 47 ∧
    reference 4 32 false = 160 ∧ restricted = stored - 198 + 209 := by decide

theorem boundary :
    first stored 65536 = 16777216 ∧ first restricted 65536 = 16777227 ∧
    first restricted 65535 = 16777178 ∧ 16777178+160 > 16777216 := by decide

-- One retirement per 256 distinct redactions, with a separate
-- single-member TreePack retaining each .widx. No directory compression
-- or consolidation is needed. The 47-byte redaction row uses a u32
-- ordinal (five bytes on the wire), leaving room for all those entries.
theorem archival :
    256*16777216 = 4294967296 ∧
    65536+2*16777216 < 4294967296 ∧
    1024+256*(32+17) = 13568 ∧
    13568+3+1073+64 < 65536 ∧
    metadata 4 32 true 10 = 207 ∧ reference 4 32 false = 160 ∧
    65536+1+16777216 < 4294967296 := by decide

-- After page zero, all archive metadata rows cost at most 207 bytes,
-- with at most ONE additional 209-byte DataPack. On each later page
-- all 65,536 redactions still fit and greedy packing can always make
-- room for at least 818 references until the reference list runs out.
theorem later (packs : p ≤ 65536) (packBytes : pb ≤ 207*p+2)
    (erased : e ≤ 65536) (refs : r ≤ 818) :
    size i p e r pb (47*e) (160*r) ≤ 16777216 := by
  have a := GreedyBound.header 0 i
  have b := GreedyBound.header 4 p
  have c := GreedyBound.header 4 e
  have d := GreedyBound.header 4 r
  unfold size
  omega

theorem full :
    65536+65535*65536 = 4294967296 ∧
    1+16777216 ≤ 65535*65536 ∧ 16777216 ≤ 65535*818 ∧
    first stored 65536 ≤ 16777216 ∧
    (∀ i p pb e r, p ≤ 65536 → pb ≤ 207*p+2 → e ≤ 65536 → r ≤ 818 →
      size i p e r pb (47*e) (160*r) ≤ 16777216) := by
  exact ⟨by decide,by decide,by decide,by decide,fun _ _ _ _ _ => later⟩

-- The greedy rule can leave more than zero unprocessed bytes on a
-- page. A lower bound on rows removed suffices for the tail proof.
def Progress (k : Nat) : Nat → Nat → Nat → Prop
  | 0,n,m => n = m
  | i+1,n,m => ∃ j, j ≤ n-k ∧ Progress k i j m

theorem tailBound (ok : Progress k pages n m) : m ≤ n - pages*k := by
  induction pages generalizing n with
  | zero => simp [Progress] at ok; simp [ok]
  | succ i ih =>
    obtain ⟨j,step,tail⟩ := ok
    have := ih tail
    rw [Nat.succ_mul]; omega

theorem finished (packs : Progress 65536 65535 (1+16777216) p)
    (redactions : Progress 65536 65535 (4294967296-65536) e)
    (archives : Progress 818 65535 16777216 r) :
    p = 0 ∧ e = 0 ∧ r = 0 := by
  have := tailBound packs
  have := tailBound redactions
  have := tailBound archives
  omega

-- The same number of Pack rows is *forced* on the first filtered page
-- because the first 65,536 local rows fit. One fewer redaction then
-- fits, and even maximally full later pages cannot recover the loss.
theorem repacked (p : used ≤ 65536) (fit : first restricted used ≤ 16777216)
    (tail : rest ≤ 65535*65536) : used + rest < 4294967296 := by
  have lost : used ≠ 65536 := by
    intro eq
    rw [eq,boundary.2.1] at fit
    omega
  omega

theorem extraPage : size 0 65536 0 0 restricted 0 0 ≤ 16777216 ∧
    first restricted 65535 ≤ 16777216 ∧
    65535 + 65535*65536 + 1 = 4294967296 ∧ 65536+1 = 65537 := by decide

-- A manifest cannot hide the lost row by changing a declared total.
theorem rejected {xs : List (BundleStream.Block P E R)}
    {b : BundleStream.Block P E R} (limit : xs.length ≤ 65535) (loss : b.erased.length ≤ 65535) :
    BundleStream.verifyMeta packs 4294967296 refs (b::xs) = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have count := (BundleStream.counts valid).2.2.2.1
  have le : ∀ x ∈ xs, x.erased.length ≤ 65536 := by
    intro x h
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (List.mem_cons_of_mem b h)
    exact (BundleStream.contiguous valid (List.mem_zipIdx_iff_getElem?.mpr hit)).2.2.1
  have rest := InventoryBounds.upper xs BundleStream.Block.erased le
  rw [List.flatMap_cons,List.length_append] at count
  omega

#print axioms measured
#print axioms rows
#print axioms boundary
#print axioms archival
#print axioms later
#print axioms full
#print axioms tailBound
#print axioms finished
#print axioms repacked
#print axioms extraPage
#print axioms rejected

end Wvn.InventorySubset
