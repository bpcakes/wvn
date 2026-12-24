import BundleInventory
import IncarnationCode
import MetaBudget

/- PS-WIRE-REL-01. A journal stream may have many more than 65,536 frames.
   A manifest still has at most 65,536 page digests, and each metadata
   column in a page has at most 65,536 rows. This limit is global, even
   if each Repository individually fits. -/
namespace Wvn.InventoryBounds
open BundleStream (Block verifyMeta)
open BundleInventory (Inventory Page)
open MetaBudget (Costs column page)

def capacity (width : Nat) := 65536 * width

theorem upper (bs : List β) (f : β → List α) (h : ∀ b ∈ bs, (f b).length ≤ w) :
    (bs.flatMap f).length ≤ bs.length * w := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := h b List.mem_cons_self
    have := ih fun z m => h z (List.mem_cons_of_mem _ m)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem totals (ok : verifyMeta p e r (bs : List (Block P E R)) = true) :
    p ≤ capacity 65536 ∧ e ≤ capacity 65536 ∧ r ≤ capacity 65536 := by
  obtain ⟨_,bound,rfl,rfl,rfl⟩ := BundleStream.counts ok
  have limits : ∀ b ∈ bs, b.packs.length ≤ 65536 ∧ b.erased.length ≤ 65536 ∧ b.retired.length ≤ 65536 := by
    intro b mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have hit : (b,i) ∈ bs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr get
    obtain ⟨_,a,c,d,_⟩ := BundleStream.contiguous ok hit
    exact ⟨a,c,d⟩
  have lim : bs.length * 65536 ≤ capacity 65536 := Nat.mul_le_mul_right _ bound
  exact ⟨Nat.le_trans (upper bs _ (fun b m => (limits b m).1)) lim,
    Nat.le_trans (upper bs _ (fun b m => (limits b m).2.1)) lim,
    Nat.le_trans (upper bs _ (fun b m => (limits b m).2.2)) lim⟩

theorem readable {m : Inventory}
    (ok : BundleInventory.read h m raws = some pages) :
    m.packs ≤ 4294967296 ∧ m.erased ≤ 4294967296 ∧ m.retired ≤ 4294967296 :=
  totals (BundleInventory.verified ok).2.2.1

-- The first unrepresentable count still fits in the catalog counter.
-- This distinguishes count capacity from a witnessed application history.
theorem exhaustion {m : Inventory} (one : m.packs = 4294967297 ∨
    m.erased = 4294967297 ∨ m.retired = 4294967297) :
    BundleInventory.read h m raws = none := by
  cases eq : BundleInventory.read h m raws with
  | none => rfl
  | some pages =>
    have := readable eq
    omega

theorem headroom :
    LogBounds.openForAppend 4294967297 100000 = true ∧
    LogBounds.canAdd 4294967296 1 = true ∧
    IncarnationCode.validFor 1 (IncarnationCode.name 1 4294967297) = true :=
  ⟨by decide,by decide,IncarnationCode.representable (by decide) (by decide) (by decide) (by decide)⟩

-- Use a common page count, permitting an empty trailing column.
-- The minimum is one page, even for an empty inventory.
def needed (w p e r : Nat) := (max p (max e r) - 1) / w + 1

theorem exact (pos : 0 < w) (pages : 0 < n) :
    needed w p e r ≤ n ↔ p ≤ n*w ∧ e ≤ n*w ∧ r ≤ n*w := by
  unfold needed
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul pos]
  have := Nat.mul_pos pages pos
  omega

theorem subinventory (pos : 0 < w) (ps : p' ≤ p) (es : e' ≤ e) (rs : r' ≤ r) :
    needed w p' e' r' ≤ needed w p e r := by
  have ne : 0 < needed w p e r := Nat.succ_pos _
  obtain ⟨a,b,c⟩ := (exact pos ne).mp (Nat.le_refl (needed w p e r))
  exact (exact pos ne).mpr ⟨Nat.le_trans ps a,Nat.le_trans es b,Nat.le_trans rs c⟩

-- Necessary total-count preflight. Test the final frame-wide counts
-- once. Repository projections are subinventories of the global cut.
def remaining (w p e r : Nat) :=
  if needed w p e r ≤ 65536 then some (needed w p e r) else none

def admit (w p e r added erased retired : Nat) : Option Nat := do
  guard (p ≤ capacity w ∧ e ≤ capacity w ∧ r ≤ capacity w ∧ retired ≤ p)
  guard (added ≤ capacity w - (p-retired) ∧ erased ≤ capacity w - e ∧ retired ≤ capacity w - r)
  remaining w (p-retired+added) (e+erased) (r+retired)

theorem admission (pos : 0 < w) (before : needed w p e r ≤ 65536) :
    (admit w p e r a b c).isSome = true ↔
      c ≤ p ∧ needed w (p-c+a) (e+b) (r+c) ≤ 65536 := by
  have old := (exact pos (n:=65536) (by decide)).mp before
  simp [admit,guard,remaining,capacity,exact pos (n:=65536) (by decide)]
  split
  · simp only [Option.bind_some]
    split
    · simp only [Option.bind_some]
      split <;> simp <;> omega
    · change false = true ↔ _
      simp
      omega
  · change false = true ↔ _
    simp
    omega

-- Bound the serialized metadata, with conservative envelopes for a
-- catalog row, a tombstone, and a retired reference respectively.
theorem payloadBound (x : Costs)
    (rows : x.packs.length ≤ w ∧ x.erased.length ≤ w ∧ x.refs.length ≤ w)
    (kp : ∀ n ∈ x.packs, n ≤ 512) (ke : ∀ n ∈ x.erased, n ≤ 256)
    (kt : ∀ n ∈ x.refs, n ≤ 442) : page i x ≤ 54 + w * 1210 := by
  have a := MetaBudget.columnMax rows.1 kp
  have b := MetaBudget.columnMax rows.2.1 ke
  have c := MetaBudget.columnMax rows.2.2 kt
  have h := GreedyBound.header 4 5
  have t := GreedyBound.header 0 1
  have n := GreedyBound.header 0 i
  simp only [page]
  omega

theorem twoProfiles :
    54 + 65536 * 1210 = 79298614 ∧ 79298614 < 2^32 ∧
    54 + 13865 * 1210 = 16776704 ∧ 16776704 ≤ 16*1048576 ∧
    capacity 13865 = 908656640 ∧ capacity 65536 = 4294967296 := by decide

theorem lastPage :
    admit 65536 4294967295 0 0 1 0 0 = some 65536 ∧
    admit 65536 4294967296 0 0 1 0 0 = none ∧
    admit 65536 1 0 4294967296 1 0 1 = none ∧
    admit 65536 1 4294967296 0 0 1 1 = none ∧
    admit 65536 4294967296 0 4294967295 1 0 1 = some 65536 := by decide

#print axioms upper
#print axioms totals
#print axioms readable
#print axioms exhaustion
#print axioms headroom
#print axioms exact
#print axioms subinventory
#print axioms admission
#print axioms payloadBound
#print axioms twoProfiles
#print axioms lastPage

end Wvn.InventoryBounds
