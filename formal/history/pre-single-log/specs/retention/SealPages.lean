import CutVector
import PackWire
/- sharded WIRE-CTL-09. Inputs are in page order. Recompute the digest of
   each uploaded page independently of its claimed digest. Decompression
   and the representation of one list of Pack keys stay explicit. -/
namespace Wvn.SealPages
open WireCbor WireFields VectorBackup

abbrev Digest := List UInt8

structure Page where
  actual : Digest
  keys : List String

def key (s : String) : Bool :=
  match s.splitOn "/" with
  | ["packs",repo,_,_] => identifier true repo &&
    [1,2].any (fun k => (PackWire.parts s repo k).isSome)
  | _ => false

def valid (p : Page) :=
  decide (p.actual.length = 32 ∧ p.keys.length ≤ 65536) && p.keys.all key

def unpack (ps : List Page) := ps.flatMap Page.keys

def dense (ps : List Page) (count : Nat) :=
  if count = 0 then decide (ps.length = 1)
  else ps.all (fun p => decide (0 < p.keys.length))

def accept (ps : List Page) (expected : List Digest) (count : Nat) (booked : List String) : Bool :=
  decide (0 < ps.length ∧ ps.length ≤ 1024 ∧ ps.map Page.actual = expected) &&
  ps.all valid && increasing String.toUTF8 (unpack ps) &&
  decide ((unpack ps).length = count ∧ unpack ps = booked) && dense ps count

theorem exact (ok : accept ps hashes total booked = true) :
    0 < ps.length ∧ ps.length ≤ 1024 ∧ ps.map Page.actual = hashes ∧
    (∀ p ∈ ps, valid p = true) ∧
    (unpack ps).Pairwise (fun a b => a.toUTF8.toList < b.toUTF8.toList) ∧
    (unpack ps).length = total ∧ unpack ps = booked := by
  simpa only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    increasingExact,and_assoc] using (Bool.and_eq_true_iff.mp ok).1

theorem cardinality (ok : accept ps hashes total booked = true) :
    (total = 0 → ps.length = 1 ∧ booked = []) ∧
    (0 < total → ∀ p ∈ ps, 0 < p.keys.length) := by
  obtain ⟨_,_,_,_,_,size,copy⟩ := exact ok
  have good := (Bool.and_eq_true_iff.mp ok).2
  constructor
  · intro zero
    have := List.length_eq_zero_iff.mp (size.trans zero)
    exact ⟨by simpa [dense,zero] using good,copy.symm.trans this⟩
  · intro positive
    simpa [dense,Nat.ne_of_gt positive] using good

theorem capacity (ok : accept ps hashes total booked = true) :
    total ≤ ps.length * 65536 ∧ total ≤ 67108864 := by
  obtain ⟨_,cap,_,checked,_,size,_⟩ := exact ok
  have bound : ∀ rows : List Page, (∀ p ∈ rows, valid p = true) →
      (unpack rows).length ≤ rows.length * 65536 := by
    intro rows
    induction rows with
    | nil => simp [unpack]
    | cons h t ih =>
      intro all
      have each := all h (by simp)
      simp [valid] at each
      have rest := ih (fun p hit => all p (List.mem_cons_of_mem _ hit))
      simp only [unpack,List.flatMap_cons,List.length_append,List.length_cons] at rest ⊢
      omega
  have := bound ps checked
  omega

theorem noDuplicates (ok : accept ps hashes total booked = true) : booked.Nodup := by
  obtain ⟨_,_,_,_,ord,_,eq⟩ := exact ok
  subst booked
  apply ord.imp
  intro a b lt same
  rw [same] at lt
  have inst : Std.Irrefl (fun x y : UInt8 => x < y) := ⟨UInt8.lt_irrefl⟩
  exact List.lt_irrefl _ lt

theorem position (ok : accept ps hashes total booked = true)
    (hi : i < ps.length) (hj : j < ps.length) (order : i < j)
    (ha : a ∈ ps[i].keys) (hb : b ∈ ps[j].keys) :
    a.toUTF8.toList < b.toUTF8.toList := by
  have pairs := (exact ok).2.2.2.2.1
  unfold unpack at pairs
  have all := List.pairwise_flatMap.mp pairs
  exact List.pairwise_iff_getElem.mp all.2 i j hi hj order a ha b hb

theorem missing (p : Page) (pg : p ∈ ps) (hit : k ∈ p.keys) (absent : k ∉ booked) :
    accept ps hashes total booked = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  apply absent
  rw [← (exact ok).2.2.2.2.2.2]
  exact List.mem_flatMap.mpr ⟨p,pg,hit⟩

theorem active {b : Booking} {f : JournalProjection.Pack → String} (ok : accept ps hashes total booked = true)
    (pins : ∀ p, b.keys p ↔ f p ∈ booked)
    (sealWin : Committed e b d start logs ordinal now) :
    ∀ p, d.header.keys p ↔ ∃ page ∈ ps, f p ∈ page.keys := by
  intro p
  rw [← sealWin.bookedKeys,pins,← (exact ok).2.2.2.2.2.2]
  exact List.mem_flatMap

-- Canonical uncompressed page content. The digest in sample is the
-- observed digest of the stored compressed bytes.
def group (x : Data) : Option (List String) := do
  let .array xs := x | none
  xs.mapM fun v => do
    let .text s := v | none
    return s

def sample : Data → Option Page
  | .array [.bytes d,x] => return ⟨d.toList,← group x⟩
  | _ => none

def run (raw : ByteArray) : Option Bool := do
  let .array [.array xs,.array expected,.nat total,book] ← ProtocolCbor.read raw | none
  let ps ← xs.mapM sample
  let hashes ← expected.mapM fun x => do
    let .bytes d := x | none
    return d.toList
  return accept ps hashes total (← group book)

#print axioms exact
#print axioms cardinality
#print axioms capacity
#print axioms noDuplicates
#print axioms position
#print axioms missing
#print axioms active
end Wvn.SealPages
