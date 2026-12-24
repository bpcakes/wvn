import PackDirectory
import Windows
/- Byte-level checks bind the catalog sizes to a typed footer and the
   actual index. The digest function is an uninterpreted input. -/
namespace Wvn.PackFormat
open PackBytes PackDirectory IndexBounds

def header (f : Footer) (size : Nat) : Bounds :=
  ⟨size,f.offset.val,f.indexLen.val,f.count.val,4⟩

def current (f : Footer) :=
  f.flags.val = [1,0,0] ∧ 1 ≤ f.count.val ∧ f.count.val ≤ 262144

def good (f : Footer) (size : Nat) : Prop :=
  f.offset.val ≤ Windows.limit ∧ f.indexLen.val = 1024 + 49*f.count.val ∧
  size = f.offset.val + f.indexLen.val + 64 ∧ current f

-- sharded WIRE-PACK-01..03. The frame reader checks the tighter limit
-- for whole files. Keep the two-tag omission as a negative control.
def limit (kind : Nat) := if kind = 2 then 1048576 else if kind = 3 then 262144
  else if kind = 4 then 4194304 else if kind = 5 then 65536 else 52428800

def twoKinds : PackKind → Nat → Prop
  | .tree, n => n = 1 ∨ n = 2
  | .data, n => 3 ≤ n ∧ n ≤ 5

def compatible (k : PackKind) (r : IndexBounds.Record) :=
  (match k with
   | .tree => r.kind = 1 ∨ r.kind = 2 ∨ r.kind = 6
   | .data => 3 ≤ r.kind ∧ r.kind ≤ 5) ∧
  3 ≤ r.packed ∧ r.plain ≤ limit r.kind

-- The directory is in BlobId order. The physical intervals, considered
-- in offset order, must be disjoint even if payload and ID orders differ.
def apart (r s : IndexBounds.Record) :=
  r.offset + r.packed ≤ s.offset ∨ s.offset + s.packed ≤ r.offset

instance (r s : IndexBounds.Record) : Decidable (apart r s) := by
  unfold apart
  infer_instance

instance (k : PackKind) (r : IndexBounds.Record) : Decidable (compatible k r) := by
  cases k <;> simp only [compatible] <;> infer_instance

theorem limits {f : Footer} {size : Nat} (h : good f size) :
    f.indexLen.val ≤ 12846080 ∧ size ≤ 147063872 ∧ recognized (header f size) := by
  unfold good current Windows.limit at h
  simp only [recognized,header,directory]
  omega

structure Body where
  data : Bytes
  ids : List Id
  rows : List IndexBounds.Record
  footer : Footer

def directoryBytes (p : Body) := index p.ids p.rows
def footerBytes (p : Body) := (fields p.footer).flatten
def bytes (p : Body) := p.data ++ directoryBytes p ++ footerBytes p

structure Valid (digest : Bytes → Block 32) (p : Body) : Prop where
  shape : good p.footer (bytes p).length
  atIndex : p.footer.offset.val = p.data.length
  count : p.footer.count.val = p.ids.length
  parallel : p.rows.length = p.ids.length
  sorted : p.ids.Pairwise before
  records : ∀ r, r ∈ p.rows → checked (header p.footer (bytes p).length) r
  tags : ∀ r ∈ p.rows, compatible p.footer.kind r
  separated : p.rows.Pairwise apart
  binds : p.footer.digest = digest (p.data ++ directoryBytes p)

variable {d : Bytes → Block 32} {p : Body}

theorem capped (v : Valid d p) :
    p.ids.length ≤ 262144 ∧ p.footer.indexLen.val ≤ 12846080 ∧ (bytes p).length ≤ 147063872 := by
  rw [←v.count]
  have h := limits v.shape
  exact ⟨v.shape.2.2.2.2.2,h.1,h.2.1⟩

theorem rejectOverlap {a b : IndexBounds.Record}
    (v : Valid d p) (schedule : p.rows = xs ++ a :: ys ++ b :: zs) :
    a.offset + a.packed ≤ b.offset ∨ b.offset + b.packed ≤ a.offset := by
  have separate := v.separated
  rw [schedule] at separate
  exact (List.pairwise_append.mp separate).2.2 a (by simp) b (by simp)

theorem chunkCap (v : Valid d p) (member : r ∈ p.rows) (chunk : r.kind = 4) :
    r.plain ≤ 4194304 := by simpa [chunk,limit] using (v.tags r member).2.2

theorem lane (v : Valid d p) (inside : r ∈ p.rows) :
    (p.footer.kind = .tree → r.kind = 1 ∨ r.kind = 2 ∨ r.kind = 6) ∧
    (p.footer.kind = .data → 3 ≤ r.kind ∧ r.kind ≤ 5) ∧
    (r.kind = 3 → r.plain ≤ 262144) := by
  have tags := v.tags r inside
  constructor
  · intro h
    simpa [h,compatible] using tags.1
  constructor
  · intro h
    simpa [h,compatible] using tags.1
  · intro h
    simpa [h,limit] using tags.2.2

theorem omittedHeader : compatible .tree ⟨0,4,1,6⟩ ∧ ¬ twoKinds .tree 6 := by
  simp [compatible,limit,twoKinds]

theorem noRevision (all : ∀ r ∈ p.rows, twoKinds .tree r.kind)
    (has : ∃ r ∈ p.rows, r.kind = 6) : False := by
  obtain ⟨r,inPack,tag⟩ := has
  simpa [tag,twoKinds] using all r inPack

theorem lengths (v : Valid d p) :
    (directoryBytes p).length = p.footer.indexLen.val ∧ (footerBytes p).length = 64 := by
  constructor
  · rw [directoryBytes,indexSize v.parallel,← v.count,v.shape.2.1,directory]
  · exact footerSize ((parsesIff _ p.footer).mpr rfl)

theorem catalogRead (v : Valid d p) :
    Range.get (bytes p) p.footer.offset.val (p.footer.indexLen.val + 64) =
      directoryBytes p ++ footerBytes p := by
  have len : p.footer.indexLen.val + 64 = (directoryBytes p ++ footerBytes p).length := by
    rw [List.length_append,(lengths v).1,(lengths v).2]
  rw [bytes,List.append_assoc,v.atIndex,len,Range.get,List.drop_left,List.take_length]

theorem inspect (v : Valid d p) :
    let n := (bytes p).length
    parses (Range.get (bytes p) (n - 64) 64) p.footer ∧
    Range.get (bytes p) p.footer.offset.val p.footer.indexLen.val = directoryBytes p ∧
    p.footer.digest = d ((bytes p).take (n - 64)) := by
  have endAt : (bytes p).length - 64 = (p.data ++ directoryBytes p).length := by
    rw [bytes,List.length_append,(lengths v).2,Nat.add_sub_cancel]
  dsimp only
  rw [endAt,bytes,Range.get,List.drop_left,List.take_of_length_le (Nat.le_of_eq (lengths v).2),
    List.take_left,v.atIndex,← (lengths v).1,Range.exactFrame]
  exact ⟨(parsesIff _ _).mpr rfl,rfl,v.binds⟩

theorem safeFrame (v : Valid d p) {r : IndexBounds.Record} (inRows : r ∈ p.rows) :
    0 < r.packed ∧ r.offset + r.packed ≤ p.data.length ∧
    Range.get (bytes p) r.offset r.packed = Range.get p.data r.offset r.packed ∧
    (Range.get (bytes p) r.offset r.packed).length = r.packed ∧
    ∀ x, r.offset ≤ x → x < r.offset + r.packed → x / Windows.width < 8 := by
  have head := (limits v.shape).2.2
  have valid := v.records r inRows
  have bound : r.offset + r.packed ≤ p.data.length :=
    Nat.le_trans (safeSum head valid).2.2.1 (Nat.le_of_eq v.atIndex)
  refine ⟨valid.1,bound,?_,readSize head valid (bytes p) rfl,?_⟩
  · rw [bytes,List.append_assoc,Range.get,List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  · intro x _ lt
    exact Windows.slotBound v.shape.1 (Nat.lt_of_lt_of_le lt (safeSum head valid).2.2.1)

theorem directoryChecks (v : Valid d p) :
    p.ids.Nodup ∧ ∀ i, i < 256 →
      (counts p.ids)[i]?.map readLE = some (upper p.ids i) := by
  have bound := p.footer.count.isLt
  rw [v.count] at bound
  exact ⟨unique v.sorted,fun _ h => word _ bound h⟩

-- A 128 MiB compressed payload cap alone does not ensure a small index.
-- This is a shape example, independent of realizability by a compressor.
theorem largeIndex :
    let n := 3000000
    n < 256^4 ∧ n ≤ Windows.limit ∧ Windows.limit < directory 4 n := by decide

#print axioms limits
#print axioms capped
#print axioms rejectOverlap
#print axioms chunkCap
#print axioms lane
#print axioms omittedHeader
#print axioms noRevision
#print axioms lengths
#print axioms catalogRead
#print axioms inspect
#print axioms safeFrame
#print axioms directoryChecks
#print axioms largeIndex
end Wvn.PackFormat
