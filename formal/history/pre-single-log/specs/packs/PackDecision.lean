import PackRecognition
/- §3.1. Independent cold reads, whole-object validation and clipped
   windows. The expected digest is an external, already computed value.
   This evaluator never infers it from the stored footer. -/
namespace Wvn.PackDecision
open PackFormat PackRecognition PackDirectory PackBytes IndexBounds

local instance (f : Footer) (n : Nat) : Decidable (good f n) := by
  unfold good current
  infer_instance

local instance (b : Bounds) (r : IndexBounds.Record) : Decidable (checked b r) := by
  unfold checked
  infer_instance

local instance (a b : Id) : Decidable (before a b) := by
  unfold before
  infer_instance

def footer (raw : Bytes) (total : Nat) :=
  (fromTail raw).filter fun f => decide (good f total ∧ (fields f).flatten = raw)

variable {total : Nat}

theorem footerIff : footer raw total = some f ↔ good f total ∧ parses raw f := by
  rw [footer,Option.filter_eq_some_iff,decide_eq_true_eq,←parsesIff]
  exact ⟨And.right,fun h => ⟨fromParsed h.2,h⟩⟩

def rowAt (f : Footer) (total : Nat) (bs : Bytes) :=
  (rowOf bs).filter fun r => decide (good f total ∧ checked (header f total) r ∧
    compatible f.kind r ∧ (row r).flatten = bs)

theorem rowIff : rowAt f total bs = some r ↔
    good f total ∧ checked (header f total) r ∧ compatible f.kind r ∧ (row r).flatten = bs := by
  rw [rowAt,Option.filter_eq_some_iff,decide_eq_true_eq]
  refine ⟨And.right,?_⟩
  rintro h
  exact ⟨h.2.2.2 ▸ recordRound (limits h.1).2.2 h.2.1,h⟩

theorem interval (ok : rowAt f total bs = some r) :
    bs.length = 17 ∧ r.offset + r.packed ≤ f.offset.val ∧ r.offset + r.packed < 2^64 := by
  obtain ⟨h,ch,_,rfl⟩ := rowIff.mp ok
  have shape := (limits h).2.2
  have safe := safeSum shape ch
  exact ⟨(rowRead shape ch).1,safe.2.2.1,safe.2.1⟩

def fanout (ids : List Id) (table : Bytes) :=
  decide (ids.length ≤ 262144 ∧ ids.Pairwise before ∧ (counts ids).flatten = table)

theorem fanoutIff : fanout ids table = true ↔
    ids.length ≤ 262144 ∧ ids.Pairwise before ∧ (counts ids).flatten = table := by
  simp only [fanout,decide_eq_true_eq]

theorem bucket (ok : fanout ids table = true) (i : Nat) (lt : i < 256) :
    table.length = 1024 ∧ (counts ids)[i]?.map readLE = some (upper ids i) := by
  obtain ⟨size,_,rfl⟩ := fanoutIff.mp ok
  exact ⟨fanoutSize ids,word _ (by omega) lt⟩

def pack (expected : Block 32) (raw : Bytes) :=
  (recognize (fun _ => expected) raw).isSome

theorem packIff : pack expected raw = true ↔ ∃ p,
    Valid (fun _ => expected) p ∧ bytes p = raw := by
  simp only [pack,Option.isSome_iff_exists,exactInput]

def range (payload slot : Nat) :=
  if payload ≤ Windows.limit ∧ slot < 8 ∧ Windows.width * slot < payload then
    some (Windows.width * slot,min Windows.width (payload - Windows.width*slot))
  else none

theorem clipped (ok : range payload slot = some (start,len)) :
    slot < 8 ∧ 0 < len ∧ len ≤ Windows.width ∧ start+len ≤ payload ∧
    ∀ raw, Range.get raw start len = provider raw payload slot := by
  unfold range at ok
  split at ok
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    have w : 0 < Windows.width := by decide
    exact ⟨h.2.1,by omega,by omega,by omega,fun _ => rfl⟩
  · contradiction

#print axioms footerIff
#print axioms rowIff
#print axioms interval
#print axioms fanoutIff
#print axioms bucket
#print axioms packIff
#print axioms clipped
end Wvn.PackDecision
