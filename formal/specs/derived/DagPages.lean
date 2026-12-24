import DerivedBounds

/- PS-WIRE-DER-01. A distinct base plus all 64 parent_revisions
   can require 65 slots. Keep the 64-slot wire row. When needed this
   proposed convention emits a second adjacent row with the identical
   endpoints and head, and concatenates the two parent lists in order.
   The companion does not specify that convention. -/
namespace Wvn.DagPages
open DagSlots

def pieces (s : Segment) : List Segment :=
  if s.parents.length ≤ 64 then [s] else
    [{s with parents := s.parents.take 64},{s with parents := s.parents.drop 64}]

def wire (vs : List Vertex) := (compress vs).flatMap pieces

theorem count (s : Segment) : (pieces s).length = if s.parents.length ≤ 64 then 1 else 2 := by
  unfold pieces
  split <;> rfl

theorem rank (s : Segment) : (pieces s).flatMap Segment.parents = s.parents := by
  unfold pieces
  split <;> simp

theorem piece (mem : t ∈ pieces s) (cap : s.parents.length ≤ 65) :
    t.low = s.low ∧ t.high = s.high ∧ t.head = s.head ∧ t.parents.length ≤ 64 ∧
      ∀ p ∈ t.parents, p ∈ s.parents := by
  unfold pieces at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst t
    exact ⟨rfl,rfl,rfl,by assumption,fun _ h => h⟩
  · simp at mem
    rcases mem with rfl|rfl
    · exact ⟨rfl,rfl,rfl,by simp; omega,fun _ h => List.mem_of_mem_take h⟩
    · exact ⟨rfl,rfl,rfl,by simp; omega,fun _ h => List.mem_of_mem_drop h⟩

theorem layout (good : ordered vs = true) (mem : t ∈ wire vs) :
    t.low ≤ t.high ∧ t.high < vs.length ∧ t.parents.length ≤ 64 ∧
      ∀ p ∈ t.parents, p < t.low := by
  obtain ⟨s,m,k⟩ := List.mem_flatMap.mp mem
  obtain ⟨lo,hi,cap,all⟩ := DagSlots.layout good _ m
  obtain ⟨low,high,_,len,inc⟩ := piece k cap
  rw [low,high]
  exact ⟨lo,hi,len,fun p h => all p (inc p h)⟩

theorem readPieces (s : Segment) : DagSlots.read (pieces s) i j ↔ edge s i j := by
  unfold pieces
  split
  · simp [DagSlots.read]
  · have eq : j ∈ s.parents.take 64 ∨ j ∈ s.parents.drop 64 ↔ j ∈ s.parents := by
      rw [← List.mem_append,List.take_append_drop]
    simp [DagSlots.read,edge]
    grind

theorem contains (vs : List Vertex) : DagSlots.read (wire vs) i j ↔ parent vs i j := by
  rw [← exactEdges]
  constructor
  · rintro ⟨s,m,edge⟩
    obtain ⟨t,mt,occ⟩ := List.mem_flatMap.mp m
    exact ⟨t,mt,(readPieces _).mp ⟨s,occ,edge⟩⟩
  · rintro ⟨s,m,edge⟩
    obtain ⟨t,mt,occ⟩ := (readPieces _).mpr edge
    exact ⟨t,List.mem_flatMap.mpr ⟨s,m,mt⟩,occ⟩

theorem exact (vs : List Vertex) : DagSlots.read (wire vs) = parent vs :=
  funext fun _ => funext fun _ => propext (contains vs)

theorem tooWide {s : Segment} (single : s.parents = ParentRank.rank (some 64) (List.range 64)) :
    ¬s.parents.length ≤ 64 ∧ (pieces s).length = 2 := by
  have large := ParentRank.extraBase.2
  rw [count,single,large]
  decide

#print axioms count
#print axioms rank
#print axioms piece
#print axioms layout
#print axioms readPieces
#print axioms contains
#print axioms exact
#print axioms tooWide

end Wvn.DagPages
