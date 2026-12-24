import LogSchemas
import SequenceOrder

/- PS-PROJ-07. A rejected tag 19 never becomes a stutter. Count and
   order are preserved by filtering an accepted sequence of mixed slots.
   The selector check is the restriction of PS-MUT-00 to these slots. -/
namespace Wvn.FrameProjection
open WireCbor (Data)
open SequenceWire SequenceFold SequenceOrder LogSchemas

def events (p : Parts) := p.entries.filterMap SequenceWire.parse

def distinct (xs : List Event) : Bool :=
  ((xs.map (fun x => access x [])).Pairwise
    (fun a b => FrameIndependence.independent a b = true) : Prop) |> decide

theorem isolated (h : distinct xs = true) : xs.Pairwise separate :=
  filtered (grants := fun _ => []) (of_decide_eq_true h)

theorem snapshotGuard (h : distinct xs = true) :
    (∃ t, SequenceFold.replay s xs = some t) ↔ ∀ e ∈ xs, allowed s e :=
  snapshot (isolated h)

theorem shape (h : inspect e = some n) :
    ∃ s v, e = .array [s,.nat n,v] := by
  unfold inspect at h
  split at h
  · rename_i s n v
    simp only [guard,bind,pure,failure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,eq⟩ := h
    exact ⟨s,v,by grind⟩
  · contradiction

theorem other (ne : n ≠ 19) : SequenceWire.parse (.array [s,.nat n,v]) = none := by
  unfold SequenceWire.parse
  split <;> first | rfl | grind

theorem acceptedSlot (h : inspect e = some n) :
    (n = 19 ∧ ∃ x, SequenceWire.parse e = some x ∧ valid x = true) ∨
      (n ≠ 19 ∧ SequenceWire.parse e = none) := by
  obtain ⟨s,v,rfl⟩ := shape h
  by_cases eq : n = 19
  · subst n; exact .inl (sequence h)
  · exact .inr ⟨eq,other eq⟩

theorem projection {es : List Data} {tags : List Nat} (h : es.mapM inspect = some tags) :
    (es.filterMap SequenceWire.parse).length = tags.count 19 ∧
      ∀ e ∈ es.filterMap SequenceWire.parse, valid e = true := by
  induction es generalizing tags with
  | nil => simp at h; simp [h]
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨n,head,tail,good,rfl⟩ := h
    obtain ⟨count,all⟩ := ih good
    rcases acceptedSlot head with ⟨rfl,x,hx,valid⟩ | ⟨ne,none⟩
    · simp only [List.filterMap_cons,hx,List.length_cons,count,List.count_cons_self]
      exact ⟨trivial,List.forall_mem_cons.mpr ⟨valid,all⟩⟩
    · simp only [List.filterMap_cons,none,List.count_cons_of_ne ne]
      exact ⟨count,all⟩

theorem complete (h : parts raw = some p) :
    JournalCbor.encodeAt 32 p.wire = some raw ∧
    (events p).length = p.tags.count 19 ∧ ∀ e ∈ events p, valid e = true :=
  ⟨(RecordCbor.canonical (decodedParts h).1).1,projection (decodedParts h).2.2⟩

theorem noTag (h : parts raw = some p) (none : 19 ∉ p.tags) :
    SequenceFold.replay s (events p) = some s := by
  have z : (events p).length = 0 := (complete h).2.1.trans (List.count_eq_zero.mpr none)
  rw [List.eq_nil_of_length_eq_zero z]; rfl

theorem rejectRepeated (same : identity a = identity b) :
    distinct [a,b] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((List.pairwise_cons.mp (isolated ok)).1 b List.mem_cons_self).2 same

#print axioms isolated
#print axioms snapshotGuard
#print axioms shape
#print axioms other
#print axioms acceptedSlot
#print axioms projection
#print axioms complete
#print axioms noTag
#print axioms rejectRepeated

end Wvn.FrameProjection
