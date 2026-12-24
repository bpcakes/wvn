import StorageSafety

/- A kernel-checked path through the product prevents an empty-product
   proof. Reserve, put, publish a real root, retain it, compact to the
   other Pack, then restore and read the first Pack again. -/
namespace Wvn.Example
open Wvn Store Index
abbrev S := World Unit Bool
def edge (_ _ : Unit) : Prop := False
def stores (_ : Bool) (_ : Unit) : Prop := True
def first (p : Bool) := p = false
def second (p : Bool) := p = true
def no (_ : Unit) : Prop := False

def reserved : S := { empty with pending := fun p n => first p ∧ n = 0 }
def written : S :=
  { reserved with bytes := first, confirmed := reserved.pending }
def published : S :=
  { empty with bytes := first, idx := publish empty.idx edge stores no () first no }
def backup : S := { published with retained := fun i => i = snapshot published }
def marked : S := { backup with idx := mark backup.idx edge stores 2 first }
def queued : S := { marked with pending := fun p n => second p ∧ n = 1 }
def ready : S := { queued with bytes := fun _ => True, confirmed := queued.pending }
def replaced : S :=
  { marked with bytes := fun _ => True, idx := swap marked.idx second }

theorem submitted : History edge stores published := by
  have a : History edge stores reserved := by
    refine .next .start (.normal (.hold _) ?_ (fun _ h => False.elim h))
    intro p
    cases p
    · simpa [key, reserved, empty, first] using
        (Physical.Move.reserve (c := key (empty : S) false) 0 (fun h => h))
    · simp [key, reserved, empty, first]
      exact .hold _
  have b : History edge stores written := by
    refine .next a (.normal (.hold _) ?_ (fun _ h => False.elim h))
    intro p
    cases p
    · simpa [key, written, reserved, first, empty] using
        (Physical.Move.put (c := key reserved false) 0 ⟨rfl, rfl⟩)
    · simp [key, written, reserved, first]
      exact .hold _
  refine .next b (.normal (.commit no () first no (fun _ h => False.elim h)
    (fun _ h => False.elim h) (fun _ _ => ⟨false, .inr rfl, True.intro⟩))
    ?_ (fun _ h => False.elim h))
  intro p
  cases p
  · simpa [key, written, published, reserved, first, empty, publish, extend, clean,
      Physical.release, funext_iff] using
      (Physical.Move.activate (c := key written false) 0 ⟨rfl, rfl⟩)
  · simp [key, written, published, reserved, first, empty, publish, extend, clean]
    exact .hold _

theorem saved : History edge stores backup := by
  refine .next submitted (.normal (.hold _) ?_ (fun _ h => .inr h))
  intro p
  cases p
  · simpa [key, backup, snapshot, published, empty, publish, extend, first, clean] using
      (Physical.Move.pin (c := key published false) (.inr rfl))
  · simp [key, backup, snapshot, published, empty, publish, extend, first, clean]
    exact .hold _

theorem compacted : History edge stores replaced := by
  have a : History edge stores marked := by
    exact .next saved (.normal (.beginPlan 2 first rfl (fun _ h => .inr h))
      (fun _ => .hold _) (fun _ h => .inl h))
  have b : History edge stores queued := by
    refine .next a (.normal (.hold _) ?_ (fun _ h => .inl h))
    intro p
    cases p
    · simp [key, queued, marked, backup, published, empty, second]
      exact .hold _
    · simpa [key, queued, marked, backup, published, empty, second] using
        (Physical.Move.reserve (c := key marked true) 1 (fun h => h))
  have c : History edge stores ready := by
    refine .next b (.normal (.hold _) ?_ (fun _ h => .inl h))
    intro p
    cases p
    · simp [key, ready, queued, marked, backup, published, empty, second, first]
      exact .hold _
    · simpa [key, ready, queued, marked, backup, published, empty, second] using
        (Physical.Move.put (c := key queued true) 1 ⟨rfl, rfl⟩)
  have valid : ValidSwap stores ready.idx 2 second := by
    refine ⟨rfl, ?_, fun _ _ => ⟨true, rfl, True.intro⟩, ?_⟩
    · rintro p rfl h
      cases h
    · exact fun _ h => h.2.2 ⟨true, rfl, True.intro⟩
  refine .next c (.normal (.finish 2 second valid) ?_ (fun _ h => .inl h))
  intro p
  cases p
  · simpa [key, replaced, ready, queued, marked, backup, published, first, second,
      empty, swap, extend, mark, publish, clean] using
      (Physical.Move.retire (c := key ready false))
  · simpa [key, replaced, ready, queued, marked, backup, published, first, second,
      empty, swap, extend, mark, publish, clean, Physical.release, funext_iff] using
      (Physical.Move.activate (c := key ready true) 1 ⟨rfl, rfl⟩)

theorem readOld :
    ¬replaced.idx.active false ∧
    ReadableAt stores (restore replaced (snapshot published)) () := by
  refine ⟨fun h => h.2 rfl, ?_⟩
  exact readable (.next compacted (.load (i := snapshot published) rfl))
    (.inl ⟨(), .inr rfl, .root⟩)

#print axioms saved
#print axioms submitted
#print axioms compacted
#print axioms readOld
end Wvn.Example
