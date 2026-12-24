import PackBytes
namespace Wvn.PackRecognition
open PackBytes

variable {A : Type}

def vector (width count : Nat) (one : Bytes → Option A) (xs : Bytes) :=
  (split (List.replicate count width) xs).bind (List.mapM one)

theorem entries (encode : A → Bytes) (one : Bytes → Option A) (w : Nat) (items : List A)
    (sizes : ∀ a, a ∈ items → (encode a).length = w)
    (reads : ∀ a, a ∈ items → one (encode a) = some a) :
    (items.map encode).map List.length = List.replicate items.length w ∧
    (items.map encode).mapM one = some items := by
  induction items with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨h,e⟩ := ih (fun x m => sizes _ (.tail a m)) (fun x m => reads _ (.tail a m))
    simp only [List.map_cons,List.length_cons,List.replicate_succ,sizes a (.head _),h,
      List.mapM_cons,reads a (.head _),e]
    exact ⟨True.intro,rfl⟩

theorem vectorRound (encode : A → Bytes) (one : Bytes → Option A) (w : Nat) (items : List A)
    (sizes : ∀ a, a ∈ items → (encode a).length = w)
    (reads : ∀ a, a ∈ items → one (encode a) = some a) :
    vector w items.length one (items.map encode).flatten = some items := by
  obtain ⟨widths,back⟩ := entries encode one w items sizes reads
  rw [vector,(splitExact _ _ _).mpr ⟨widths,rfl⟩]
  exact back

#print axioms entries
#print axioms vectorRound

end Wvn.PackRecognition
