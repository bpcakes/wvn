/-
§3.1. Exact range semantics on lists, including arbitrary binary frame
contents and trailing index bytes. Offsets here are mathematical naturals.
Decoders must reject overflow and out-of-bounds sums before narrowing.
-/
namespace Wvn.Range
variable {B F : Type}

def get (bytes : List B) (offset count : Nat) := (bytes.drop offset).take count

theorem exactFrame (before payload after : List B) :
    get (before ++ payload ++ after) before.length payload.length = payload := by
  simp [get, List.append_assoc]

-- A .widx row points into the packed data, even when arbitrary metadata
-- follows that data. Sort order of the rows is irrelevant to membership.
def rows (encode : F → List B) (offset : Nat) : List F → List (F × Nat × Nat)
  | [] => []
  | a :: xs => (a, offset, (encode a).length) ::
      rows encode (offset + (encode a).length) xs

theorem rowSound (encode : F → List B) (xs : List F) (before after : List B)
    {f : F} {o n : Nat} (listed : (f,o,n) ∈ rows encode before.length xs) :
    get (before ++ xs.flatMap encode ++ after) o n = encode f ∧
    o + n ≤ before.length + (xs.flatMap encode).length := by
  induction xs generalizing before with
  | nil => simp [rows] at listed
  | cons a xs ih =>
    simp only [rows, List.mem_cons, Prod.mk.injEq] at listed
    rcases listed with ⟨rfl, rfl, rfl⟩ | tail
    · simp [get, List.append_assoc]
    · have h := ih (before ++ encode a) (by simpa using tail)
      simpa [List.append_assoc, Nat.add_assoc] using h

theorem rowTotal (encode : F → List B) (xs : List F) (offset : Nat)
    {f : F} (member : f ∈ xs) :
    ∃ o, (f,o,(encode f).length) ∈ rows encode offset xs := by
  induction xs generalizing offset with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst a
      exact ⟨offset, .head _⟩
    · obtain ⟨o, h⟩ := ih (offset + (encode a).length) tail
      exact ⟨o, .tail _ h⟩

theorem roundTrip (encode : F → List B) (decode : List B → Option F)
    (codec : ∀ f, decode (encode f) = some f)
    (xs : List F) (footer : List B) {f : F} (member : f ∈ xs) :
    ∃ o n, (f,o,n) ∈ rows encode 0 xs ∧
      decode (get (xs.flatMap encode ++ footer) o n) = some f := by
  obtain ⟨o, row⟩ := rowTotal encode xs 0 member
  have slice := (rowSound encode xs [] footer row).1
  refine ⟨o, _, row, ?_⟩
  rw [← codec f]
  exact congrArg decode slice

theorem coalescing (before gap payload extra after : List B) :
    get (get (before ++ (gap ++ payload ++ extra) ++ after)
      before.length (gap ++ payload ++ extra).length) gap.length payload.length =
    get (before ++ gap ++ payload ++ (extra ++ after))
      (before ++ gap).length payload.length := by
  rw [exactFrame, exactFrame, exactFrame]

-- The ordered chunk manifest can repeat a physical chunk.
theorem reconstruct {C : Type} (ids : List C) (chunks fetch : C → List B)
    (verified : ∀ c, c ∈ ids → fetch c = chunks c) :
    ids.flatMap fetch = ids.flatMap chunks := by
  induction ids with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, verified a (.head _),
      ih (fun c h => verified c (.tail _ h))]

-- Coalesced transport to the daemon never authorizes emitting a gap.
def project (authorized : F → Bool) (frames : List F) := frames.filter authorized

theorem projection (allowed : F → Bool) (frames : List F) (f : F) :
    f ∈ project allowed frames ↔ f ∈ frames ∧ allowed f = true :=
  List.mem_filter

#print axioms exactFrame
#print axioms rowSound
#print axioms rowTotal
#print axioms roundTrip
#print axioms coalescing
#print axioms reconstruct
#print axioms projection
end Wvn.Range
