import RecordCbor
/- Equality of canonical record trees. Compare the full payload, including
   types, order, duplicate positions and original byte strings. -/
namespace Wvn.RecordEquality
open WireCbor (Data)

def pairwise (f : α → α → Bool) : List α → List α → Bool
  | [],[] => true
  | a::xs,b::ys => f a b && pairwise f xs ys
  | _,_ => false

theorem sameList {f : α → α → Bool} (one : ∀ a b, f a b = true → a = b)
    (yes : pairwise f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairwise]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp yes
      rw [one x y hit,ih rest]

theorem selfList {f : α → α → Bool} (all : ∀ a ∈ xs, f a a = true) :
    pairwise f xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairwise,Bool.and_eq_true]
    exact ⟨all x List.mem_cons_self,ih (fun a h => all a (List.mem_cons_of_mem _ h))⟩

def same : Nat → Data → Data → Bool
  | 0,_,_ => false
  | _+1,.nat a,.nat b | _+1,.neg a,.neg b => decide (a = b)
  | _+1,.flag a,.flag b => decide (a = b)
  | _+1,.null,.null => true
  | _+1,.text a,.text b => decide (a = b)
  | _+1,.bytes a,.bytes b => decide (a = b)
  | k+1,.array xs,.array ys => pairwise (same k) xs ys
  | k+1,.map xs,.map ys =>
    pairwise (fun a b => same k a.1 b.1 && same k a.2 b.2) xs ys
  | _,_,_ => false

theorem equal (ok : same n a b = true) : a = b := by
  induction n generalizing a b with
  | zero => contradiction
  | succ k ih =>
    cases a <;> cases b <;> simp [same] at ok <;> try simp [ok]
    · exact sameList (fun x y h => ih h) ok
    · apply sameList _ ok
      intro x y h
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact Prod.ext (ih l) (ih r)

theorem reflexive (wf : RecordCbor.wellText n a = true) : same n a a = true := by
  induction n generalizing a with
  | zero => contradiction
  | succ k ih =>
    cases a <;> simp [RecordCbor.wellText] at wf <;> try simp [same]
    · exact selfList (fun x hit => ih (wf x hit))
    · apply selfList
      intro x hit
      obtain ⟨l,r⟩ := wf x.1 x.2 hit
      exact Bool.and_eq_true_iff.mpr ⟨ih l,ih r⟩

def agrees (bs : ByteArray) (d : Data) :=
  (RecordCbor.decode bs).any (same 32 d)

theorem matchesIff : agrees bs d = true ↔ RecordCbor.decode bs = some d := by
  cases h : RecordCbor.decode bs with
  | none => simp [agrees,h]
  | some x =>
    simp only [agrees,h,Option.any_some,Option.some.injEq]
    exact ⟨fun ok => (equal ok).symm,fun eq => eq ▸ reflexive (RecordCbor.canonical h).2⟩

#print axioms sameList
#print axioms selfList
#print axioms equal
#print axioms reflexive
#print axioms matchesIff

end Wvn.RecordEquality
