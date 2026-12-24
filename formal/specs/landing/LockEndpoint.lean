import TargetNames

/- PS-WIRE-POL-01. Use the same UTF-8 byte lengths as tstr bounds,
   with canonical decimal digits and no leading zeros. A colon in a
   name, source URI, version, path or pin needs no extra escaping. -/
namespace Wvn.LockEndpoint
open TargetNames (asText removeLeft recover parseDecimal decimal)

inductive Value where
  | workspace (name ver manifest : String)
  | dependency (name ver uri pin : String)
  deriving DecidableEq

def field (s tail : String) := toString s.toUTF8.size ++ ":" ++ s ++ ":" ++ tail

def identifier : Value → String
  | .workspace n v p => "local:" ++ field n (field v p)
  | .dependency n v u p => "ext:" ++ field n (field v (field u p))

theorem digit (small : i < 10) : ':' ≠ i.digitChar := by
  have k : ∀ a : Fin 10, ':' ≠ a.val.digitChar := by decide
  exact k ⟨i,small⟩

theorem digits (fuel n : Nat) (empty : ':' ∉ tail) :
    ':' ∉ Nat.toDigitsCore 10 fuel n tail := by
  induction fuel generalizing n tail with
  | zero => simpa [Nat.toDigitsCore]
  | succ k ih =>
    rw [Nat.toDigitsCore]
    have h : ':' ∉ (n % 10).digitChar :: tail :=
      fun x => (List.mem_cons.mp x).elim (digit (Nat.mod_lt n (by decide))) empty
    split
    · exact h
    · exact ih _ h

theorem noColon (n : Nat) : ':' ∉ (toString n).toList :=
  digits (n+1) n (List.not_mem_nil)

theorem splitNumber {xs ys a b : List Char} (one : ':' ∉ xs) (two : ':' ∉ ys)
    (equal : xs ++ ':' :: a = ys ++ ':' :: b) : xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using equal
    | cons h t => simp at equal; simp [← equal.1] at two
  | cons h xs ih =>
    cases ys with
    | nil => simp at equal; simp [equal.1] at one
    | cons k ys =>
      simp only [List.mem_cons,not_or] at one two
      simp only [List.cons_append,List.cons.injEq] at equal
      obtain ⟨rfl,rfl⟩ := ih one.2 two.2 equal.2
      simp [equal.1]

def width := String.utf8ByteSize.go

theorem longer (h : Char) (t : List Char) : 0 < width (h::t) := by
  simp only [width,String.utf8ByteSize.go]
  have pos : 0 < h.utf8Size := by unfold Char.utf8Size; dsimp; split <;> first | decide | split <;> first | decide | split <;> decide
  omega

theorem splitText {xs ys a b : List Char} (equal : xs ++ a = ys ++ b) (size : width xs = width ys) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using equal
    | cons h t => exact False.elim (Nat.ne_of_lt (longer h t) size)
  | cons h t ih =>
    cases ys with
    | nil => exact False.elim (Nat.ne_of_lt (longer h t) size.symm)
    | cons k ys =>
      simp only [List.cons_append,List.cons.injEq] at equal
      cases equal.1
      simp only [width,String.utf8ByteSize.go,Nat.add_right_cancel_iff] at size
      obtain ⟨rfl,rfl⟩ := ih equal.2 size
      exact ⟨rfl,rfl⟩

theorem exactLength (s : String) : width s.toList = s.toUTF8.size := by
  rw [String.size_toUTF8]
  cases s
  rfl

theorem uniqueField (eq : field x a = field y b) : x = y ∧ a = b := by
  have same := congrArg String.toList eq
  simp only [field,asText,List.append_assoc] at same
  obtain ⟨length,body⟩ := splitNumber (a := x.toList ++ ':' :: a.toList)
    (b := y.toList ++ ':' :: b.toList) (noColon x.toUTF8.size) (noColon y.toUTF8.size) same
  have n := congrArg (fun t => decimal t 0) length
  simp only [parseDecimal] at n
  obtain ⟨first,tail⟩ := splitText body (by rwa [exactLength,exactLength])
  exact ⟨recover first,recover (List.cons.inj tail).2⟩

theorem injective (ok : identifier a = identifier b) : a = b := by
  cases a <;> cases b
  · obtain ⟨rfl,h⟩ := uniqueField (removeLeft ok)
    obtain ⟨rfl,rfl⟩ := uniqueField h
    rfl
  · exact False.elim ((by decide : some 'l' ≠ some 'e') (congrArg (fun s => s.toList.head?) ok))
  · exact False.elim ((by decide : some 'e' ≠ some 'l') (congrArg (fun s => s.toList.head?) ok))
  · obtain ⟨rfl,h⟩ := uniqueField (removeLeft ok)
    obtain ⟨rfl,q⟩ := uniqueField h
    obtain ⟨rfl,rfl⟩ := uniqueField q
    rfl

#print axioms digit
#print axioms digits
#print axioms noColon
#print axioms splitNumber
#print axioms longer
#print axioms splitText
#print axioms exactLength
#print axioms uniqueField
#print axioms injective

end Wvn.LockEndpoint
