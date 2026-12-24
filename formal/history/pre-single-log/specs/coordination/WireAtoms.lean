/- Lossless symbols for the finite projections. The two sorts are kept
   separate. These numbers never go on the wire or into SQLite. -/
namespace Wvn.WireAtoms

def digits (radix : Nat) (digit : α → Nat) (xs : List α) :=
  xs.reverse.foldl (fun n x => 1 + digit x + radix*n) 0

theorem nil (r : Nat) (digit : α → Nat) : digits r digit [] = 0 := rfl
theorem cons (r : Nat) (digit : α → Nat) (x : α) (xs : List α) :
    digits r digit (x :: xs) = 1 + digit x + r * digits r digit xs := by
  simp [digits]

theorem faithful (digit : α → Nat) (inject : ∀ a b, digit a = digit b → a = b)
    (bound : ∀ x, digit x < r) (xs ys : List α) :
    digits r digit xs = digits r digit ys → xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [nil,cons] <;> omega
  | cons x xs ih =>
    cases ys with
    | nil => simp [nil,cons]
    | cons y ys =>
      intro h
      simp only [cons] at h
      have bx := bound x
      have by' := bound y
      have eq : digits r digit xs = digits r digit ys := by
        rcases Nat.lt_trichotomy (digits r digit xs) (digits r digit ys) with lt|eq|gt
        · have step := Nat.mul_le_mul_left r lt
          rw [Nat.mul_succ] at step
          omega
        · exact eq
        · have step := Nat.mul_le_mul_left r gt
          rw [Nat.mul_succ] at step
          omega
      rw [eq] at h
      rw [ih ys eq,inject x y (by omega)]

def name (s : String) := digits (2^32) Char.toNat s.toList
def octets (b : ByteArray) := digits (2^8) UInt8.toNat b.data.toList

theorem names (a b : String) (h : name a = name b) : a = b := by
  apply String.ext
  exact faithful (r := 2^32) Char.toNat (by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ ok
    have := UInt32.toNat_inj.mp (show x.toNat = y.toNat from ok)
    subst y; rfl) (fun c => c.val.toNat_lt) a.toList b.toList h

theorem bytes (a b : ByteArray) (h : octets a = octets b) : a = b :=
  ByteArray.ext (Array.toList_inj.mp (faithful (r := 2^8) UInt8.toNat
    (fun _ _ => UInt8.toNat_inj.mp) UInt8.toNat_lt _ _ h))

#print axioms nil
#print axioms cons
#print axioms faithful
#print axioms names
#print axioms bytes
end Wvn.WireAtoms
