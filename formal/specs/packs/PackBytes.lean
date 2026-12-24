/- A mathematical, fixed-width byte relation for §3.1 item 2.
   Opaque flags and digest bytes do not imply authentication. -/
namespace Wvn.PackBytes
abbrev Octet := Fin 256
abbrev Bytes := List Octet
abbrev Block (n : Nat) := { xs : Bytes // xs.length = n }

def putLE : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => ⟨x % 256,Nat.mod_lt _ (by decide)⟩ :: putLE n (x / 256)

def readLE : Bytes → Nat
  | [] => 0
  | a :: xs => a.val + 256 * readLE xs

theorem putLength (n x : Nat) : (putLE n x).length = n := by
  induction n generalizing x <;> simp [putLE, *]

theorem readBound (xs : Bytes) : readLE xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [readLE,List.length_cons,Nat.pow_succ]
    have := a.isLt
    omega

theorem roundTrip {n x : Nat} (fits : x < 256^n) : readLE (putLE n x) = x := by
  induction n generalizing x with
  | zero =>
    simp [putLE,readLE]
    rw [Nat.pow_zero] at fits
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [putLE,readLE,ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr fits)]
    exact Nat.mod_add_div x 256

theorem canonical (xs : Bytes) : putLE xs.length (readLE xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,readLE,putLE,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.mod_eq_of_lt a.isLt,
      Nat.div_eq_of_lt a.isLt,Nat.zero_add,ih,Fin.eta]

-- Every field is present in full. An unconsumed suffix is also an error.
def split : List Nat → Bytes → Option (List Bytes)
  | [], bs => if bs = [] then some [] else none
  | n :: ns, bs => if n ≤ bs.length then
      (split ns (bs.drop n)).map ((bs.take n) :: ·) else none

theorem splitExact (widths : List Nat) (bs : Bytes) (fields : List Bytes) :
    split widths bs = some fields ↔ fields.map List.length = widths ∧ fields.flatten = bs := by
  induction widths generalizing bs fields with
  | nil =>
    cases fields <;> cases bs <;> simp [split]
  | cons n ns ih =>
    cases fields with
    | nil =>
      simp only [split]
      split <;> simp
    | cons f fs =>
      simp only [split,List.map_cons,List.cons.injEq,List.flatten_cons]
      constructor
      · intro h
        split at h
        · rename_i bound
          obtain ⟨tail,sub,eq⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain ⟨sizes,bytes⟩ := (ih _ _).mp sub
          exact ⟨⟨by rw [List.length_take,Nat.min_eq_left bound],sizes⟩,
            by rw [bytes,List.take_append_drop]⟩
        · contradiction
      · rintro ⟨⟨rfl,rfl⟩,rfl⟩
        rw [if_pos (by simp),List.take_left,List.drop_left,(ih _ _).mpr ⟨rfl,rfl⟩]
        rfl

theorem truncated {widths : List Nat} {bs : Bytes} (bad : bs.length ≠ widths.sum) :
    split widths bs = none := by
  cases h : split widths bs with
  | none => rfl
  | some fields =>
    obtain ⟨rfl,rfl⟩ := (splitExact _ _ _).mp h
    exact False.elim (bad List.length_flatten)

def magic : Bytes := [87,86,78,80,65,67,75,49]

#print axioms putLength
#print axioms readBound
#print axioms roundTrip
#print axioms canonical
#print axioms splitExact
#print axioms truncated

end Wvn.PackBytes
