import IndexBounds
/- A mathematical, fixed-width byte relation for §3.1 item 2.
   Opaque flags and digest bytes do not imply authentication. -/
namespace Wvn.PackBytes
open IndexBounds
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

inductive PackKind where
  | tree | data

def byteKind : PackKind → Octet
  | .tree => 1
  | .data => 2

def magic : Bytes := [87,86,78,80,65,67,75,49]
def footerWidths := [8,1,3,4,8,8,32]
def rowWidths := [8,4,4,1]

structure Footer where
  kind : PackKind
  flags : Block 3
  count : Fin (256^4)
  offset : Fin (256^8)
  indexLen : Fin (256^8)
  digest : Block 32

def fields (f : Footer) : List Bytes :=
  [magic,[byteKind f.kind],f.flags.val,putLE 4 f.count.val,
    putLE 8 f.offset.val,putLE 8 f.indexLen.val,f.digest.val]

def parses (bs : Bytes) (f : Footer) := split footerWidths bs = some (fields f)

theorem parsesIff (bs : Bytes) (f : Footer) :
    parses bs f ↔ (fields f).flatten = bs := by
  simp [parses,splitExact,fields,magic,footerWidths,putLength,f.flags.property,f.digest.property]

theorem footerSize {bs : Bytes} {f : Footer} (h : parses bs f) : bs.length = 64 := by
  obtain ⟨len,bytes⟩ := (splitExact _ _ _).mp h
  rw [← bytes,List.length_flatten,len]
  rfl

theorem validHeader {bs : Bytes} {f : Footer} (h : parses bs f) :
    bs.take 8 = magic ∧ ((bs.drop 8).take 1 = [1] ∨ (bs.drop 8).take 1 = [2]) := by
  rw [← (parsesIff _ _).mp h]
  cases f with
  | mk k _ _ _ _ _ => cases k <;> exact ⟨rfl,by first | exact Or.inl rfl | exact Or.inr rfl⟩

theorem uniqueNumeric {n x y : Nat} (a : x < 256^n) (b : y < 256^n)
    (same : putLE n x = putLE n y) : x = y := by
  simpa only [roundTrip a,roundTrip b] using congrArg readLE same

theorem uniqueFooter {bs : Bytes} {f g : Footer} (left : parses bs f) (right : parses bs g) :
    f = g := by
  have eq := Option.some.inj (left.symm.trans right : some (fields f) = some (fields g))
  cases f with
  | mk k v n o l d =>
    cases g with
    | mk k' v' n' o' l' d' =>
      simp only [fields,List.cons.injEq,true_and,and_true] at eq
      obtain ⟨h,hv,hn,ho,hl,hd⟩ := eq
      have hk : k = k' := by cases k <;> cases k' <;> first | rfl | contradiction
      have a := Subtype.ext hv
      have b := Fin.ext (uniqueNumeric n.isLt n'.isLt hn)
      have c := Fin.ext (uniqueNumeric o.isLt o'.isLt ho)
      have e := Fin.ext (uniqueNumeric l.isLt l'.isLt hl)
      have i := Subtype.ext hd
      cases hk; cases a; cases b; cases c; cases e; cases i
      rfl

def row (r : IndexBounds.Record) : List Bytes :=
  [putLE 8 r.offset,putLE 4 r.packed,putLE 4 r.plain,putLE 1 r.kind]

theorem rowRead {b : Bounds} {r : IndexBounds.Record} (header : recognized b)
    (valid : checked b r) :
    (row r).flatten.length = 17 ∧ split rowWidths (row r).flatten = some (row r) ∧
    (row r).map readLE = [r.offset,r.packed,r.plain,r.kind] := by
  have offset := (safeSum header valid).1
  rcases valid with ⟨_,packed,plain,kind,_⟩
  have ho : r.offset < 256^8 := offset
  have hp : r.packed < 256^4 := packed
  have hu : r.plain < 256^4 := plain
  have hk : r.kind < 256^1 := kind
  simp [row,splitExact,rowWidths,putLength,roundTrip ho,roundTrip hp,roundTrip hu,roundTrip hk]

#print axioms putLength
#print axioms readBound
#print axioms roundTrip
#print axioms canonical
#print axioms splitExact
#print axioms truncated
#print axioms parsesIff
#print axioms footerSize
#print axioms validHeader
#print axioms uniqueNumeric
#print axioms uniqueFooter
#print axioms rowRead
end Wvn.PackBytes
