import RestoreMaximum
import WireFields
/- sharded CORE-04 and sharded MUT-PUB-02. A fresh Pack identifier is required
   even for an attempt abandoned before any provider object exists.
   The allocation below is a candidate refinement, never an assumption
   that the published reserve footprint already advances a counter. -/
namespace Wvn.Incarnation
open JournalFrame

-- Expiry or installing a pre-reservation cut erases the only local row
-- in this example. There has been no PUT, hence no intent or completion.
structure View where
  generation : Nat
  pending : Option String
  object : Bool
  recorded : Bool

def erased (g : Nat) (_used : Bool) : View := ⟨g+1,none,false,false⟩

theorem pendingInsufficient (g : Nat) :
    ¬∃ seen : View → Bool, ∀ allocated : Bool, seen (erased g allocated) = allocated := by
  rintro ⟨read,eq⟩
  have bad : false = true := (eq false).symm.trans (eq true)
  contradiction

def alphabet := "0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList

def digit (i : Nat) := alphabet[i]?.getD '0'

theorem lookup (n : Fin 32) :
    WireFields.crockford (digit n.val) = true ∧ alphabet.idxOf (digit n.val) = n.val := by
  revert n
  set_option maxRecDepth 8192 in decide

def digits : Nat → Nat → List Char
  | 0,_ => []
  | k+1,n => digits k (n/32) ++ [digit (n%32)]

def number (xs : List Char) (base : Nat := 0) :=
  xs.foldl (fun x c => x*32 + alphabet.idxOf c) base

theorem width : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [digits,ih]

theorem valid {c : Char} (hit : c ∈ digits k n) : WireFields.crockford c = true := by
  induction k generalizing n with
  | zero => simp [digits] at hit
  | succ k ih =>
    simp [digits] at hit
    rcases hit with h|rfl
    · exact ih h
    · exact (lookup ⟨n%32,by omega⟩).1

theorem roundtrip (bound : n < 32^k) : number (digits k n) = n := by
  induction k generalizing n with
  | zero => simp at bound; subst n; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at bound
    have prev := ih (n := n/32) (by omega)
    rw [digits]
    unfold number at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,prev]
    have place := (lookup ⟨n%32,by omega⟩).2
    rw [place]
    simp
    omega

-- 13 characters per field. The first field uses at most 63 bits,
-- leaving two high zero bits in the 130-bit textual representation.
def encode (g n : Nat) := String.mk (digits 13 g ++ digits 13 n)

theorem shape : WireFields.ulid (encode g n) = true := by
  have same : (encode g n).toList = digits 13 g ++ digits 13 n := rfl
  simp only [WireFields.ulid,same,List.length_append,width,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,List.mem_append]
  exact ⟨True.intro,fun _ e => e.elim valid valid⟩

def decode (s : String) := (number (s.toList.take 13),number (s.toList.drop 13))

theorem recover (hg : g < maxSQL) (hn : n < maxSQL) : decode (encode g n) = (g,n) := by
  have bound : maxSQL < 32^13 := by decide
  have size := @width 13 g
  change (number ((digits 13 g ++ digits 13 n).take 13),
    number ((digits 13 g ++ digits 13 n).drop 13)) = (g,n)
  have cut : ∀ a b : List Char, a.length = 13 →
      (a ++ b).take 13 = a ∧ (a ++ b).drop 13 = b := by
    intro a b eq
    rw [←eq]
    simp
  rw [(cut _ _ size).1,(cut _ _ size).2,
    roundtrip (Nat.lt_trans hg bound),roundtrip (Nat.lt_trans hn bound)]

structure Cursor where
  gen : Nat
  high : Nat

def reserve (s : Cursor) : Option (Cursor × String) :=
  if 0 < s.gen ∧ s.gen < maxSQL ∧ s.high < maxSQL - 1 then
    some (⟨s.gen,s.high+1⟩,encode s.gen (s.high+1))
  else none

theorem issued (ok : reserve s = some (t,idName)) :
    t.gen = s.gen ∧ t.high = s.high+1 ∧ WireFields.ulid idName = true ∧
    decode idName = (t.gen,t.high) := by
  unfold reserve at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    exact ⟨rfl,rfl,shape,recover h.2.1 (by omega)⟩
  · contradiction

inductive Step : Cursor → Cursor → Prop where
  | stage {s t name} (ok : reserve s = some (t,name)) : Step s t
  | install {s : Cursor} {base fs gen}
      (next : RestoreMaximum.next base fs = some gen)
      (paid : s.gen ≤ base ∨ s.gen ∈ RestoreMaximum.generations fs) :
      Step s ⟨gen,0⟩
  | pause (s : Cursor) : Step s s

inductive Run (s : Cursor) : Cursor → Prop where
  | start : Run s s
  | next {t u} (h : Run s t) (ev : Step t u) : Run s u

theorem monotone (h : Run s t) : s.gen < t.gen ∨ s.gen = t.gen ∧ s.high ≤ t.high := by
  induction h with
  | start => exact .inr ⟨rfl,Nat.le_refl _⟩
  | @next t _ _ ev ih =>
    cases ev with
    | stage ok => have := issued ok; omega
    | install next paid =>
      rename_i base fs gen
      have bound := RestoreMaximum.upper.mp
        (Nat.le_refl (RestoreMaximum.peak base (RestoreMaximum.generations fs)))
      have eq := (RestoreMaximum.nextExact.mp next).1
      have before : t.gen < gen := by
        rcases paid with old | present
        · omega
        · have := bound.2 t.gen present
          omega
      exact .inl (show s.gen < gen by omega)
    | pause => exact ih

theorem neverReuse (first : reserve s = some (t,a)) (later : Run t u)
    (second : reserve u = some (v,b)) : a ≠ b := by
  intro same
  have eq := congrArg decode same
  rw [(issued first).2.2.2,(issued second).2.2.2] at eq
  have := monotone later
  have := (issued second).1
  have := (issued second).2.1
  have := Prod.mk.inj eq
  omega

#print axioms pendingInsufficient
#print axioms lookup
#print axioms width
#print axioms valid
#print axioms roundtrip
#print axioms shape
#print axioms recover
#print axioms issued
#print axioms monotone
#print axioms neverReuse
end Wvn.Incarnation
