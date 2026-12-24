import Unicode17
/- An executable NFC and default simple-fold instance for sharded CORE-04.
   NFC is tested on the original sequence. Keep raw names for identity. -/
namespace Wvn.UnicodePath
open Unicode17

def scalar (xs : Table) (k fallback : Nat) : Nat :=
  match lookup xs k with
  | some (_, [n]) => n
  | _ => fallback

def degree (n : Nat) : Nat := if n < 768 then 0 else scalar classes n 0

def simple (n : Nat) : Nat :=
  if n < 128 then (if 65 ≤ n ∧ n < 91 then n+32 else n) else scalar folded n n

def fold (s : String) : String := s.map fun c => Char.ofNat (simple c.toNat)

def expand (c : Nat) : List Nat :=
  if c < 128 then [c]
  else if 0xAC00 ≤ c ∧ c < 0xAC00 + 11172 then
    let i := c - 0xAC00
    [0x1100 + i / 588, 0x1161 + (i % 588) / 28] ++
      (if i % 28 = 0 then [] else [0x11A7 + i % 28])
  else match lookup expanded c with
    | none => [c]
    | some (_,xs) => xs

def composePair (a b : Nat) : Option Nat :=
  if 0x1100 ≤ a ∧ a < 0x1100 + 19 ∧ 0x1161 ≤ b ∧ b < 0x1161 + 21 then
    some (0xAC00 + ((a - 0x1100)*21 + (b - 0x1161))*28)
  else if 0xAC00 ≤ a ∧ a < 0xAC00 + 11172 ∧ (a - 0xAC00) % 28 = 0 ∧
          0x11A7 < b ∧ b < 0x11A7 + 28 then some (a + (b - 0x11A7))
  else match lookup joined (pair a b) with
    | some (_, [c]) => some c
    | _ => none

-- Stable sorting between starters preserves equal combining classes.
def insertMark (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if degree y ≤ degree x then x :: y :: ys else y :: insertMark x ys

def reorder (acc : List Nat) (x : Nat) :=
  if degree x = 0 then x::acc else insertMark x acc

structure Run where
  doneRev : List Nat
  first : Option Nat
  marksRev : List Nat
  lastDegree : Nat

def Run.flush (r : Run) := r.marksRev ++ r.first.toList ++ r.doneRev

def step (r : Run) (c : Nat) : Run :=
  let d := degree c
  let next := if r.lastDegree = 0 ∨ r.lastDegree < d then
      r.first.bind (fun x => composePair x c) else none
  match next with
  | some x => {r with first := some x}
  | none => if d = 0 then ⟨r.flush,some c,[],0⟩
            else {r with marksRev := c :: r.marksRev, lastDegree := d}

def nfc (xs : List Nat) :=
  let decomposed := ((xs.flatMap expand).foldl reorder []).reverse
  (decomposed.foldl step ⟨[],none,[],0⟩).flush.reverse

def codes (s : String) := s.toList.map Char.toNat

def canonical (s : String) := decide (nfc (codes s) = codes s)

theorem exact : canonical s = true ↔ nfc (codes s) = codes s := by simp [canonical]

theorem asciiFold (lo : 65 ≤ n) (hi : n < 91) : simple n = n+32 := by
  simp [simple,lo,hi,show n < 128 by omega]

theorem blocked (h : 0 < r.lastDegree) (bound : degree c ≤ r.lastDegree)
    (nonstarter : degree c ≠ 0) :
    (step r c).first = r.first ∧ (step r c).marksRev = c :: r.marksRev := by
  simp [step,nonstarter,Nat.not_lt.mpr bound,show r.lastDegree ≠ 0 by omega]

theorem asciiNormal (x : Nat) (hi : x < 128) : nfc [x] = [x] := by
  simp [nfc,expand,hi,step,reorder,degree,Run.flush,show x < 768 by omega]

#print axioms exact
#print axioms asciiFold
#print axioms blocked
#print axioms asciiNormal
end Wvn.UnicodePath
