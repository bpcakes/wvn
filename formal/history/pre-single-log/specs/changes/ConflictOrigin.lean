import TreeWire
/- §3.2 and sharded WIRE-TREE-01..02. The term-only comparison below is a negative
   control. The active codec stores ConflictOrigin per occurrence. -/
namespace Wvn.ConflictOrigin
open TreeWire WireCbor

structure Origin where
  change : String
  revision : ByteArray
  line : Nat
  symbol : String
  deriving DecidableEq

structure Side where
  content : Data
  source : Origin

def termOnly (base : Data) (sides : List Data) :=
  WireFields.opt term base && decide (2 ≤ sides.length ∧ sides.length ≤ 16) &&
    sides.all term && sortedSides sides

def erase (sides : List Side) := sides.map Side.content
def origins (sides : List Side) := sides.map Side.source

theorem loss (c d : Data) (a b : Origin) (diff : a ≠ b) :
    let x := [Side.mk c a,Side.mk d b]
    let y := [Side.mk c b,Side.mk d a]
    erase x = erase y ∧ origins x ≠ origins y ∧
    termOnly .null (erase x) = termOnly .null (erase y) := by
  simp [erase,origins,diff]

theorem notDetermined (c d : Data) (a b : Origin) (diff : a ≠ b)
    (ok : termOnly .null [c,d] = true) :
    ¬∃ f : List Data → List Origin, ∀ xs, termOnly .null (erase xs) = true →
      f (erase xs) = origins xs := by
  rintro ⟨fn,h⟩
  have x := h [⟨c,a⟩,⟨d,b⟩] ok
  have y := h [⟨c,b⟩,⟨d,a⟩] ok
  exact (loss c d a b diff).2.1 (x.symm.trans y)

def link (b : UInt8) : Data := .array [.nat 1,.array [.bytes ⟨#[b]⟩]]

theorem legal : termOnly .null [link 97,link 98] = true := by
  simp [termOnly,sortedSides,link,WireFields.opt,term,target,adjacent,encodeAt,
    OracleCbor.lead,maxBlob,maxArray,ByteArray.size,guard]
  change (ByteArray.mk #[130,1,129,65,97]).toList ≤ (ByteArray.mk #[130,1,129,65,98]).toList
  unfold ByteArray.toList
  have five (x : UInt8) :
      ByteArray.toList.loop ⟨#[130,1,129,65,x]⟩ 0 [] = [130,1,129,65,x] := by
    iterate 5
      rw [ByteArray.toList.loop,if_pos (by simp [ByteArray.size])]
    rw [ByteArray.toList.loop,if_neg (by simp [ByteArray.size])]
    rfl
  rw [five,five]
  decide

theorem distinct :
    ¬∃ f : List Data → List Origin, ∀ xs, termOnly .null (erase xs) = true →
      f (erase xs) = origins xs := by
  let a : Origin := ⟨"c1",⟨Array.replicate 32 1⟩,1,"f"⟩
  let b : Origin := ⟨"c2",⟨Array.replicate 32 2⟩,2,"g"⟩
  apply notDetermined _ _ a b _ legal
  intro eq
  have wrong := congrArg Origin.line eq
  exact (by decide : (1:Nat) ≠ 2) wrong

def pair (bytes : List Data) (provenance : List Origin) : Option (List Side) :=
  if bytes.length = provenance.length then some (List.zipWith Side.mk bytes provenance)
  else none

theorem roundtrip (xs : List Side) : pair (erase xs) (origins xs) = some xs := by
  simp [pair,erase,origins]

theorem association (ok : pair cs os = some xs) :
    erase xs = cs ∧ origins xs = os := by
  induction cs generalizing os xs with
  | nil => cases os <;> simp [pair] at ok <;> subst xs <;> exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases os with
    | nil => simp [pair] at ok
    | cons o os =>
      simp [pair] at ok
      obtain ⟨len,rfl⟩ := ok
      obtain ⟨l,r⟩ := ih (os := os) (xs := List.zipWith Side.mk cs os) (by simp [pair,len])
      exact ⟨congrArg (List.cons c) l,congrArg (List.cons o) r⟩

-- The active tuple keeps the origin adjacent to the term for each
-- occurrence. Equality of entire lists gives equality at every index.
def encodeSide (s : Side) : Data := .array [s.content,.array [.text s.source.change,
  .bytes s.source.revision,.nat s.source.line,.text s.source.symbol]]

def readSide : Data → Option Side
  | .array [t,.array [.text c,.bytes r,.nat l,.text ctx]] => some ⟨t,⟨c,r,l,ctx⟩⟩
  | _ => none

theorem decodeSide (s : Side) : readSide (encodeSide s) = some s := by rfl

theorem everyOccurrence (xs : List Side) : (xs.map encodeSide).mapM readSide = some xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp [decodeSide,ih]

theorem injective {xs ys : List Side} (eq : xs.map encodeSide = ys.map encodeSide) : xs = ys := by
  exact Option.some.inj ((everyOccurrence xs).symm.trans (eq ▸ everyOccurrence ys))

theorem swapped {x y : Data} {a b : Origin} (diff : a ≠ b) :
    [Side.mk x a,Side.mk y b].map encodeSide ≠ [Side.mk x b,Side.mk y a].map encodeSide := by
  intro eq
  have := injective eq
  simp [diff] at this

theorem rejectBare : TreeWire.conflict .null [link 97,link 98] = false := by
  simp [TreeWire.conflict,link,side]

#print axioms loss
#print axioms notDetermined
#print axioms legal
#print axioms distinct
#print axioms roundtrip
#print axioms association
#print axioms decodeSide
#print axioms everyOccurrence
#print axioms injective
#print axioms swapped
#print axioms rejectBare
end Wvn.ConflictOrigin
