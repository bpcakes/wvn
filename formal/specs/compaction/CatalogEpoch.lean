import LogSchemas
import PurgeRecovery

/- PS-MUT-PUB-01, PS-MUT-GC-01 and PS-PROJ-04. In the reviewed
   transaction convention every frame with a physical catalog change
   advances storage_epoch exactly once, including a mixed frame. The
   provider has to serialize Reader pin registration with the cut. -/
namespace Wvn.CatalogEpoch
open WireCbor (Data)
open LogBounds (M canAdd exactAdd)
open PurgeRecovery (allDrained)

def changes : Data → Bool
  | .array [_,.nat 10,_] => true
  | .array [_,.nat 14,.array [_,_,_,_,_,.array added]] => !added.isEmpty
  | .array [_,.nat 20,_] => true
  | .array [_,.nat 21,.array [_,_,_,_,.array added,.array retired,_,_]] =>
      !added.isEmpty || !retired.isEmpty
  | _ => false

def frame (bs : ByteArray) :=
  (LogSchemas.parts bs).map fun p => p.entries.any changes

def epoch (xs : List Bool) := (xs.filter id).length

def advance (old : Nat) (xs : List Bool) : Option Nat :=
  if canAdd old (epoch xs) then some (old + epoch xs) else none

theorem physical (ok : frame bs = some true) :
    ∃ p, LogSchemas.parts bs = some p ∧ JournalCbor.encodeAt 32 p.wire = some bs ∧
        ∃ e ∈ p.entries, changes e = true := by
  obtain ⟨p,h,yes⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨p,h,(RecordCbor.canonical (LogSchemas.decodedParts h).1).1,
    List.any_eq_true.mp yes⟩

theorem separated (before after : List Bool) :
    epoch (before ++ after) = epoch before + epoch after := by simp [epoch]

theorem atomic (xs : List Bool) (slots : List Data) :
    epoch (xs ++ [slots.any changes]) = epoch xs + if ∃ e ∈ slots, changes e = true then 1 else 0 := by
  rw [separated]
  simp [epoch,List.filter_cons]
  split <;> rfl

theorem bound (xs : List Bool) : epoch xs ≤ xs.length :=
  List.length_filter_le _ _

theorem exact (ok : advance old xs = some e) : e = old + epoch xs ∧ e < M := by
  simp [advance,exactAdd] at ok
  omega

theorem enough (room : old + xs.length < M) :
    advance old xs = some (old + epoch xs) := by
  have b := bound xs
  simp [advance,exactAdd]
  omega

theorem replay (xs ys : List Bool) :
    advance old (xs ++ ys) = (advance old xs).bind fun mid => advance mid ys := by
  simp [advance,exactAdd,separated]
  split <;> split <;> simp_all <;> omega

theorem excludesPrior (holds : epoch xs ∈ pins) :
    allDrained (epoch (xs ++ [true] ++ ys)) pins = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have le := PurgeRecovery.reader allowed holds
  rw [separated,separated] at le
  have one : epoch [true] = 1 := rfl
  omega

theorem afterCut (first : epoch (xs ++ [true]) ≤ n) :
    PackLifecycle.drained (epoch (xs ++ [true])) (some n) = true :=
  decide_eq_true first

#print axioms physical
#print axioms separated
#print axioms atomic
#print axioms bound
#print axioms exact
#print axioms enough
#print axioms replay
#print axioms excludesPrior
#print axioms afterCut

end Wvn.CatalogEpoch
