import CoreManifest

/- PS-WIRE-PACK-03. Check the count after each byte and include a
   pending final chunk in the bound. Once exceeded, no continuation
   can recover. The count includes repetitions of the same ChunkId. -/
namespace Wvn.ChunkBudget
open CoreCuts ChunkWire
open FastCDC (Gear State initial completeCuts)

def needed (s : State) := (completeCuts s).length

theorem measure (s : State) :
    needed s = s.emitted.length + (if s.count = 0 then 0 else 1) := by
  simp only [needed,completeCuts,List.length_append,List.length_reverse]
  split <;> simp

theorem grows (g : Gear) (b : UInt8) :
    needed s ≤ needed (step g s b) ∧ needed (step g s b) ≤ needed s + 1 := by
  have cnt : needed (step g s b) = s.emitted.length + 1 := by
    cases h : select (s.count+1) ((s.fp <<< 1) + g b) <;> simp [measure,step,h]
  rw [cnt,measure]
  split <;> omega

theorem monotone (g : Gear) (ys : List UInt8) :
    needed s ≤ needed (scan g s ys) := by
  induction ys generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.le_trans (grows g a).1 ih

def apply (gear : Gear) (s : State) (b : UInt8) :=
  let t := step gear s b
  if needed t ≤ pieces then some t else none

def bounded (gear : Gear) (s : State) : List UInt8 → Option State
  | [] => if needed s ≤ pieces then some s else none
  | b::bs => (apply gear s b).bind fun t => bounded gear t bs

theorem iffScan : bounded g s input = some t ↔
    scan g s input = t ∧ needed t ≤ pieces := by
  induction input generalizing s with
  | nil => simp [bounded,scan]; grind
  | cons x xs ih =>
    rw [bounded,show scan g s (x::xs) = scan g (step g s x) xs from rfl]
    by_cases ok : needed (step g s x) ≤ pieces
    · simp [apply,ok,ih]
    simp [apply,ok]
    intro eq
    rw [←eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge ok) (monotone g xs)

theorem terminal (bad : pieces < (CoreCuts.cuts g xs).length) (ys : List UInt8) :
    bounded g initial (xs ++ ys) = none := by
  cases h : bounded g initial (xs ++ ys) with
  | none => rfl
  | some t =>
    obtain ⟨eq,ok⟩ := iffScan.mp h
    rw [←eq,compositional] at ok
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (monotone g ys) ok)) bad)

theorem limit (ok : bounded g initial xs = some t) :
    xs.length ≤ 68719476736 ∧ needed t ≤ 16384 := by
  obtain ⟨rfl,le⟩ := iffScan.mp ok
  exact ⟨fileLimit (gear := g) le,le⟩

theorem allFiles {get : CoreManifest.Resolve} (h : CoreManifest.assemble get auth g m = some bs) :
    ∃ t, bounded g initial bs = some t ∧ needed t = m.pieces.length := by
  obtain ⟨valid,_,eq,_⟩ := CoreManifest.authenticated h
  have count : needed (scan g initial bs) = m.pieces.length := by
    change (CoreCuts.cuts g bs).length = _
    rw [eq,List.length_map]
  simp only [CoreManifest.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨_,iffScan.mpr ⟨rfl,?_⟩,count⟩
  rw [count]
  exact valid.1.1.2.2.2.2.1

theorem gearInput {raw : ByteArray} {digest : ByteArray → ByteArray} (verified : ∀ b : UInt8, raw.extract (8*b.toNat) (8*b.toNat+8) =
    (digest (FastCDC.input b)).extract 0 8) :
    bounded (FastCDC.table raw) s bs = bounded (FastCDC.generated digest) s bs :=
  congrArg (fun g => bounded g s bs) (FastCDC.primitive verified)

#print axioms measure
#print axioms grows
#print axioms monotone
#print axioms iffScan
#print axioms terminal
#print axioms limit
#print axioms allFiles
#print axioms gearInput

end Wvn.ChunkBudget
