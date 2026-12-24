import LineClusters

/- PS-MUT-LAND-01. Accepted clusters replace their base interval once.
   All intervening lines and the final suffix are copied byte for byte. -/
namespace Wvn.LineMerge
open TextLines (Raw lines lf)
open MatchingBlock (Lines File)
open LineEdits (Edit edits replay Ordered)
open LineClusters (Group resolve clusters scan side slice Separated)

def applyGroups (base : File) : Nat → List Group → Option Lines
  | i,[] => some (base.extract i).toList
  | i,g::gs => do
    let out ← resolve base g
    let tail ← applyGroups base g.stop gs
    return (base.extract i g.start).toList ++ out ++ tail

def merged (x a b : Lines) : Option Lines := do
  let l ← edits x a
  let r ← edits x b
  applyGroups x.toArray 0 (clusters (scan l r))

def merge (base approved onto : Raw) : Option Raw :=
  if approved = onto then some approved else
  if approved = base then some onto else
  if onto = base then some approved else
  (merged (lines lf base) (lines lf approved) (lines lf onto)).map List.flatten

theorem splice (ok : applyGroups base i (g::gs) = some result) :
    ∃ out tail, resolve base g = some out ∧
      applyGroups base g.stop gs = some tail ∧
      result = (base.extract i g.start).toList ++ out ++ tail := by
  simp [applyGroups,Option.bind_eq_some_iff] at ok
  obtain ⟨out,h,tail,k,rfl⟩ := ok
  exact ⟨out,tail,h,k,by simp [List.append_assoc]⟩

theorem agreed (ok : applyGroups base i gs = some result) (member : g ∈ gs) :
    ∃ out, resolve base g = some out ∧ ∀ s, side g s ≠ [] → slice base g s = out := by
  induction gs generalizing i result with
  | nil => contradiction
  | cons h hs ih =>
    obtain ⟨out,tail,res,recurs,_⟩ := splice ok
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨out,res,LineClusters.agreement res⟩
    · exact ih recurs rest

theorem both (h : merged base approved onto = some result) :
    ∃ a b gs, Ordered 0 base.length a ∧ Ordered 0 base.length b ∧
      replay base 0 a = approved ∧ replay base 0 b = onto ∧
      gs.flatMap LineClusters.entries = scan a b ∧ Separated gs ∧
      applyGroups base.toArray 0 gs = some result ∧
      ∀ g ∈ gs, side g false ≠ [] → side g true ≠ [] →
        slice base.toArray g false = slice base.toArray g true := by
  simp [merged,Option.bind_eq_some_iff] at h
  obtain ⟨a,ok,b,yes,w⟩ := h
  obtain ⟨la,ra⟩ := LineEdits.faithful ok
  obtain ⟨lb,rb⟩ := LineEdits.faithful yes
  refine ⟨a,b,_,la,lb,ra,rb,LineClusters.complete _,LineClusters.separated _,w,?_⟩
  intro g mem left right
  obtain ⟨out,_,agree⟩ := agreed w mem
  exact (agree false left).trans (agree true right).symm

theorem consensus (x a : Raw) : merge x a a = some a := by simp [merge]

theorem unchanged (x a : Raw) : merge x a x = some a ∧ merge x x a = some a := by
  by_cases eq : a = x <;> simp [merge,eq,Ne.symm]

theorem decision (ok : merge base a b = some out)
    (changed : a ≠ b) (l : a ≠ base) (r : b ≠ base) :
    ∃ ls, merged (lines lf base) (lines lf a) (lines lf b) = some ls ∧ ls.flatten = out := by
  simpa [merge,changed,l,r,Option.map_eq_some_iff] using ok

#print axioms splice
#print axioms agreed
#print axioms both
#print axioms consensus
#print axioms unchanged
#print axioms decision

end Wvn.LineMerge
