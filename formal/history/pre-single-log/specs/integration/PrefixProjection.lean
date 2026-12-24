import ProjectionLimits
import PrefixSearch
/- sharded PROJ-05. A mid-point observation may be answered entirely by
   existing evidence. The concrete state must distinguish the two search
   positions even when none of the durable queue fields change. -/
namespace Wvn.PrefixProjection
open TraceSpec

structure Position where
  lo : Nat
  hi : Nat
  probes : Nat
  deriving DecidableEq

def beginAt (n : Nat) : Position := ⟨0,n,0⟩
def openGap (p : Position) := p.lo + 1 < p.hi
def midpoint (p : Position) := (p.lo+p.hi)/2
def probe (pass : Nat → Bool) (p : Position) :=
  if pass (midpoint p) then Position.mk (midpoint p) p.hi (p.probes+1)
  else Position.mk p.lo (midpoint p) (p.probes+1)

def machine (pass : Nat → Bool) (n : Nat) : Machine Position Unit where
  init s := s = beginAt n
  step s _ t := openGap s ∧ t = probe pass s

theorem changes (pass : Nat → Bool) (p : Position) : p ≠ probe pass p := by
  intro eq
  have wrong := congrArg Position.probes eq
  unfold probe at wrong
  split at wrong <;> simp at wrong

theorem exact (pass : Nat → Bool) (p : Position) :
    allowed (machine pass n) p (.action ()) q ↔ openGap p ∧ q = probe pass p := by
  constructor
  · intro step; exact step.2
  · rintro ⟨gap,rfl⟩
    exact ⟨changes _ _,gap,rfl⟩

theorem smaller (ok : allowed (machine pass n) p (.action ()) q)
    (budget : p.hi - p.lo ≤ 2 ^ (k+1)) (low : pass p.lo = true) (high : pass p.hi = false) :
    q.lo < q.hi ∧ pass q.lo = true ∧ pass q.hi = false ∧
    q.hi - q.lo ≤ 2 ^ k ∧ q.probes = p.probes+1 := by
  obtain ⟨gap,rfl⟩ := (exact pass p).mp ok
  have ⟨a,b,c,d⟩ := PrefixSearch.halve p.lo p.hi k gap budget
  unfold probe midpoint
  split
  · rename_i h; exact ⟨b,h,high,d,rfl⟩
  · rename_i h; exact ⟨a,low,Bool.eq_false_iff.mpr h,c,rfl⟩

structure Search (Slice : Type) where
  durable : Slice
  position : Position

def cached (pass : Nat → Bool) (s : Search D) :=
  {s with position := probe pass s.position}

theorem noRegister (pass : Nat → Bool) (d : D) (n : Nat) (room : 1 < n) :
    let a : Search D := ⟨d,beginAt n⟩
    let b := cached pass a
    allowed (machine pass n) a.position (.action ()) b.position ∧
    a.durable = b.durable ∧ ¬∃ f : D → Position,
      f a.durable = a.position ∧ f b.durable = b.position := by
  refine ⟨(exact pass _).mpr ⟨room,rfl⟩,rfl,?_⟩
  rintro ⟨f,pre,post⟩
  exact changes pass (beginAt n) (pre.symm.trans post)

theorem restoreRegister (pass : Nat → Bool) (d : D) (p : Position) (gap : openGap p) :
    let s : Search D := ⟨d,p⟩
    let t := cached pass s
    allowed (machine pass n) s.position (.action ()) t.position ∧
    ∀ why, ¬allowed (machine pass n) s.position (.stutter why) t.position := by
  exact ⟨(exact pass _).mpr ⟨gap,rfl⟩,fun _ => changes pass p⟩

#print axioms changes
#print axioms exact
#print axioms smaller
#print axioms noRegister
#print axioms restoreRegister
end Wvn.PrefixProjection
