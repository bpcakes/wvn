import SlotSafety
import Bundles
/- §4. The Tree comparison omits ExcludedPaths. The authorization of
   preserved material is a separate handoff obligation. Required scope
   includes the sources of any derived build artifacts on the host. -/
namespace Wvn.SlotBoundary
open Host Bundles
variable {B : Type}
abbrev Contents (B : Type) := Files Nat (UnitOfData B)

def safe (who : Recipient) (files : Contents B) :=
  ∀ p x, files p = some x → authorized who x

open Classical in
noncomputable def eligible (who : Recipient) (files : Contents B) : Contents B :=
  fun p => (files p).bind (fun x => if authorized who x then some x else none)

variable {who : Recipient} {old target : Contents B} {skip : Nat → Prop}

theorem filtered (who : Recipient) (files : Contents B) (p : Nat) (x : UnitOfData B) :
    eligible who files p = some x ↔ files p = some x ∧ authorized who x := by
  classical
  cases h : files p with
  | none => simp [eligible,h]
  | some a =>
    by_cases ok : authorized who a
    · simp [eligible,h,ok]
      exact fun eq => eq ▸ ok
    · simp [eligible,h,ok]
      intro same
      exact same ▸ ok

theorem requiresBoth :
    safe who (reset skip old target) ↔
      (∀ p x, skip p → old p = some x → authorized who x) ∧
      (∀ p x, ¬skip p → target p = some x → authorized who x) := by
  constructor
  · intro h
    exact ⟨fun p x keep hit => h p x (by simp [reset,keep,hit]),
      fun p x track hit => h p x (by simp [reset,track,hit])⟩
  · rintro ⟨kept,assigned⟩ p x hit
    by_cases hold : skip p
    · exact kept p x hold (by simpa [reset,hold] using hit)
    · exact assigned p x hold (by simpa [reset,hold] using hit)

theorem clean (authorizedTarget : safe who target) (old : Contents B) (skip : Nat → Prop) :
    let result := reset skip (eligible who old) target
    safe who result ∧ agrees skip result target ∧
    ∀ p x, skip p → old p = some x → authorized who x → result p = some x := by
  refine ⟨requiresBoth.mpr ⟨?_,fun p x _ => authorizedTarget p x⟩,(exactTree _ _ _).1,?_⟩
  · intro p x _ hit
    exact ((filtered _ _ _ _).mp hit).2
  · intro p x keep hit ok
    rw [(exactTree _ _ _).2 _ keep]
    exact (filtered _ _ _ _).mpr ⟨hit,ok⟩

theorem retained {p : Nat} (kept : skip p) (x : UnitOfData B) (oldFile : old p = some x)
    (denied : ¬authorized who x) (target : Contents B) :
    agrees skip (reset skip old target) target ∧ ¬safe who (reset skip old target) := by
  exact ⟨(exactTree _ _ _).1,fun ok => denied ((requiresBoth.mp ok).1 _ _ kept oldFile)⟩

-- A closed supervisor scope and a new path name are insufficient on
-- their own to prove content isolation. Unchanged bytes may share a
-- backing object only while no participant can mutate it in place.
def write (store : Nat → B) (location : Nat) (b : B) :=
  fun i => if i = location then b else store i

theorem isolated (store : Nat → B) (seed work : Nat) (b : B) (different : b ≠ store seed) :
    write store work b seed = store seed ↔ seed ≠ work := by
  by_cases same : seed = work
  · subst work
    simp [write,different]
  · simp [write,same]

theorem excludedUndo (now earlier : Host.Lease) (skip : Nat → Prop) (live saved : Contents B)
    {p : Nat} (untouched : skip p) : undo now earlier skip live saved p = live p := by
  by_cases same : now = earlier <;> simp [undo,same,reset,untouched]

#print axioms filtered
#print axioms requiresBoth
#print axioms clean
#print axioms retained
#print axioms isolated
#print axioms excludedUndo
end Wvn.SlotBoundary
