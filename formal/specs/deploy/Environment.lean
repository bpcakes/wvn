/- §10. A verified Release can replace one active version, replace
   one track, or extend an append-only deployment history. -/
namespace Wvn.Environment

inductive Topology where | single | byTrack | appendOnly
  deriving DecidableEq

abbrev Active := List (Nat × Nat)

def deploy (form : Topology) (s : Active) (track release : Nat) (verified : Bool) : Option Active :=
  if verified then some ((track,release) :: match form with
    | .single => []
    | .byTrack => s.filter fun r => r.1 != track
    | .appendOnly => s)
  else none

theorem noEarlyPromotion : deploy k s t r false = none := rfl

theorem oneAtATime (ok : deploy .single s t r v = some next) :
    v = true ∧ next = [(t,r)] := by
  cases v <;> simp [deploy] at ok <;> exact ⟨rfl,ok.symm⟩

theorem track (ok : deploy .byTrack s t r v = some next) :
    (q ∈ next ↔ q = (t,r) ∨ (q ∈ s ∧ q.1 ≠ t)) := by
  cases v <;> simp [deploy] at ok
  simp [← ok]

theorem grows (ok : deploy .appendOnly s t r v = some next) :
    next = (t,r) :: s := by
  cases v <;> simp [deploy] at ok <;> exact ok.symm

#print axioms noEarlyPromotion
#print axioms oneAtATime
#print axioms track
#print axioms grows

end Wvn.Environment
