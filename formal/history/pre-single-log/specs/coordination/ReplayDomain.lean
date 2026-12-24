import ClaimReplay
import FrameKeys
/- sharded PROJ-00/06/07. Separate a location in a committed JournalFrame
   from a local durable reply. Test the external Format-1 identity
   separately from the native Claim event and from Actor replay. -/
namespace Wvn.ReplayDomain
open Footprints FrameKeys ClaimReplay

structure Address where
  ordinal : Nat
  index : Nat
  deriving DecidableEq

def pointsTo (frames : List (List Nat)) (a : Address) (r : Nat) :=
  ∃ frame, frames[a.ordinal]? = some frame ∧ frame[a.index]? = some r

theorem firstSubmit (r : Nat) : ¬∃ a, pointsTo [] a r := by
  simp [pointsTo]

inductive Source where
  | wal (generation : Nat)
  | journal (position : Address)
  deriving DecidableEq

def belongs (frames : List (List Nat)) (generation : Nat) (r : Nat) : Source → Prop
  | .wal g => g = generation
  | .journal a => pointsTo frames a r

theorem current (frames : List (List Nat)) (r gen : Nat) :
    belongs frames gen r (.wal gen) ∧ ∀ g, g ≠ gen → ¬belongs frames g r (.wal gen) :=
  ⟨rfl,fun _ diff h => diff (Eq.symm h)⟩

theorem durable (yes : belongs frames gen r (.journal a)) (more : List (List Nat)) :
    belongs (frames ++ more) next r (.journal a) := by
  obtain ⟨frame,found,here⟩ := yes
  exact ⟨frame,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose,found],here⟩

structure Imported where
  actor : Nat
  task : Nat
  event : Nat
  idem : Nat
  origin : ExternalId
  owner : Coordination.Claim

def keys (i : Imported) := (claim i.actor i.task i.event i.idem).pair

-- Both imported Claims can have the same legacy identity even when
-- the four selectors differ, absent an extra consistency rule.
def one : Imported := ⟨1,2,3,4,(90,1),⟨1,3,1,1⟩⟩
def two : Imported := ⟨5,6,7,8,(90,1),⟨5,7,1,1⟩⟩

theorem coframe : unrelated (keys one) (keys two) = true ∧ one.origin = two.origin := by decide

theorem collision : ¬∃ m : Mapping, m.exported one.owner = some one.origin ∧
    m.exported two.owner = some two.origin := by
  rintro ⟨m,left,right⟩
  have wrong := congrArg Coordination.Claim.owner (mapped m left right)
  contradiction

-- A common event selector derived from the imported identity suffices
-- for co-frame exclusion, given a historical check across frames.
theorem sharedOrigin {x y : Imported} (identify : ExternalId → Nat)
    (left : x.event = identify x.origin) (right : y.event = identify y.origin)
    (same : x.origin = y.origin) : ¬Independent (keys x) (keys y) := by
  apply sharedWrite (k := .repo (.claimEvent x.event))
  · simp [keys,claim,build]
  · simp [keys,claim,build,left,right,same]

#print axioms firstSubmit
#print axioms current
#print axioms durable
#print axioms coframe
#print axioms collision
#print axioms sharedOrigin
end Wvn.ReplayDomain
