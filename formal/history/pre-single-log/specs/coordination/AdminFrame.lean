import FrameAdmission
/- sharded WIRE-CTL-06 and sharded MUT-CTL-02. Two self-removals can each
   see the other administrator in the same prefix. Evaluate the
   minimal caller/target role selectors and a whole-frame guard.
   A roster-wide read interpretation must include the witness role. -/
namespace Wvn.AdminFrame
open Footprints FrameKeys

structure Removal where
  target : Nat
  admin : Nat
  idem : Nat

def keys (x : Removal) := (grant x.admin x.idem x.target 0 none false).pair

def individually (live : List Nat) (x : Removal) :=
  decide (x.admin ∈ live ∧ x.target ∈ live ∧ ∃ a ∈ live, a ≠ x.target)

def eligible (live : List Nat) (xs : List Removal) :=
  xs.all (individually live) && isolated (xs.map keys)

def survivors (live : List Nat) (xs : List Removal) :=
  live.filter fun a => !(xs.map Removal.target).contains a

def guarded (live : List Nat) (xs : List Removal) :=
  eligible live xs && !(survivors live xs).isEmpty

def selfRemovals : List Removal := [⟨1,1,7⟩,⟨2,2,8⟩]

theorem samePrefix : eligible [1,2] selfRemovals = true ∧
    survivors [1,2] selfRemovals = [] ∧ guarded [1,2] selfRemovals = false := by decide

theorem singleRemoval : guarded [1,2] [⟨1,1,7⟩] = true ∧ guarded [1,2] [⟨2,2,8⟩] = true := by decide

theorem liveAfter (ok : guarded live xs = true) :
    ∃ a ∈ live, ∀ x ∈ xs, a ≠ x.target := by
  simp only [guarded,Bool.and_eq_true] at ok
  have yes : (survivors live xs).isEmpty = false := by simpa using ok.2
  cases eq : survivors live xs with
  | nil => simp [eq] at yes
  | cons a rest =>
    have hit : a ∈ survivors live xs := by rw [eq]; simp
    simp [survivors] at hit
    exact ⟨a,hit.1,fun x mem h => hit.2 x mem h.symm⟩

def witnessed (x : Removal) (w : Nat) : SetPair :=
  ⟨.ctl (.role none w 0) :: (keys x).reads,(keys x).writes⟩

theorem witnessClash : ¬Independent (keys y) (witnessed x y.target) :=
  relied (k := Key.ctl (.role none y.target 0))
    (by simp [keys,grant,authority,build]) (by simp [witnessed])

theorem controlCreation : FrameWire.control 0 t 1 (.array [repo,sponsor]) = false := by rfl

#print axioms samePrefix
#print axioms singleRemoval
#print axioms liveAfter
#print axioms witnessClash
#print axioms controlCreation
end Wvn.AdminFrame
