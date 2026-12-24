import ControlPrefix
/- §3.1 items 3 and 6. The stored cursor is the next free ordinal.
   Compare each cost against remaining space before adding. The fixed
   costs below include the proposed online PUT when checking admission. -/
namespace Wvn.RecoveryBudget
open JournalFrame

def maxOpen : Nat := 4096
def retryMargin : Nat := 4096
def normalMaxRepoOrdinal := maxSQL - 2 - maxOpen - retryMargin

def fits (n fixed variableCost : Nat) : Bool :=
  decide (fixed < maxSQL ∧ variableCost < maxSQL - fixed ∧
    n < maxSQL - fixed - variableCost)

theorem fitsExact : fits n reserve cost = true ↔ n + reserve + cost < maxSQL := by
  simp only [fits,decide_eq_true_eq]
  omega

theorem bounded (n : BoundedSqlInt) :
    fits n.value reserve cost = true ↔ (n.add (reserve+cost)).isSome = true := by
  rw [fitsExact,plusExact,Nat.add_assoc]

-- Finalizations must come from the earlier prefix. No fresh begin can
-- be finalized in its own frame. Check before subtracting or adding.
def post (beforeCount starts finishes : Nat) : Option Nat :=
  if beforeCount ≤ maxOpen ∧ finishes ≤ beforeCount ∧ starts ≤ maxOpen - (beforeCount-finishes)
  then some (beforeCount-finishes+starts) else none

theorem exactPost :
    post k b f = some after ↔ k ≤ maxOpen ∧ f ≤ k ∧ k+b-f ≤ maxOpen ∧ after = k+b-f := by
  unfold post
  split <;> simp only [Option.some.injEq,reduceCtorEq,false_iff] <;> omega

def control (n k b f : Nat) :=
  match post k b f with
  | none => false
  | some after => decide (n < normalMaxControlOrdinal) && fits n (3+retryMargin) after

theorem controlExact :
    control n k b f = true ↔ OnlineControl n ∧ k ≤ maxOpen ∧ f ≤ k ∧
      k+b-f ≤ maxOpen ∧ n+1+2+(k+b-f)+retryMargin < maxSQL := by
  unfold control OnlineControl
  cases h : post k b f with
  | none =>
    have bad : ¬(k ≤ maxOpen ∧ f ≤ k ∧ k+b-f ≤ maxOpen) := by
      intro ok
      have := exactPost.mpr (show k ≤ maxOpen ∧ f ≤ k ∧ k+b-f ≤ maxOpen ∧ k+b-f = k+b-f
        from ⟨ok.1,ok.2.1,ok.2.2,rfl⟩)
      simp [h] at this
    simp only [Bool.false_eq_true,false_iff]
    omega
  | some after =>
    have := exactPost.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,fitsExact]
    omega

def repo (n : Nat) := fits n (2+retryMargin) maxOpen

theorem repoExact : repo n = true ↔ n+1+maxOpen+1+retryMargin < maxSQL := by
  rw [repo,fitsExact]
  omega

theorem ordinal : repo n = true ↔ n < normalMaxRepoOrdinal := by
  rw [repoExact]
  unfold normalMaxRepoOrdinal
  omega

theorem controlRoom (ok : control n k b f = true) (done : completed ≤ k+b-f)
    (loss : lost ≤ retryMargin) :
    CanBeginRestore (n+1+completed+lost) (k+b-f-completed) := by
  have := controlExact.mp ok
  rw [beginExact]
  omega

theorem controlBoundary :
    control (normalMaxControlOrdinal-1) maxOpen 16 16 = true ∧
    control normalMaxControlOrdinal 0 0 0 = false ∧
    control 1 (maxOpen-1) 2 0 = false ∧
    control 1 0 1 1 = false := by decide

theorem repoBoundary :
    repo (normalMaxRepoOrdinal-1) = true ∧ repo normalMaxRepoOrdinal = false ∧
    fits (normalMaxRepoOrdinal+retryMargin) 1 maxOpen = true ∧
    fits (normalMaxRepoOrdinal+retryMargin+1) 1 maxOpen = false := by decide

#print axioms fitsExact
#print axioms bounded
#print axioms exactPost
#print axioms controlExact
#print axioms repoExact
#print axioms ordinal
#print axioms controlRoom
#print axioms controlBoundary
#print axioms repoBoundary
end Wvn.RecoveryBudget
