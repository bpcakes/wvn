import QueueBook
import FrameIndependence

/- PS-MUT-QUE-01. The high-water mark cannot be derived from live
   admissions. Make the scope parameter explicit when replaying
   the complete history, including withdrawn and consumed entries. -/
namespace Wvn.QueueAllocation
open FrameIndependence

structure Slot where
  repo : String
  branch : String
  change : String
  actor : String
  idem : String
  id : Nat
  deriving DecidableEq

def high : List Nat → Nat
  | [] => 0
  | x :: xs => max x (high xs)

def take (old n : Nat) : Option Nat :=
  if n = old + 1 ∧ n < LogBounds.M then some n else none

def fold (bound : Nat) : List Nat → Option Nat
  | [] => some bound
  | n :: ns => (take bound n).bind fun b => fold b ns

theorem serial (ok : fold start ids = some result) :
    ids = List.range' (start+1) ids.length ∧ result = start + ids.length ∧
    result = max start (high ids) := by
  induction ids generalizing start with
  | nil => simp [fold] at ok; simp [ok,high]
  | cons n ns ih =>
    rw [fold,take] at ok
    split at ok
    case isFalse => contradiction
    rename_i valid
    obtain ⟨step,_⟩ := valid
    have rest : fold n ns = some result := ok
    obtain ⟨seq,total,bound⟩ := ih rest
    refine ⟨?_,by rw [List.length_cons]; omega,?_⟩
    · rw [List.length_cons,List.range'_succ,← step]
      exact congrArg (List.cons _) seq
    · rw [high]
      omega

theorem noReuse (ok : fold initial ids = some result) : ids.Nodup := by
  rw [(serial ok).1]
  exact List.nodup_range' ..

theorem oldEntries (ok : QueueBook.add s n k d p = some t) (cut : s.high = high history) :
    t.high = high (n :: history) ∧ n ∉ history := by
  have above (x : Nat) (xs : List Nat) (m : x ∈ xs) : x ≤ high xs := by
    induction xs with
    | nil => simp at m
    | cons y ys ih =>
      rw [high]
      rcases List.mem_cons.mp m with e|mem
      · omega
      · have := ih mem
        omega
  have eq := QueueBook.nextId ok
  have next := (QueueBook.fresh ok).2.1
  constructor
  · rw [high]
    omega
  · intro m
    have := above n history m
    omega

-- Ordinary per-branch writes carry no coordinate shared by two
-- different branch names, Changes or Idempotency Keys.
def footprint (guarded : Bool) (x : Slot) : Access :=
  let keys := if guarded then [Key.repoQueueSeq x.repo] else []
  ⟨[.repoRoster x.repo,.principal x.actor,.repoApproval x.repo x.change] ++ keys,
   [.repoQueue x.repo x.branch,.repoChange x.repo x.change,
    .idem (some x.repo) x.actor x.idem] ++ keys⟩

def first : Slot := ⟨"acme","trunk","one","alice","a",1⟩
def second : Slot := ⟨"acme","side","two","alice","b",1⟩

theorem sharedCut (ok : take old a = some x) (also : take old b = some y) :
    a = b ∧ fold old [a,b] = none := by
  unfold take at ok also
  split at ok
  case isFalse => contradiction
  split at also
  case isFalse => contradiction
  rename_i h j
  have eq := h.1.trans j.1.symm
  rw [fold,take,if_pos h]
  simp [fold,take,eq]

theorem twoBranches :
    admit [footprint false first,footprint false second] = true ∧
    take 0 first.id = some 1 ∧ take 0 second.id = some 1 ∧
    fold 0 [first.id,second.id] = none ∧
    admit [footprint true first,footprint true second] = false := by decide

theorem reserve (same : x.repo = y.repo) :
    admit [footprint true x,footprint true y] = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact pairConflict (k := Key.repoQueueSeq y.repo) allowed
    (by simp [footprint,same]) (by simp [footprint])

theorem scopeDifference :
    take 0 1 = some 1 ∧ take (high [1]) 1 = none ∧
    take (high [1]) 2 = some 2 ∧ take 0 2 = none := by decide

#print axioms serial
#print axioms noReuse
#print axioms oldEntries
#print axioms sharedCut
#print axioms twoBranches
#print axioms reserve
#print axioms scopeDifference

end Wvn.QueueAllocation
