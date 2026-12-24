import Window
import PrefixSearch
/- Work-conserving start and dependency eviction. The queue is a
   topological ordering of still-pending Changes. A prerequisite outside
   a chosen window must have landed before the dependent is admitted. -/
namespace Wvn.Queue
open Window Graph

def special (x : Candidate) := x.policyEdit || x.revert

def start (maxBatch : Nat) (xs : List Candidate) : List Candidate :=
  match xs with
  | [] => []
  | first :: rest =>
    if special first then [first] else first :: ((rest.takeWhile fun x => !special x).take (maxBatch-1))

theorem immediate (maxBatch : Nat) (x : Candidate) : start maxBatch [x] = [x] := by
  simp [start]

theorem bound (n : Nat) (pos : 0 < n) (x : Candidate) (xs : List Candidate) :
    1 ≤ (start n (x :: xs)).length ∧ (start n (x :: xs)).length ≤ n := by
  simp only [start]
  split <;> simp <;> omega

theorem boundary (x : Candidate) (xs : List Candidate) (alone : special x = true) :
    start n (x :: xs) = [x] := by simp [start,alone]

theorem firstDepends (ok : ordered [] (c :: cs)) : c.parentChange = none := by
  cases h : c.parentChange with
  | none => rfl
  | some p => exact False.elim (List.not_mem_nil (ok.1 p h))

inductive Status where
  | queued | needsRepair | approved (blockedOnParentStack : Bool) | landed
  deriving DecidableEq

abbrev QueueState := Nat → Status

open Classical in
noncomputable def evict (q : QueueState) (parent : Nat → Nat → Prop)
    (failed : Nat) (id : Nat) :=
  if q failed ≠ .queued then q id else
  if q id ≠ .queued then q id else
  if id = failed then .needsRepair else
  if Reach parent id failed then .approved true else .queued

variable {parent : Nat → Nat → Prop} {q : QueueState} {failed id : Nat}

theorem repair (h : q failed = .queued) :
    evict q parent failed failed = .needsRepair := by simp [evict,h]

theorem noLongerQueued (gone : q failed ≠ .queued) : evict q parent failed = q := by
  funext i
  simp [evict,gone]

theorem stack (waiting : q failed = .queued) (h : q id = .queued) (different : id ≠ failed) (chain : Reach parent id failed) :
    evict q parent failed id = .approved true := by simp [evict,waiting,h,different,chain]

theorem noTear (waiting : q failed = .queued) (still : evict q parent failed id = .queued) : ¬Reach parent id failed := by
  intro linked
  simp only [evict,waiting,ne_eq,not_true_eq_false,if_false] at still
  split at still
  · contradiction
  · split at still <;> contradiction

theorem unaffected (outside : ¬Reach parent id failed) :
    evict q parent failed id = q id := by
  have different : id ≠ failed := by rintro rfl; exact outside .root
  by_cases queued : q id = .queued <;> simp [evict,different,outside,queued]

-- A rejected prefix is insufficient for unconditional queue progress.
theorem retryMayKeepQueue (q : QueueState) :
    PrefixSearch.decideEviction 0 .pass .pass 0 = .flakeObserved ∧
    (if PrefixSearch.decideEviction 0 .pass .pass 0 = .evict then evict q parent failed else q) = q := by
  simp [PrefixSearch.flake]

-- The external validator checks the complete SignedFailureReport and
-- binds the attempt to this Check. Retrying means a new attempt.
structure Trial where
  attempt : Nat
  check : Nat
  base : Nat
  candidate : Nat
  result : PrefixSearch.Outcome

structure Confirmation (signed : Trial → Prop) (check base candidate lo retries : Nat)
    (fresh : PrefixSearch.Outcome) (trials : List Trial) : Prop where
  healthy : lo = 0 → fresh = .pass
  exhausted : trials.length = retries + 1
  distinct : (trials.map Trial.attempt).Nodup
  exact : ∀ t ∈ trials, signed t ∧ t.check = check ∧ t.base = base ∧
    t.candidate = candidate ∧ t.result = .signedFailure

open Classical in
noncomputable def finish (q : QueueState) (parent : Nat → Nat → Prop)
    (failed : Nat) (signed : Trial → Prop) (check base candidate lo retries : Nat)
    (fresh : PrefixSearch.Outcome) (trials : List Trial) :=
  if Confirmation signed check base candidate lo retries fresh trials
  then evict q parent failed else q

variable {signed : Trial → Prop} {trials : List Trial} {fresh : PrefixSearch.Outcome}
    {check base candidate lo retries : Nat}

theorem exactFailure (queued : q failed = .queued) :
    finish q parent failed signed check base candidate lo retries fresh trials failed =
      .needsRepair ↔ Confirmation signed check base candidate lo retries fresh trials := by
  classical
  by_cases yes : Confirmation signed check base candidate lo retries fresh trials
  · simp [finish,yes,repair queued]
  · simp [finish,yes,queued]

theorem staleOrPass (hit : t ∈ trials)
    (changed : t.base ≠ base ∨ t.candidate ≠ candidate ∨ t.result ≠ .signedFailure) :
    finish q parent failed signed check base candidate lo retries fresh trials = q := by
  apply if_neg
  intro confirm
  obtain ⟨_,_,a,b,c⟩ := confirm.exact t hit
  simp [a,b,c] at changed

theorem pendingRetry (incomplete : trials.length ≤ retries) :
    finish q parent failed signed check base candidate lo retries fresh trials = q := by
  apply if_neg
  intro confirm
  have := confirm.exhausted
  omega

theorem lateTrial (gone : q failed ≠ .queued) :
    finish q parent failed signed check base candidate lo retries fresh trials = q := by
  simp [finish,noLongerQueued gone]

theorem descendants (waiting : q failed = .queued) (ok : Confirmation signed check base candidate lo retries fresh trials)
    (queued : q id = .queued) (child : id ≠ failed) (chain : Reach parent id failed) :
    finish q parent failed signed check base candidate lo retries fresh trials id =
    .approved true := by
  simp [finish,ok,stack waiting queued child chain]

theorem shrinking (ok : Confirmation signed check base candidate lo retries fresh trials)
    (queued : q failed = .queued) {ids : List Nat} (present : failed ∈ ids) :
    let after := finish q parent failed signed check base candidate lo retries fresh trials
    (ids.filter (fun i => decide (after i = .queued))).length < ids.length := by
  dsimp
  rw [finish,if_pos ok]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro same
  have all := List.filter_eq_self.mp (List.filter_sublist.eq_of_length same) _ present
  simp [repair queued] at all

#print axioms immediate
#print axioms bound
#print axioms boundary
#print axioms firstDepends
#print axioms repair
#print axioms noLongerQueued
#print axioms stack
#print axioms noTear
#print axioms unaffected
#print axioms retryMayKeepQueue
#print axioms exactFailure
#print axioms staleOrPass
#print axioms pendingRetry
#print axioms lateTrial
#print axioms descendants
#print axioms shrinking
end Wvn.Queue
