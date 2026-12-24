import RecoveryRounds
import RestoreBarrier
import RestoreMaximum
/- §3.1 Steps 3a–3c. Recover local coverage from the same frame
   indices used for reopen. A prefix observed at an earlier winning
   finalization is retained in every later scan of the same shard. -/
namespace Wvn.RestoreProjection
open Revocation ControlPrefix RestoreBarrier RecoverySet RecoveryRounds
open JournalFrame RecoveryBudget

def getSync : RepoFact → Option Op
  | .syncControl op => some op
  | _ => none

def collect (frames : List (List RepoFact)) := frames.flatMap fun f => f.filterMap getSync

def found (a : Scan) (r cursor : Nat) := collect ((a.repository r).take cursor)

theorem collected : x ∈ collect fs ↔ ∃ f ∈ fs, RepoFact.syncControl x ∈ f := by
  simp only [collect,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨f,inList,item,hit,eq⟩
    cases item <;> simp [getSync] at eq
    exact ⟨f,inList,eq ▸ hit⟩
  · rintro ⟨f,inList,hit⟩
    exact ⟨f,inList,_,hit,rfl⟩

theorem atOrdinal : x ∈ found a r cursor ↔ ∃ i < cursor, a.seen r x i := by
  rw [found,collected]
  constructor
  · rintro ⟨f,member,hit⟩
    obtain ⟨i,present⟩ := List.mem_iff_getElem?.mp member
    rw [List.getElem?_take] at present
    split at present
    · rename_i earlier
      exact ⟨i,earlier,by simp [Scan.seen,Scan.frame,present,hit]⟩
    · contradiction
  · rintro ⟨i,earlier,hit⟩
    unfold Scan.seen Scan.frame at hit
    cases h : (a.repository r)[i]? with
    | none => simp [h] at hit
    | some row =>
      exact ⟨row,List.mem_iff_getElem?.mpr ⟨i,by simp [earlier,h]⟩,
        by simpa [h] using hit⟩

theorem retained (seen : x ∈ found a r m) (past : m ≤ n) : x ∈ found a r n := by
  obtain ⟨i,lt,hit⟩ := atOrdinal.mp seen
  exact atOrdinal.mpr ⟨i,Nat.lt_of_lt_of_le lt past,hit⟩

def projectedCut (a : Scan) (pre : List Batch) (n r created cursor : Nat)
    (visible : Nat → Nat → Nat) : CreditedRestore.Cut :=
  ⟨pre,n,r,created,found a r cursor,fun i repo => found a repo (visible i repo)⟩

theorem durable (won : ControlHistory.Run pre n)
    (createdAt : (created,Control.create r) ∈ events pre)
    (auth : ∀ i op, (i,Control.finalizeRevoke op) ∈ events pre →
      Finalized (events pre) (fun j repo => found a repo (visible j repo)) op i)
    (monotone : ∀ i, i < n → visible i r ≤ cursor) :
    CreditedRestore.Valid (projectedCut a pre n r created cursor visible) := by
  refine ⟨won,createdAt,auth,?_⟩
  intro i op hit seen
  exact retained seen (monotone i (ControlHistory.scanned won i _ hit))

theorem admission (ok : CreditedRestore.Valid (projectedCut a pre n r created cursor visible))
    (usual : cursor ≤ normalMaxRepoOrdinal) (run : History
    (initial (projectedCut a pre n r created cursor visible) cursor) s)
    (within : s.lost ≤ retryMargin) :
    s.ctrl < maxSQL ∧ s.repo < maxSQL ∧
    (s.phase = .idle → CanBeginRestore s.ctrl s.active.length) ∧
    (s.phase = .scanning → plan s.repo s.active s.recorded = some (debt s)) :=
  room (invariant (origin ok usual) run) within

theorem unpaid {b : ShardedReplay.Final} : x ∈ due (unfinalized a.control b.beginOrdinal) (found a r n) ↔
    x ∈ unfinalized a.control b.beginOrdinal ∧ ∀ j < n, ¬ a.seen r x j := by
  simp [member,atOrdinal]

theorem complete (ok : RestoreBarrier.Ready a b db marker deleting)
    (active : RestoreBarrier.Active a b r)
    (slot : b.repoBarriers r = some n) :
    due (unfinalized a.control b.beginOrdinal) (found a r n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x dueNow
  obtain ⟨hit,missing⟩ := unpaid.mp dueNow
  obtain ⟨j,k,same,lt,_,seen,_⟩ := openBeforeFence ok active hit
  obtain rfl := Option.some.inj (same.symm.trans slot)
  exact missing j lt seen

theorem noInheritedFrame (ok : RestoreBarrier.Ready a b db marker deleting)
    (inherited : a.inherited r x) : x ∉ found a r n := by
  intro seen
  obtain ⟨j,_,hit⟩ := atOrdinal.mp seen
  exact ok.noBackfill r x inherited j hit

theorem ordered (ok : RestoreBarrier.Ready a b db marker deleting)
    (created : (i,Control.create r) ∈ a.control)
    (member : (j,Control.finalizeRevoke x) ∈ a.control)
    (closed : j ≤ b.finalOrdinal) (slot : b.repoBarriers r = some n) :
    (j < i ∧ a.inherited r x ∧ x ∉ found a r n) ∨
    (i < j ∧ ¬a.inherited r x ∧ x ∈ found a r n) := by
  rcases Nat.lt_or_ge j i with prior | live
  · have credit : a.inherited r x := ⟨i,j,created,member,prior⟩
    exact .inl ⟨prior,credit,noInheritedFrame ok credit⟩
  · have valid := ok.finalsValid j x member
    have ne : i ≠ j := by rintro rfl; exact valid.exclusive r created
    have active := (roster ok created (Nat.le_trans live closed)).1
    obtain ⟨k,seen,lt⟩ := ok.checked j r x closed (ackCoverage valid created live) active
    exact .inr ⟨Nat.lt_of_le_of_ne live ne,fun credit => ok.noBackfill r x credit k seen,
      atOrdinal.mpr ⟨k,by simpa [ShardedReplay.installed,slot] using lt,seen⟩⟩

-- A committed sync projection is monotone under a replayed suffix.
theorem collision (prior : List (List RepoFact)) (batch : List Op) :
    collect (prior ++ [batch.map RepoFact.syncControl]) = collect prior ++ batch := by
  have eq : (batch.map RepoFact.syncControl).filterMap getSync = batch := by
    induction batch with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.filterMap_cons]; simp [getSync,ih]
  simp [collect,eq]

theorem rescan (log : ControlLog) (n : Nat) (prior : List (List RepoFact)) (batch : List Op) :
    due (unfinalized log n) (collect (prior ++ [batch.map RepoFact.syncControl])) =
      due (due (unfinalized log n) (collect prior)) batch := by
  rw [collision,later]

theorem generationStop :
    RestoreMaximum.next base fs = none ↔
    maxSQL ≤ RestoreMaximum.peak base (RestoreMaximum.generations fs) + 1 := by
  simp [RestoreMaximum.next,fitsExact]

theorem clockStop :
    RestoreMaximum.clock utc db clocks ceilings = none ↔
      maxSQL-60000 ≤ RestoreMaximum.floor utc db clocks ceilings := by
  simp [RestoreMaximum.clock,fitsExact]

#print axioms collected
#print axioms atOrdinal
#print axioms retained
#print axioms durable
#print axioms admission
#print axioms unpaid
#print axioms complete
#print axioms noInheritedFrame
#print axioms ordered
#print axioms collision
#print axioms rescan
#print axioms generationStop
#print axioms clockStop
end Wvn.RestoreProjection
