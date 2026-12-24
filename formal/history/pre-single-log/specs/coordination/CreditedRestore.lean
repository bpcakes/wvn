import ControlHistory
import ReserveSchedule
/- §3.1 Steps 3a–3c. Compute the missing set at the winning cut.
   A completed pre-creation operation counts through authenticated
   inheritance. An older local SyncControl remains effective on retry.
   Each paid frame must cover new work. Cursor bounds count lost PUTs. -/
namespace Wvn.CreditedRestore
open Revocation ControlPrefix JournalFrame RecoveryBudget ControlHistory ReserveSchedule

structure Cut where
  frames : List Batch
  tip : Nat
  repo : Nat
  create : Nat
  localOps : List Op
  syncedAt : Nat → Sync

def Cut.log (c : Cut) := events c.frames

structure Valid (c : Cut) : Prop where
  won : Run c.frames c.tip
  created : (c.create,Control.create c.repo) ∈ c.log
  finalized : ∀ i op, (i,Control.finalizeRevoke op) ∈ c.log →
    Finalized c.log c.syncedAt op i
  kept : ∀ i op, (i,Control.finalizeRevoke op) ∈ c.log →
    op ∈ c.syncedAt i c.repo → op ∈ c.localOps

def inherited (c : Cut) (op : Op) :=
  ∃ i, (i,Control.finalizeRevoke op) ∈ c.log ∧ i < c.create

def required (c : Cut) (op : Op) :=
  (∃ i, (i,Control.beginRevoke op) ∈ c.log) ∧ ¬inherited c op ∧ op ∉ c.localOps

def missing (c : Cut) :=
  (unfinalized c.log c.tip).filter fun op => decide (op ∉ c.localOps)

theorem finalCoverage (ok : Valid c) (hit : (i,Control.finalizeRevoke op) ∈ c.log) :
    inherited c op ∨ op ∈ c.localOps := by
  by_cases earlier : i < c.create
  · exact .inl ⟨i,hit,earlier⟩
  · exact .inr (ok.kept i op hit (ackCoverage (ok.finalized i op hit) ok.created
      (Nat.le_of_not_gt earlier)))

theorem exact (ok : Valid c) : op ∈ missing c ↔ required c op := by
  rw [missing,List.mem_filter,decide_eq_true_eq,ControlPrefix.openIff]
  constructor
  · rintro ⟨⟨i,beg,_,unpaid⟩,absent⟩
    refine ⟨⟨i,beg⟩,?_,absent⟩
    rintro ⟨j,hit,_⟩
    have chk := (ok.finalized j op hit).checked
    have startedAt := boundBegin ok.won beg
    have earlier := chk.prior
    have lt := unpaid j hit (by omega)
    exact (Nat.not_lt_of_ge lt) (scanned ok.won _ _ hit)
  · rintro ⟨⟨i,beg⟩,noInherited,absent⟩
    refine ⟨⟨i,beg,scanned ok.won _ _ beg,?_⟩,absent⟩
    intro j winner _
    exact False.elim ((finalCoverage ok winner).elim noInherited absent)

theorem sparse (ok : Valid c) : (missing c).Nodup ∧ (missing c).length ≤ maxOpen := by
  exact ⟨(uniqueScan (uniqueHistory ok.won) c.tip).sublist List.filter_sublist,
    Nat.le_trans (List.length_filter_le _ _) (room ok.won).1⟩

theorem sufficient {added : List Op} (ok : Valid c) (synced : ∀ op ∈ missing c, op ∈ added) :
    ∀ i op, (i,Control.beginRevoke op) ∈ c.log →
      inherited c op ∨ op ∈ c.localOps ∨ op ∈ added := by
  intro i op hit
  by_cases prior : inherited c op
  · exact .inl prior
  by_cases seen : op ∈ c.localOps
  · exact .inr (.inl seen)
  exact .inr (.inr (synced op ((exact ok).mpr ⟨⟨i,hit⟩,prior,seen⟩)))

def unpaid (left paid : List Op) := left.filter fun x => decide (x ∉ paid)

-- Count successful sync frames, failed attempts, lost Repository
-- barriers and lost control records separately. A failed installation
-- can leave BOTH a control begin and a control finalization behind.
inductive Progress (initial : List Op) :
    List Op → List Op → Nat → Nat → Nat → Nat → Prop where
  | start : Progress initial initial [] 0 0 0 0
  | sync {left added batch : List Op}
      (prior : Progress initial left added paid failures lostRepo lostControl)
      (width : batch.length ≤ 32) (fresh : ∃ x ∈ left, x ∈ batch) :
      Progress initial (unpaid left batch) (added ++ batch) (paid+1) failures lostRepo lostControl
  | restart (prior : Progress initial left added paid failures lostRepo lostControl)
      (repo : r ≤ 1) (ctrl : t ≤ 2) :
      Progress initial left added paid (failures+1) (lostRepo+r) (lostControl+t)

theorem accounting (h : Progress initial left added paid failures lostRepo lostControl) :
    paid + left.length ≤ initial.length ∧ lostRepo ≤ failures ∧ lostControl ≤ 2*failures ∧
    ∀ x, x ∈ left ↔ x ∈ initial ∧ x ∉ added := by
  induction h with
  | start => simp
  | @sync _ _ _ _ left added batch _ _ fresh ih =>
    obtain ⟨le,rep,ctrl,account⟩ := ih
    have progress : (unpaid left batch).length < left.length := by
      obtain ⟨x,hit,done⟩ := fresh
      exact List.length_filter_lt_length_iff_exists.mpr ⟨x,hit,by simp [done]⟩
    refine ⟨by omega,rep,ctrl,?_⟩
    intro x
    simp [unpaid,account,and_assoc]
  | restart _ _ _ ih =>
    obtain ⟨le,rep,ctrl,account⟩ := ih
    exact ⟨le,by omega,by omega,account⟩

theorem completed (ok : Valid c)
    (h : Progress (missing c) [] added paid failures lostRepo lostControl) :
    ∀ i op, (i,Control.beginRevoke op) ∈ c.log →
      inherited c op ∨ op ∈ c.localOps ∨ op ∈ added := by
  apply sufficient ok
  intro op pending
  apply Classical.byContradiction
  intro absent
  have := ((accounting h).2.2.2 op).mpr ⟨pending,absent⟩
  contradiction

theorem coupled (ok : Valid c) (initialRepo : head ≤ normalMaxRepoOrdinal)
    (h : Progress (missing c) left added paid failures lostRepo lostControl)
    (budget : failures ≤ retryMargin)
    (settled : settledFrames + stillOpen ≤ (unfinalized c.log c.tip).length) :
    repoRoom (head+paid+lostRepo) left.length (retryMargin-failures) ∧
    CanBeginRestore (c.tip+settledFrames+lostControl) stillOpen := by
  obtain ⟨cost,repo,control,_⟩ := accounting h
  have upper := (sparse ok).2
  have active : (unfinalized c.log c.tip).length ≤ maxOpen := (room ok.won).1
  have tip : c.tip ≤ normalMaxControlOrdinal := by
    have seq := ok.won
    generalize c.frames = fs, c.tip = n at seq ⊢
    cases seq with
    | start => exact Nat.zero_le _
    | win _ _ _ accepted =>
      simp [OpenOperations.check,guard,Option.bind_eq_some_iff] at accepted
      obtain ⟨_,_,_,_,_,yes,_⟩ := accepted
      exact (controlExact.mp yes).1
  rw [beginExact]
  unfold repoRoom
  unfold normalMaxRepoOrdinal maxOpen retryMargin maxSQL at initialRepo
  unfold normalMaxControlOrdinal recoveryOrdinalReserve maxSQL at tip
  unfold maxOpen at upper active
  unfold retryMargin at budget
  unfold maxSQL retryMargin
  omega

#print axioms finalCoverage
#print axioms exact
#print axioms sparse
#print axioms sufficient
#print axioms accounting
#print axioms completed
#print axioms coupled
end Wvn.CreditedRestore
