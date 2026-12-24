import RestoreBarrier
/- §§3.1, 8. An open revocation completes before the restore finalization.
   Another begins after installation. Repository 2 joins before its
   finalization and Repository 3 joins after it. -/
namespace Wvn.RestoreExample
open RestoreBarrier ControlPrefix ShardedReplay JournalFrame
open Revocation (Control Op ControlLog Finalized Recovered)

def first : Op := ⟨7,.signer 11,1⟩
def second : Op := ⟨8,.runner 12,5⟩
def barrier : Final := ⟨21,31,1,2,4,fun r => if r = 1 then some 1 else none⟩

def prior : ControlLog :=
  [(0,.create 1),(1,.beginRevoke first),(2,.beginRestore 21),(3,.finalizeRevoke first),
   (4,.finalizeRestore 21)]

def later : ControlLog :=
  [(5,.beginRevoke second),(6,.create 2),(7,.finalizeRevoke second),(8,.create 3)]

def row (p : Nat × Control) : Batch :=
  ⟨.control,p.1,if p.1 < 2 then 0 else 1,p.1,
    [⟨p.2,.control,p.1,fun _ => False,fun _ => True⟩]⟩

def view (p : Nat × Control) : View :=
  ⟨fun _ => False,fun _ => p.1,(row p).generation,100⟩

theorem single (p : Nat × Control) (small : p.1 ≤ 8) :
    FrameShape (view p) (row p) (fun _ => True) := by
  refine ⟨⟨trivial,rfl,rfl,?_,by simp [row],?_,?_,?_,?_⟩,rfl,?_,?_⟩
  · exact Nat.le_trans small (by decide : 8 ≤ 100)
  · simp [row]
  · simp [row]
  · simp [row]
  · simp [InRange,row,view,CanAppend,maxSQL]
    split <;> omega
  · simp [row]
  · simp [facts,row]
    grind

def repositories (r : Nat) : List (List RepoFact) :=
  if r = 1 then [[.syncControl first],[.repoBarrier 21 1 2],[.syncControl second]]
  else if r = 2 then [[.syncControl second]] else []

def history : Scan where
  begins := [beginOf barrier]
  finals := [barrier]
  control := prior ++ later
  syncedAt n r :=
    if n = 3 ∧ r = 1 then [first] else
    if n = 7 ∧ (r = 1 ∨ r = 2) then [second] else []
  repository := repositories
  projected r := (repositories r).length
  applied := 5
  tip := 9
  past := prior.map row
  suffix := later.map row

theorem left : Replay 0 history.past 5 := by
  change Replay 0 [row (0,.create 1),row (1,.beginRevoke first),row (2,.beginRestore 21),
    row (3,.finalizeRevoke first),row (4,.finalizeRestore 21)] 5
  repeat' refine Replay.next (single _ (by decide)) rfl ?_
  exact .done _

theorem right : Replay 5 history.suffix 9 := by
  change Replay 5 [row (5,.beginRevoke second),row (6,.create 2),row (7,.finalizeRevoke second),
    row (8,.create 3)] 9
  repeat' refine Replay.next (single _ (by decide)) rfl ?_
  exact .done _

theorem live (r : Nat) : Active history barrier r ↔ r = 1 := by
  simp [Active,Revocation.Active,Revocation.before,history,prior,later,barrier,eq_comm]

theorem one : Finalized history.control history.syncedAt first 3 := by
  refine ⟨by decide,⟨by decide,by decide,?_,?_⟩,?_⟩
  · simp [Revocation.before,history,prior,later]
  · rintro r ⟨i,h⟩
    simp [Revocation.before,history,prior,later] at h
    simp [history,h.2]
  · simp [history,prior,later]

theorem two : Finalized history.control history.syncedAt second 7 := by
  refine ⟨by decide,⟨by decide,by decide,?_,?_⟩,?_⟩
  · simp [Revocation.before,history,prior,later,first,second]
  · rintro r ⟨i,h⟩
    simp [Revocation.before,history,prior,later] at h
    rcases h with h|h <;> simp [history,h.2]
  · simp [history,prior,later]

theorem full : Recovered history.control history.syncedAt := by
  intro i op seen
  simp [history,prior,later] at seen
  rcases seen with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,3,one⟩
  · exact ⟨rfl,7,two⟩

theorem initial : Recovered (through history barrier) history.syncedAt := by
  intro i op seen
  simp [through,Revocation.before,history,prior,later,barrier] at seen
  obtain ⟨rfl,rfl⟩ := seen
  exact ⟨rfl,3,by decide,one.checked,by simp [through,Revocation.before,history,prior,later,barrier]⟩


theorem reopen : Reopen barrier (Identity barrier) (Identity barrier)
    (Active history barrier) history.refs (OpenRestore history barrier)
    (¬Recovered history.control history.syncedAt) False := by
  refine ⟨by decide,rfl,rfl,?_,?_,?_,fun no => no full,id⟩
  · intro r
    rw [live]
    simp [barrier]
  · intro r n slot
    simp [barrier] at slot
    obtain ⟨rfl,rfl⟩ := slot
    exact .head _
  · simp [OpenRestore,history,beginOf,barrier]

theorem projected (n r : Nat) (op : Op) (seen : op ∈ history.syncedAt n r) :
    ∃ j, history.seen r op j ∧ j < history.projected r := by
  simp only [history] at seen
  split at seen
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    obtain rfl := List.mem_singleton.mp seen
    exact ⟨0,.head _,by decide⟩
  split at seen
  · rename_i h
    obtain rfl := List.mem_singleton.mp seen
    rcases h with ⟨_,rfl|rfl⟩
    · exact ⟨2,.head _,by decide⟩
    · exact ⟨0,.head _,by decide⟩
  contradiction

theorem ready : Ready history barrier (Identity barrier) (Identity barrier) False := by
  refine ⟨by unfold Headroom CanBeginRestore CanAdd; decide,.head _,.head _,?_,?_,?_,reopen,initial,left,right,rfl,by decide,?_,?_,?_,?_,projected,?_,?_,?_⟩
  · simp [history]
  · simp [history,barrier,prior,later]
    grind
  · simp [history,beginOf]
  · simp [history,prior,later,beginOf,barrier,eq_comm]
  · simp [history,prior,later,barrier,eq_comm]
  · intro r
    by_cases h : r = 1
    · subst r
      exact ⟨by decide,by decide⟩
    · simp [history,barrier,installed,h]
  · intro n op hit
    simp [history,prior,later] at hit
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact one
    · exact two
  · simp [history,prior,later]
    grind
  · rintro r op ⟨i,n,created,won,earlier⟩ j
    intro hit
    simp [history,prior,later] at created won
    have length : j < (repositories r).length := by
      apply Classical.byContradiction
      intro opposite
      simp [Scan.seen,Scan.frame,history,List.getElem?_eq_none (Nat.le_of_not_gt opposite)] at hit
    rcases created with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases won with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> try omega
    all_goals simp [repositories] at length
    have : j = 0 := by omega
    subst j
    simp [Scan.seen,Scan.frame,history,repositories,first,second] at hit
  · intro n r op le seen active
    obtain rfl := (live r).mp active
    change n ≤ 4 at le
    have ne : n ≠ 7 := by omega
    simp [history,ne] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact ⟨0,.head _,by decide⟩

theorem syncThenBarrier :
    history.seen 1 first 0 ∧ history.refs 1 1 21 1 2 ∧
    (3,Control.finalizeRevoke first) ∈ history.control ∧ barrier.finalOrdinal = 4 :=
  ⟨.head _,.head _,one.won,rfl⟩

theorem registeredDuring :
    history.seen 1 second 2 ∧ history.seen 2 second 0 ∧
    history.inherited 3 second ∧ ¬history.inherited 2 second ∧
    history.applied + history.suffix.length = 9 := by
  refine ⟨.head _,.head _,⟨8,7,by decide,by decide,by decide⟩,?_,(replayToTip ready).1⟩
  simp [Scan.inherited,history,prior,later,first,second]

#print axioms single
#print axioms left
#print axioms right
#print axioms live
#print axioms one
#print axioms two
#print axioms full
#print axioms initial
#print axioms reopen
#print axioms projected
#print axioms ready
#print axioms syncThenBarrier
#print axioms registeredDuring
end Wvn.RestoreExample
