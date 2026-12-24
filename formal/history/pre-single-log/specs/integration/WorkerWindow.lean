import LandingWorker
import WindowExample
/- Nonempty L1 and L2 admissions for the ownerless expiry control.
   Two Changes, an actual narrow Receipt, positive generation and a
   durably projected SequenceIssue. Only ownership has been lost. -/
namespace Wvn.WorkerWindow
open WindowExample QualifiedLanding Window Evidence ReservationSweep LandingWorker

def start := {row with generation := 1}
def image (n : Nat) := {view with generation := 1,cursor := fun _ => n}
def unrelated : JournalFrame.Frame JournalProjection.Entry :=
  ⟨.repo 1,0,1,100,[issue]⟩
noncomputable def afterIssue := ShardedReplay.replay start [unrelated]
noncomputable def atTime (t n : Nat) :=
  {req with generation := 1,checked := n,maxReservationMs := 1,context := {req.context with now := t}}

theorem issueAdmitted :
    JournalFrame.Valid (image 0) unrelated (fun e => e = issue.payload) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · change 100 ≤ 120; decide
  · change 1 ≤ 1; decide
  · change 1 ≤ 32; decide
  · simp [unrelated,issue]
  · simp [unrelated]
  · change 0 < JournalFrame.maxSQL - 1 ∧ 1 < JournalFrame.maxSQL ∧ 120 < JournalFrame.maxSQL
    decide

theorem earlier : Matches (atTime 99 0).context small nResult nBinding := by
  refine ⟨.inl rfl,⟨⟨rfl,rfl,rfl⟩,rfl⟩,.inl rfl,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,⟨0,rfl,rfl⟩,⟨?_,id⟩,⟨rfl,by
      intro n h
      have eq : (1:Nat) = n := Option.some.inj h
      subst n
      exact Nat.le_refl 1⟩⟩
  · intro yes
    exact False.elim (Bool.false_ne_true (Eq.symm yes))
  · change Timely 99 98 (some 2)
    exact ⟨by decide,by simp⟩

theorem checks (rev : Nat) : requirements (registry [pair]) rev (atTime 99 0).context
    rules.landing [nResult] := by
  intro x mem
  have eq : x = small := List.mem_singleton.mp mem
  subst x
  exact ⟨_,.head _,⟨rfl,rfl,by change (1:Nat) ≠ 0; decide,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,nBinding,earlier,fun _ => ⟨pair,successful⟩⟩

theorem l1 : Admitted start (image 0) (atTime 99 0) := by
  have h := admitted
  exact ⟨h.current,h.native,h.authority,h.exclusive,⟨rfl,rfl⟩,h.owned,rfl,
    by change 99 ≤ 120; decide,h.nonempty,h.bounded,h.distinctBase,h.unique,h.exactChain,
    h.stack,fun c hit => by
      have a := h.each c hit
      exact ⟨a.repo,a.trees,a.tip,a.sole,a.history,a.attestation,a.clean,a.irreversible,a.review,
        a.path,a.signed,a.independent,a.solo,a.policy⟩,
    h.both,h.roles,h.taint,h.parity,fun _ _ => rfl,by change 99 < 101; decide,h.writable,
    by change JournalFrame.CanAdd 99 1; unfold JournalFrame.CanAdd; decide,
    h.owners,checks _,checks _,h.introduced⟩

theorem l2 : Admitted afterIssue (image 1) (atTime 100 1) := by
  have h := admitted
  exact ⟨h.current,h.native,h.authority,h.exclusive,⟨rfl,rfl⟩,h.owned,rfl,h.clock,
    h.nonempty,h.bounded,h.distinctBase,h.unique,h.exactChain,h.stack,
    fun c hit => by
      have a := h.each c hit
      exact ⟨a.repo,a.trees,a.tip,a.sole,a.history,a.attestation,a.clean,a.irreversible,a.review,
        a.path,a.signed,a.independent,a.solo,a.policy⟩,
    h.both,h.roles,h.taint,h.parity,h.consumers,h.live,by change RecoveryBudget.repo 1 = true; decide,
    by change JournalFrame.CanAdd 100 1; unfold JournalFrame.CanAdd; decide,
    h.owners,h.baseChecks,h.tipChecks,h.introduced⟩

def old : Hold := ⟨5,1,0,99,100⟩
def worker : LandingWorker.Context := ⟨false,false,0,120⟩
def suffix := LandingRetry.tape old [unrelated]
def fresh : Retry := ⟨100,1,true⟩

theorem incident :
    reserve (atTime 99 0) = old ∧ LandingRetry.SameWindow old suffix (atTime 100 1) ∧
    fresh = LandingRetry.offerFor (atTime 100 1) ∧ due worker old fresh.now = true ∧
    after .rfc worker old (some old) suffix suffix.cursor fresh = .rejected ∧
    after .relaxed worker old (some old) suffix suffix.cursor fresh =
      .rebind (reserve (atTime 100 1)) := by
  refine ⟨rfl,⟨rfl,rfl,rfl,by change 99 ≤ 100; decide⟩,rfl,?_⟩
  exact conflict (c := worker) (fresh := fresh) (t := suffix) (r := old) (live := some old)
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms issueAdmitted
#print axioms earlier
#print axioms checks
#print axioms l1
#print axioms l2
#print axioms incident
end Wvn.WorkerWindow
