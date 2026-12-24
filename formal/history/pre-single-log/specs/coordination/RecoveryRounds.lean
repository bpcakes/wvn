import RecoverySet
/- §3.1. Project a recovery schedule onto the control shard and any
   one Repository. An interruption can happen on either side of the
   winning control finalization. Record counts are derived from steps.
   The origin is a cut satisfying the normal admission bounds. -/
namespace Wvn.RecoveryRounds
open Revocation JournalFrame RecoveryBudget RecoverySet

inductive Phase where
  | idle | scanning | fenced | finalized
  deriving DecidableEq

def controlCost : Phase → Nat
  | .idle => 0
  | .scanning | .fenced => 1
  | .finalized => 2

def repoCost : Phase → Nat
  | .idle | .scanning => 0
  | .fenced | .finalized => 1

structure State where
  ctrl : Nat
  repo : Nat
  active : List Op
  recorded : List Op
  lost : Nat
  phase : Phase

def debt (s : State) := due s.active s.recorded

def initial (c : CreditedRestore.Cut) (cursor : Nat) : State :=
  ⟨c.tip,cursor,ControlPrefix.unfinalized c.log c.tip,c.localOps,0,.idle⟩

-- The scanned variables survive failed installation. This projection
-- describes winners. A transport retry of the same ordinal costs zero.
inductive Step (s : State) : State → Prop where
  | beginRestore (before : s.phase = .idle) :
      Step s {s with ctrl := s.ctrl+1, phase := .scanning}
  | payment (before : s.phase = .scanning)
      (yes : offer s.repo s.active s.recorded batch = true) (pays : batch ≠ []) :
      Step s {s with repo := s.repo+1, recorded := s.recorded ++ batch}
  | otherWinner (before : s.phase = .scanning) (online : RecoveryBudget.repo s.repo = true) :
      Step s {s with repo := s.repo+1}
  | fence (before : s.phase = .scanning) (covered : debt s = []) :
      Step s {s with repo := s.repo+1, phase := .fenced}
  | settle (before : s.phase = .fenced) (batch : List Op)
      (width : 1 ≤ batch.length ∧ batch.length ≤ 32)
      (yes : OpenOperations.consume s.active batch = some left) :
      Step s {s with ctrl := s.ctrl+1, active := left}
  | finalize (before : s.phase = .fenced) (closed : s.active = []) :
      Step s {s with ctrl := s.ctrl+1, phase := .finalized}
  | interrupt (started : s.phase ≠ .idle) :
      Step s {s with phase := .idle, lost := s.lost+1}
  | rescan : Step s s

structure Budget (s : State) : Prop where
  distinct : (s.active.map Op.id).Nodup
  cap : s.active.length ≤ maxOpen
  sealedDebt : repoCost s.phase = 1 → debt s = []
  control : s.ctrl + s.active.length ≤ normalMaxControlOrdinal + maxOpen +
    2*s.lost + controlCost s.phase
  localBound : s.repo + (debt s).length ≤ normalMaxRepoOrdinal + maxOpen +
    s.lost + repoCost s.phase

theorem origin (ok : CreditedRestore.Valid c) (room : n ≤ normalMaxRepoOrdinal) :
    Budget (initial c n) := by
  have cap := (ControlHistory.room ok.won).1
  have upper := (CreditedRestore.sparse ok).2
  have tip : c.tip ≤ normalMaxControlOrdinal := by
    have seq := ok.won
    generalize c.frames = fs, c.tip = k at seq ⊢
    cases seq with
    | start => exact Nat.zero_le _
    | win _ _ _ accepted =>
      simp [OpenOperations.check,guard,Option.bind_eq_some_iff] at accepted
      obtain ⟨_,_,_,_,_,yes,_⟩ := accepted
      exact (controlExact.mp yes).1
  refine ⟨(ControlHistory.uniqueHistory ok.won).sublist
    ((ControlHistory.subscan c.log c.tip).map Op.id),cap,by simp [initial,repoCost],?_,?_⟩
  · simp [initial,controlCost]
    exact Nat.add_le_add tip cap
  · change n + (CreditedRestore.missing c).length ≤ normalMaxRepoOrdinal + maxOpen + 0 + 0
    omega

theorem consumeIDs (valid : OpenOperations.consume active batch = some left) :
    left.Sublist active := by
  induction batch generalizing active with
  | nil => simp [OpenOperations.consume] at valid; exact valid ▸ List.Sublist.refl _
  | cons x xs ih =>
    rw [OpenOperations.consume] at valid
    split at valid
    · exact (ih valid).trans List.erase_sublist
    · contradiction

theorem smaller (sublist : left.Sublist active) :
    (due left recorded).length ≤ (due active recorded).length :=
  (sublist.filter _).length_le

theorem keep (ok : Budget s) (step : Step s t) : Budget t := by
  have cc := ok.control
  have rc := ok.localBound
  have upper := ok.cap
  cases step with
  | rescan => exact ok
  | beginRestore before =>
    simp [before,controlCost,repoCost] at cc rc
    exact ⟨ok.distinct,upper,by simp [repoCost],by simp [controlCost]; omega,rc⟩
  | payment before yes pays =>
    obtain ⟨_,_,old,new,lt,_⟩ := progress yes pays
    have eq1 := (RecoverySet.exact.mp old).2.2.1
    have eq2 := (RecoverySet.exact.mp new).2.2.1
    rw [eq1,eq2] at lt
    exact ⟨ok.distinct,upper,by simp [before,repoCost],cc,by simp [debt] at *; omega⟩
  | otherWinner before online =>
    have new := (ordinal.mp online)
    have len := (sub s.active s.recorded).length_le
    exact ⟨ok.distinct,upper,by simp [before,repoCost],cc,by simp [debt]; omega⟩
  | fence before covered =>
    simp [before,controlCost,repoCost,covered] at cc rc
    exact ⟨ok.distinct,upper,fun _ => covered,cc,
      by simp [debt] at covered; simp [debt,covered,repoCost]; omega⟩
  | settle before batch width yes =>
    have lower := (OpenOperations.consumed yes).1
    have ss := consumeIDs yes
    have sealedDebt := ok.sealedDebt (by simp [before,repoCost])
    have le := smaller (recorded := s.recorded) ss
    simp [debt] at sealedDebt
    simp [sealedDebt] at le
    have noWork := le
    exact ⟨ok.distinct.sublist (ss.map _),Nat.le_trans ss.length_le upper,fun _ => noWork,by simp; omega,
      by simp [debt,sealedDebt,noWork] at rc ⊢; exact rc⟩
  | finalize before closed =>
    simp [before,controlCost,repoCost] at cc rc
    exact ⟨ok.distinct,upper,by simp [debt,due,closed],by simp [controlCost]; omega,rc⟩
  | interrupt _ =>
    have cmax : controlCost s.phase ≤ 2 := by cases s.phase <;> decide
    have rmax : repoCost s.phase ≤ 1 := by cases s.phase <;> decide
    exact ⟨ok.distinct,upper,by simp [repoCost],by simp [controlCost]; omega,
      by change s.repo + (debt s).length ≤ normalMaxRepoOrdinal + maxOpen + (s.lost+1)+0; omega⟩

inductive History (s : State) : State → Prop where
  | start : History s s
  | next (past : History s t) (step : Step t u) : History s u

theorem invariant (ok : Budget s) (run : History s t) : Budget t := by
  induction run with
  | start => exact ok
  | next _ step ih => exact keep ih step

theorem room (ok : Budget s) (margin : s.lost ≤ retryMargin) :
    s.ctrl < maxSQL ∧ s.repo < maxSQL ∧
    (s.phase = .idle → CanBeginRestore s.ctrl s.active.length) ∧
    (s.phase = .scanning → plan s.repo s.active s.recorded = some (debt s)) := by
  have cc := ok.control
  have rc := ok.localBound
  have cmax : controlCost s.phase ≤ 2 := by cases s.phase <;> decide
  have rmax : repoCost s.phase ≤ 1 := by cases s.phase <;> decide
  unfold normalMaxControlOrdinal recoveryOrdinalReserve maxOpen maxSQL at cc
  unfold normalMaxRepoOrdinal maxOpen retryMargin maxSQL at rc
  unfold retryMargin at margin
  refine ⟨by unfold maxSQL; omega, by unfold maxSQL; omega,?_,?_⟩
  · intro _
    rw [beginExact]
    unfold maxSQL
    omega
  · intro scan
    have free : repoCost s.phase = 0 := by rw [scan]; rfl
    refine RecoverySet.exact.mpr ⟨ok.cap,ok.distinct,rfl,?_⟩
    unfold maxSQL
    omega

#print axioms origin
#print axioms consumeIDs
#print axioms smaller
#print axioms keep
#print axioms invariant
#print axioms room
end Wvn.RecoveryRounds
