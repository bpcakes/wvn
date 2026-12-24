import RecoveryRounds
/- §3.1 Step 3. Construct a common recovery suffix over the closed
   Repository roster. Local payment schedules can differ. The control
   suffix uses one shared list of FinalizeRevokes in the same order.
   This is existence of a bounded schedule given successful I/O. -/
namespace Wvn.RecoveryRoster
open Revocation JournalFrame RecoveryBudget RecoverySet RecoveryRounds

def idle (c lost : Nat) (active : List Op) (n : Nat) (recorded : List Op) : State :=
  ⟨c,n,active,recorded,lost,.idle⟩

def scan (c lost : Nat) (active : List Op) (n : Nat) (recorded : List Op) : State :=
  ⟨c+1,n,active,recorded,lost,.scanning⟩

def installed (c lost : Nat) (active : List Op) (m : Nat) (out : List Op) : State :=
  ⟨c+2+active.length,m+1,[],out,lost,.finalized⟩

theorem counted (h : RecoverySet.Run active n db m out) :
    History (idle c lost active n db) (scan c lost active m out) := by
  induction h with
  | start => exact .next .start (.beginRestore rfl)
  | win _ check paid ih => exact .next ih (.payment rfl check paid)
  | rescan _ ih => exact .next ih .rescan

theorem control (active : List Op) (s : State)
    (h : History s ⟨k,m,active,out,lost,.fenced⟩) :
    History s ⟨k+active.length+1,m,[],out,lost,.finalized⟩ := by
  induction active generalizing k with
  | nil => exact .next h (.finalize rfl rfl)
  | cons x xs ih =>
    have step : History s ⟨k+1,m,xs,out,lost,.fenced⟩ :=
      .next h (.settle rfl [x] (by simp) (by simp [OpenOperations.consume]))
    rw [List.length_cons,show k+(xs.length+1)+1 = k+1+xs.length+1 by omega]
    exact ih step

structure Local (active : List Op) (n : Nat) (db : List Op) (m : Nat) (out : List Op) : Prop where
  paid : RecoverySet.Run active n db m out
  ready : offer m active out [] = true
  cost : m ≤ n + (due active db).length
  coverage : ∀ x ∈ active, x ∈ out
  previous : db <+: out

theorem fence (h : Local active n db m out) :
    History (idle c lost active n db) (installed c lost active m out) ∧ m+1 < maxSQL := by
  obtain ⟨_,_,clear,capacity⟩ := RecoverySet.exact.mp (barrier.mp h.ready)
  have cut : History (idle c lost active n db) ⟨c+1,m+1,active,out,lost,.fenced⟩ :=
    .next (counted h.paid) (.fence rfl clear.symm)
  have final := control _ _ cut
  rw [show c+1+active.length+1 = c+2+active.length by omega] at final
  exact ⟨final,by simp at capacity;exact capacity⟩

theorem affordable (budget : Budget (idle c lost active n db)) (limit : lost ≤ retryMargin) :
    CanBeginRestore c active.length ∧ ∃ m out, Local active n db m out := by
  have opened : Budget (scan c lost active n db) := keep budget (.beginRestore rfl)
  have available : plan n active db = some (due active db) := (room opened limit).2.2.2 rfl
  obtain ⟨m,out,paid,ready,le,covered⟩ := finish available
  exact ⟨(room budget limit).2.2.1 rfl,m,out,paid,ready,le,covered,
    (remaining available paid).choose_spec.2.2⟩

-- A closed roster is fixed at C_b. No additional member may enter
-- between this choice and FinalizeRestoreBarrier. The empty roster
-- still needs the two control slots, checked by Phase 3a.
theorem fanout {R : Type} (head : R → Nat) (db : R → List Op)
    (budget : ∀ r, Budget (idle c lost active (head r) (db r))) (limit : lost ≤ retryMargin)
    (beginOK : CanBeginRestore c active.length) :
    ∃ (barriers : R → Nat) (rows : R → List Op),
      c+2+active.length < maxSQL ∧
      (∀ r, Local active (head r) (db r) (barriers r) (rows r)) ∧
      (∀ r, History (idle c lost active (head r) (db r))
        (installed c lost active (barriers r) (rows r)) ∧ barriers r+1 < maxSQL) ∧
      (∀ x ∈ active, ∀ r, x ∈ rows r) := by
  have each (r) := (affordable (budget r) limit).2
  let m r := Classical.choose (each r)
  have phases (r) : ∃ out, Local active (head r) (db r) (m r) out := Classical.choose_spec (each r)
  let result r := Classical.choose (phases r)
  have ok (r) : Local active (head r) (db r) (m r) (result r) := Classical.choose_spec (phases r)
  exact ⟨m,result,(beginExact _ _).mp beginOK,ok,fun r => fence (ok r),
    fun x hit r => (ok r).coverage x hit⟩

theorem schedule {R : Type} [Nonempty R] (head : R → Nat) (db : R → List Op)
    (start : R → State) (initial : ∀ r, Budget (start r))
    (prefixes : ∀ r, History (start r) (idle c lost active (head r) (db r)))
    (limit : lost ≤ retryMargin) :
    c+2+active.length < maxSQL ∧ ∃ (barriers : R → Nat) (rows : R → List Op),
      (∀ r, barriers r+1 < maxSQL ∧ db r <+: rows r ∧
        barriers r ≤ head r + (due active (db r)).length ∧
        History (start r) (installed c lost active (barriers r) (rows r))) ∧
      (∀ x ∈ active, ∀ r, x ∈ rows r) := by
  have ok (r : R) := invariant (initial r) (prefixes r)
  obtain ⟨r⟩ := (inferInstance : Nonempty R)
  obtain ⟨barriers,rows,bound,localOK,hist,all⟩ :=
    fanout head db ok limit (affordable (ok r) limit).1
  refine ⟨bound,barriers,rows,?_,all⟩
  intro repo
  refine ⟨(hist repo).2,(localOK repo).previous,(localOK repo).cost,?_⟩
  have join {a b d} (ab : History a b) (bd : History b d) : History a d := by
    induction bd with
    | start => exact ab
    | next _ step ih => exact .next ih step
  exact join (prefixes repo) (hist repo).1

#print axioms counted
#print axioms control
#print axioms fence
#print axioms affordable
#print axioms fanout
#print axioms schedule
end Wvn.RecoveryRoster
