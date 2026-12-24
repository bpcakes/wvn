/- §10. A retry preserves the logical operation. This check is
   conditional on the target's idempotence contract or a conclusive
   observation after the previous attempt has stopped. -/
namespace Wvn.TargetRecovery

inductive Outcome where | applied | unknown | absent (excludesLate : Bool)
  deriving DecidableEq

structure Permit where
  op : Nat
  stopped : Bool
  idempotent : Bool
  result : Outcome

def retry (p : Permit) (op : Nat) :=
  p.stopped && decide (p.op = op) &&
    (p.idempotent || decide (p.result = .absent true))

theorem stableOperation (ok : retry p opId = true) : p.stopped = true ∧ p.op = opId :=
  by simpa only [Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp ok).1

theorem definitive (ok : retry p opId = true) (ordinary : p.idempotent = false) :
    p.result = .absent true := by
  simpa [ordinary] using (Bool.and_eq_true_iff.mp ok).2

theorem pending (ordinary : p.idempotent = false) (late : p.result = .absent false) :
    retry p opId = false := by
  simp [retry,ordinary,late]

theorem unknown (ordinary : p.idempotent = false) (undecided : p.result = .unknown) :
    retry p opId = false := by
  simp [retry,ordinary,undecided]

#print axioms stableOperation
#print axioms definitive
#print axioms pending
#print axioms unknown

end Wvn.TargetRecovery
