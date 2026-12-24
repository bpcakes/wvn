import Evidence
/- §§3.1, 6.3. All times are logical milliseconds. A stale UTC clock may
   lag the projected floor. We assume complete retrieval of all ceilings
   including those carried on successful restore Barriers. -/
namespace Wvn.ClockCeiling
open Evidence

def restore (system backup journal high : Nat) :=
  max (max system backup) (max journal high)

def advance (limit floor : Nat) : Option Nat :=
  if floor + 60000 ≤ limit then some (floor + 60000) else none

variable {system backup journal high now settled age : Nat}

theorem dominates (authorized : now ≤ high) :
    now ≤ restore system backup journal high := by
  unfold restore
  omega

theorem noRevival (authorized : now ≤ high) (expired : age < now - settled) :
    ¬Timely (restore system backup journal high) settled (some age) := by
  intro valid
  have within := valid.2 age rfl
  have ge := dominates (system := system) (backup := backup) (journal := journal) authorized
  omega

theorem liveBefore {deadline : Nat} (authorized : now ≤ high)
    (live : restore system backup journal high < deadline) : now < deadline :=
  Nat.lt_of_le_of_lt (dominates authorized) live

theorem checkedStep {limit next : Nat} (ok : advance limit now = some next) :
    now < next ∧ next ≤ limit := by
  unfold advance at ok
  split at ok
  · cases ok
    omega
  · contradiction

theorem overflow {limit : Nat} (full : limit < now + 60000) : advance limit now = none := by
  exact if_neg (Nat.not_le.mpr full)

-- Deliberately erase the recoverable ceiling to reproduce expired evidence becoming eligible again.
theorem lostCeiling :
    ¬Timely 100 30 (some 15) ∧ Timely (restore 40 20 30 0) 30 (some 15) ∧
    ¬Timely (restore 40 20 30 100) 30 (some 15) := by
  simp [Timely,restore]

-- A logical clock guarantee alone says nothing about actual elapsed UTC.
def repeated : Nat → Nat
  | 0 => 0
  | n+1 => restore 0 0 0 (repeated n + 60000)

theorem repeatedAdvance (n : Nat) : repeated n = n * 60000 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeated,restore,ih,Nat.succ_mul]

theorem skewBoundary :
    ¬Timely 0 60000 none ∧ Timely (restore 0 0 0 60000) 60000 none := by
  simp [Timely,restore]

#print axioms dominates
#print axioms noRevival
#print axioms liveBefore
#print axioms checkedStep
#print axioms overflow
#print axioms lostCeiling
#print axioms repeatedAdvance
#print axioms skewBoundary
end Wvn.ClockCeiling
