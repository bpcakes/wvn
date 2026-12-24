import LogBounds

/- PS-CORE-03. Logical journal time is a different coordinate from elapsed
   time at the old writer. A successful HEAD certifies the tip at a point
   between its invocation and its response. -/
namespace Wvn.ReadLease
open LogBounds

structure Local where
  request : Nat
  cursor : Nat
  held : Nat
  halted : Bool
  deriving DecidableEq, Repr

def eligible (s : Local) (now minOrdinalPlusOne : Nat) : Bool :=
  !s.halted && decide (0 < s.held ∧ s.request ≤ now ∧ now - s.request < 10000 ∧
    minOrdinalPlusOne ≤ s.cursor)

theorem admission : eligible s u m = true ↔
    s.halted = false ∧ 0 < s.held ∧ s.request ≤ u ∧ u < s.request + 10000 ∧ m ≤ s.cursor := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor <;> rintro ⟨one,two,three,four,five⟩ <;> exact ⟨one,two,three,by omega,five⟩

theorem boundedAge (ok : eligible s now m = true) (cert : s.request ≤ sampledAt)
    (replaced : sampledAt ≤ change) (stale : change ≤ now) :
    now - change < 10000 := by
  rw [admission] at ok
  omega

theorem minSeenFences (miss : s.cursor ≤ ordinal) :
    eligible s now (ordinal + 1) = false := by
  simp only [← Bool.not_eq_true, admission]
  omega

theorem halted (stop : s.halted = true) : eligible s now m = false := by
  simp [eligible,stop]

theorem mandatoryRefresh (late : s.request+10000 ≤ now) :
    eligible s now m = false := by
  simp only [← Bool.not_eq_true, admission]
  omega

def old : Local := ⟨0,1,1,false⟩

-- A log-clock jump is allowed at real t=1. The next poll at t=5000 is
-- on time. No client cursor was supplied for the read at t=3.
theorem readAfterRevocation :
    claimOK 1 1000 2 11000 = true ∧
    0 < (1:Nat) ∧ 1 < (2:Nat) ∧ 2 < (3:Nat) ∧ 3 < (5000:Nat) ∧
    eligible old 3 0 = true ∧ eligible old 3 3 = false := by decide

theorem inclusiveBoundary :
    eligible old 9999 0 = true ∧ eligible old 10000 0 = false := by decide

-- Even renewing an uncontested lease needs a start-time rule or an
-- equivalent latency budget. An arbitrary delayed response is insufficient.
theorem lateHead (latency : Nat) (long : 10000 ≤ latency) :
    eligible {old with request := latency} latency 0 = true ∧
      eligible old latency 0 = false := by
  refine ⟨?_, mandatoryRefresh (by simpa [old] using long)⟩
  rw [admission]
  simp [old]

-- Inline probes for immediate authorization reads. The
-- check and the decision share the same journal linearization point.
def current (s : Local) (now m len epoch : Nat) : Bool :=
  eligible s now m && decide (len = s.cursor ∧ epoch = s.held)

theorem currentPrefix (ok : current s u m len epoch = true) :
    len = s.cursor ∧ epoch = s.held ∧ m ≤ len := by
  simp only [current, Bool.and_eq_true, decide_eq_true_eq, admission] at ok
  exact ⟨ok.2.1,ok.2.2,ok.2.1.symm ▸ ok.1.2.2.2.2⟩

theorem noStalePrefix (advanced : s.cursor < len) : current s u m len epoch = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  exact (Nat.ne_of_lt advanced) (currentPrefix valid).1.symm

#print axioms admission
#print axioms boundedAge
#print axioms minSeenFences
#print axioms halted
#print axioms mandatoryRefresh
#print axioms readAfterRevocation
#print axioms inclusiveBoundary
#print axioms lateHead
#print axioms currentPrefix
#print axioms noStalePrefix

end Wvn.ReadLease
