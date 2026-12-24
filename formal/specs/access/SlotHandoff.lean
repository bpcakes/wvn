import Watch
/- §8. The kernel's attestation of process termination and the result
   of a complete live content scan are host observations. -/
namespace Wvn.SlotHandoff
open Watch

structure Cut where
  old : Host.Lease
  fresh : Host.Lease
  stopped : Bool
  current : Bool
  isolated : Bool
  fullScan : Bool
  matchesTree : Bool

def issue (s : Cut) := s.stopped && s.current && s.isolated &&
  s.fullScan && s.matchesTree && decide (s.old.generation < s.fresh.generation)

theorem needsFence (uncertain : s.stopped = false) : issue s = false := by
  simp [issue,uncertain]

theorem handoff (ok : issue s = true) : s.stopped = true ∧ s.current = true ∧
    s.isolated = true ∧ s.fullScan = true ∧ s.matchesTree = true ∧
    s.old.generation < s.fresh.generation := by
  simpa only [issue,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem noUndo (ok : issue s = true) (skip : Path → Prop) (live saved : Host.Files Path Entry) :
    Host.undo s.fresh s.old skip live saved = live := by
  have gen := (handoff ok).2.2.2.2.2
  have ne : s.fresh ≠ s.old := fun h => (Nat.lt_irrefl _) (h ▸ gen)
  simp [Host.undo,ne]

theorem liveBytes (x : Seen) : bytes .reset x = x.liveBytes :=
  (milestones (by decide : Op.reset ≠ .read) x).2.2

#print axioms needsFence
#print axioms handoff
#print axioms noUndo
#print axioms liveBytes

end Wvn.SlotHandoff
