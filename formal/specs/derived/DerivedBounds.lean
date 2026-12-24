import SearchShard
import DagSlots
import ParentRank
import PublicationState

/- PS-WIRE-DER-01. Bind the graph arity to the submitted parents,
   then number occurrences in the global symbol stream. Page
   coordinates differ from the byte offsets within one file. -/
namespace Wvn.DerivedBounds
open ParentRank

theorem notLonger (parents seen : List Nat) : (unique seen parents).length ≤ parents.length := by
  induction parents generalizing seen with
  | nil => simp [unique]
  | cons p ps ih =>
    rw [unique]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (ih _)

theorem submitted (ok : PublicationState.admit v q = true) (vertex : SequenceWire.Digest → Nat)
    (base : Option Nat) : (rank base (q.parents.map vertex)).length ≤ 65 := by
  have count := (PublicationState.compareSet ok).2.2.2
  apply Nat.le_trans (notLonger _ _)
  cases base <;> simp <;> omega

theorem extend (ok : PublicationState.admit v q = true)
    (vertex : SequenceWire.Digest → Nat) (base : Option Nat)
    (past : DagSlots.ordered vs = true)
    (known : ∀ i ∈ base.toList ++ q.parents.map vertex, i < vs.length) :
    DagSlots.ordered (⟨rev, rank base (q.parents.map vertex)⟩ :: vs) = true := by
  have size := submitted ok vertex base
  simp only [DagSlots.ordered, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, once _ _, fun i h => known i ((membership _ _).mp h).1⟩,past⟩

def capacity : Nat := 2^32 * 65536

theorem split (small : i < capacity) :
    (SearchShard.shard i).1 < 2^32 ∧ (SearchShard.shard i).2 < 65536 ∧
    (SearchShard.shard i).1*65536 + (SearchShard.shard i).2 = i := by
  unfold capacity at small
  unfold SearchShard.shard
  omega

theorem ordered (lt : i < j) : (SearchShard.shard i).1 < (SearchShard.shard j).1 ∨
    (SearchShard.shard i).1 = (SearchShard.shard j).1 ∧
    (SearchShard.shard i).2 < (SearchShard.shard j).2 := by
  unfold SearchShard.shard
  omega

theorem last : SearchShard.shard (capacity - 1) = (4294967295,65535) ∧
    SearchShard.shard capacity = (4294967296,0) ∧
    SearchShard.shard 65536 = (1,0) := by decide

def representable (nameBytes beginPos endPos : Nat) :=
  decide (1 ≤ nameBytes ∧ nameBytes ≤ 1024 ∧ beginPos ≤ endPos ∧ endPos < LogBounds.M)

theorem longName : representable 1025 3 1028 = false := by decide

theorem largeOffset (atEnd : LogBounds.M ≤ p) : representable n p q = false := by
  simp only [representable,decide_eq_false_iff_not]
  omega

#print axioms notLonger
#print axioms submitted
#print axioms extend
#print axioms split
#print axioms ordered
#print axioms last
#print axioms longName
#print axioms largeOffset

end Wvn.DerivedBounds
