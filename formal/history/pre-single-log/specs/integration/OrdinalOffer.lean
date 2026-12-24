import LandingRetry
import AuthoritySlots
/- §§3.1 and 3.3. One conditional creation at the actual checked ordinal.
   Decide only the position and width question, after the frame has been
   prepared. A physically absent key above the contiguous head is a gap,
   never permission to leap over an intervening ordinal. -/
namespace Wvn.OrdinalOffer
open JournalFrame

def decideAt (checked head : Nat) : Option Bool :=
  if checked < maxSQL-1 ∧ checked ≤ head ∧ head < maxSQL then
    some (decide (checked = head))
  else none

theorem win : decideAt n m = some true ↔ CanAppend n ∧ n = m := by
  simp only [decideAt,CanAppend]
  split <;> simp <;> omega

theorem lost : decideAt n m = some false ↔ n < m ∧ m < maxSQL := by
  simp only [decideAt]
  split <;> simp <;> omega

theorem refuse : decideAt n m = none ↔ m < n ∨ maxSQL-1 ≤ n ∨ maxSQL ≤ m := by
  simp only [decideAt]
  split <;> simp <;> omega

variable {α : Type} {s : Store α} {f : Frame α}

theorem changed (won : decideAt f.ordinal (s f.shard).length = some true) :
    appendAt s f f.shard = s f.shard ++ [f] ∧ (appendAt s f f.shard).length < maxSQL ∧
    ∀ other, other ≠ f.shard → appendAt s f other = s other := by
  obtain ⟨fits,ready⟩ := win.mp won
  have yes : appendAt s f f.shard = s f.shard ++ [f] := by simp [appendAt,ready]
  refine ⟨yes,?_,fun other diff => by simp [appendAt,diff]⟩
  rw [yes,List.length_append]
  unfold CanAppend at fits
  simp
  omega

theorem unchanged (conflict : decideAt f.ordinal (s f.shard).length = some false) :
    appendAt s f = s :=
  delayed s (lost.mp conflict).1

theorem allOffers (valid : Valid v f q) (visible : v.cursor f.shard ≤ (s f.shard).length)
    (bound : (s f.shard).length < maxSQL) :
    decideAt f.ordinal (s f.shard).length = some (decide ((appendAt s f f.shard).length > (s f.shard).length)) := by
  have can : CanAppend f.ordinal := valid.width.1
  have le : f.ordinal ≤ (s f.shard).length := by rw [valid.contiguous]; exact visible
  rcases Nat.eq_or_lt_of_le le with fresh | late
  · have success := win.mpr ⟨can,fresh⟩
    rw [success,(changed (f := f) (s := s) success).1]
    simp
  · rw [lost.mpr ⟨late,bound⟩,delayed s late]
    simp

theorem survives (won : decideAt f.ordinal (s f.shard).length = some true)
    (later : Store α) (extendsLog : ∀ sh, (appendAt s f sh) <+: later sh)
    (width : (later f.shard).length < maxSQL)
    {retry : Frame α} (same : retry.shard = f.shard) (earlier : retry.ordinal ≤ f.ordinal) :
    decideAt retry.ordinal (later retry.shard).length = some false ∧
      appendAt later retry = later := by
  have inc := (extendsLog f.shard).length_le
  rw [(changed (f := f) (s := s) won).1,List.length_append] at inc
  have start := (win.mp won).2
  have hit : decideAt retry.ordinal (later retry.shard).length = some false := by
    rw [same,lost]
    exact ⟨by simp at inc; omega,width⟩
  exact ⟨hit,unchanged hit⟩

theorem projected (logs : ShardedReplay.Logs) (base : ShardedReplay.Image)
    (block : Frame ShardedReplay.Fact)
    (won : decideAt block.ordinal (logs block.shard).length = some true) :
    ShardedReplay.fold base (appendAt logs block) block.shard =
    JournalProjection.project (ShardedReplay.fold base logs block.shard)
      (block.entries.map (·.payload)) :=
  (ShardedReplay.projected base logs block (win.mp won).2).2

theorem physical {prefixLog events : AuthoritySlots.Log}
    (seen : AuthoritySlots.proposal (AuthoritySlots.view events) prefixLog)
    (can : CanAppend prefixLog.length) (width : events.length < maxSQL)
    (offer : AuthorityLog.Op) :
    ∃ b, decideAt prefixLog.length events.length = some b ∧
      AuthoritySlots.create (AuthoritySlots.view events) prefixLog.length offer =
        AuthoritySlots.view (if b then events ++ [offer] else events) := by
  rw [AuthoritySlots.refinement seen,AuthorityLog.appendAt]
  rcases Nat.eq_or_lt_of_le (AuthoritySlots.noHole seen) with ready | late
  · exact ⟨true,win.mpr ⟨can,ready⟩,by simp [ready]⟩
  · exact ⟨false,lost.mpr ⟨late,width⟩,by simp [Nat.ne_of_lt late]⟩

theorem rebindLoss (h : ReservationSweep.Hold)
    (other : ReservationSweep.inspect h t = .other) :
    decideAt h.checked t.cursor = some false := by
  have yes := ReservationSweep.projected (r := h) (t := t) (by simp [other])
    (by simp [other]) (by simp [other])
  exact lost.mpr ⟨yes.2.2.1,yes.2.2.2.1⟩

theorem endpoints : decideAt (maxSQL-2) (maxSQL-2) = some true ∧
    decideAt (maxSQL-2) (maxSQL-1) = some false ∧
    decideAt (maxSQL-1) (maxSQL-1) = none ∧ decideAt 2 1 = none := by decide

#print axioms win
#print axioms lost
#print axioms refuse
#print axioms changed
#print axioms unchanged
#print axioms allOffers
#print axioms survives
#print axioms projected
#print axioms physical
#print axioms rebindLoss
#print axioms endpoints
end Wvn.OrdinalOffer
