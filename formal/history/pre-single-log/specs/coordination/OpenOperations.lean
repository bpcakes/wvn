import FrameDecision
/- §3.1 item 3. Revocation projection of an authenticated control
   prefix and a new frame at n. The full frame still needs the
   independent shape, roster, footprint and eligibility checks. -/
namespace Wvn.OpenOperations
open JournalFrame RecoveryBudget Revocation ControlPrefix

-- Keep distinct projections executable as separate functions in the
-- pinned Lean compiler. Both are exercised on mixed input in op 63.
@[noinline] def opening : Control → Option Op
  | .beginRevoke x => some x
  | _ => none

@[noinline] def closing : Control → Option Op
  | .finalizeRevoke x => some x
  | _ => none

def beginnings (log : ControlLog) := log.filterMap fun v => opening v.2
def endings (log : ControlLog) := log.filterMap fun v => closing v.2

def consume (active : List Op) : List Op → Option (List Op)
  | [] => some active
  | x :: xs =>
    if x ∈ active then consume (active.erase x) xs else none

theorem consumed {active exits left : List Op} (ok : consume active exits = some left) :
    left.length + exits.length = active.length ∧ ∀ x ∈ exits, x ∈ active := by
  induction exits generalizing active with
  | nil => simp [consume] at ok; simp [ok]
  | cons x xs ih =>
    rw [consume] at ok
    split at ok
    · rename_i hit
      obtain ⟨len,mem⟩ := ih ok
      rw [List.length_erase_of_mem hit] at len
      have := List.length_pos_of_mem hit
      refine ⟨by rw [List.length_cons]; omega,?_⟩
      intro y member
      rcases List.mem_cons.mp member with rfl | old
      · exact hit
      · exact List.mem_of_mem_erase (mem y old)
    · contradiction

theorem remaining {active exits left : List Op} (unique : active.Nodup)
    (ok : consume active exits = some left) :
    ∀ x, x ∈ left ↔ x ∈ active ∧ x ∉ exits := by
  induction exits generalizing active with
  | nil => simp [consume] at ok; simp [ok]
  | cons x xs ih =>
    rw [consume] at ok
    split at ok
    · intro y
      rw [ih (unique.erase _) ok, List.mem_cons]
      by_cases same : y = x
      · subst y
        simp [unique.not_mem_erase]
      · simp [List.mem_erase_of_ne same,same]
    · contradiction

def check (n : Nat) (past proposed : ControlLog) : Option Nat := do
  let old := unfinalized past n
  let added := beginnings proposed
  let closed := endings proposed
  guard (proposed.length ≤ 32 ∧ ∀ e ∈ proposed, e.1 = n)
  guard ((added.map Op.id).Nodup ∧ (old.map Op.id).Nodup)
  guard (∀ x ∈ added, x.beginOrdinal = n ∧ x.id ∉ (beginnings (before past n)).map Op.id)
  let left ← consume old closed
  guard (control n old.length added.length closed.length = true)
  return left.length + added.length

theorem exact (ok : check n past proposed = some k) :
    let old := unfinalized past n
    let added := beginnings proposed
    let closed := endings proposed
    k = old.length + added.length - closed.length ∧
    k ≤ maxOpen ∧ n+1+2+k+retryMargin < maxSQL ∧
    (∀ x ∈ closed, x ∈ old) ∧ (∀ x ∈ added, x.beginOrdinal = n ∧
      x.id ∉ (beginnings (before past n)).map Op.id) := by
  simp [check,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,fresh,left,h,allowed,size⟩ := ok
  have := controlExact.mp allowed
  obtain ⟨len,matchAll⟩ := consumed h
  exact ⟨by omega,by omega,by omega,matchAll,by simpa using fresh⟩

theorem update {past batch : ControlLog} (prefixOnly : ∀ i c, (i,c) ∈ past → i < n)
    (same : ∀ i c, (i,c) ∈ batch → i = n) :
    x ∈ unfinalized (past ++ batch) (n+1) ↔
      (x ∈ unfinalized past n ∧ (n,Control.finalizeRevoke x) ∉ batch) ∨
        (n,Control.beginRevoke x) ∈ batch := by
  rw [ControlPrefix.openIff,ControlPrefix.openIff]
  constructor
  · rintro ⟨i,hit,early,missing⟩
    rcases List.mem_append.mp hit with old | new
    · have lt := prefixOnly _ _ old
      refine .inl ⟨⟨i,old,lt,fun j seen prior => ?_⟩,fun won => ?_⟩
      · have := missing j (List.mem_append.mpr (.inl seen)) prior
        omega
      · have := missing n (List.mem_append.mpr (.inr won)) lt
        omega
    · exact .inr ((same _ _ new) ▸ new)
  · rintro (⟨⟨i,old,early,missing⟩,absent⟩ | new)
    · refine ⟨i,List.mem_append.mpr (.inl old),by omega,?_⟩
      intro j hit prior
      rcases List.mem_append.mp hit with old | now
      · have := missing j old prior
        have := prefixOnly j _ old
        omega
      · exact (absent ((same _ _ now) ▸ now)).elim
    · exact ⟨n,List.mem_append.mpr (.inr new),by omega,fun j _ later => later⟩

theorem distinctCost {α : Type} [DecidableEq α] {ids flat : List α} (unique : ids.Nodup) (all : ∀ i : α, i ∈ ids → i ∈ flat) :
    ids.length ≤ flat.length := by
  induction ids generalizing flat with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have mem := all i (by simp)
    have bound := ih rest (flat := flat.erase i) (by
      intro j hit
      have ne : j ≠ i := fun eq => fresh (eq ▸ hit)
      exact (List.mem_erase_of_ne ne).mpr (all j (List.mem_cons_of_mem _ hit)))
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at bound
    rw [List.length_cons]
    omega

#print axioms consumed
#print axioms remaining
#print axioms exact
#print axioms update
#print axioms distinctCost
end Wvn.OpenOperations
