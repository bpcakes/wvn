import OpenOperations
/- §3.1 item 3. Connect the post-frame calculation to an independent
   scan of the winning prefix. All accepted frames use the entire
   observed prefix, including any frame that won a collision. -/
namespace Wvn.ControlHistory
open Revocation ControlPrefix JournalFrame RecoveryBudget OpenOperations

def Unique (log : ControlLog) := ((beginnings log).map Op.id).Nodup
def Prior (log : ControlLog) (n : Nat) := ∀ i c, (i,c) ∈ log → i < n

theorem allPrior (h : Prior log n) : before log n = log :=
  List.filter_eq_self.mpr fun ⟨i,c⟩ hit => decide_eq_true (h i c hit)

theorem started :
    x ∈ beginnings log ↔ ∃ i, (i,Control.beginRevoke x) ∈ log := by
  rw [beginnings,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,c⟩,hit,eq⟩
    cases c <;> simp [opening] at eq
    exact ⟨i,eq ▸ hit⟩
  · rintro ⟨i,hit⟩
    exact ⟨(i,.beginRevoke x),hit,rfl⟩

theorem finished :
    x ∈ endings log ↔ ∃ i, (i,Control.finalizeRevoke x) ∈ log := by
  rw [endings,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,c⟩,hit,eq⟩
    cases c <;> simp [closing] at eq
    exact ⟨i,eq ▸ hit⟩
  · rintro ⟨i,hit⟩
    exact ⟨(i,.finalizeRevoke x),hit,rfl⟩

theorem subsetMap {g f : α → Option β} (included : ∀ a x, g a = some x → f a = some x)
    (xs : List α) : (xs.filterMap g).Sublist (xs.filterMap f) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    cases h : g a with
    | none =>
      cases h' : f a with
      | none => simpa [h,h'] using ih
      | some x => simpa [h,h'] using ih.cons x
    | some x => simpa [h,included a x h] using ih.cons₂ x

theorem subscan (log : ControlLog) (n : Nat) :
    (unfinalized log n).Sublist (beginnings log) := by
  refine List.Sublist.trans ?_
    ((List.filter_sublist (p := fun v : Nat × Control => decide (v.1 < n)) (l := log)).filterMap
      (fun v => opening v.2))
  apply subsetMap
  rintro ⟨i,c⟩ x hit
  cases c <;> simp only [opening,reduceCtorEq] at hit ⊢
  all_goals first | contradiction | split at hit <;> simp_all

theorem uniqueOps {xs : List Op} (h : (xs.map Op.id).Nodup) : xs.Nodup := by
  rw [List.Nodup,List.pairwise_map] at h
  exact h.imp fun neq same => neq (congrArg Op.id same)

theorem uniqueScan (unique : Unique log) (n : Nat) : (unfinalized log n).Nodup :=
  (uniqueOps unique).sublist (subscan log n)

theorem consumeUnique (unique : active.Nodup) (ok : consume active exits = some left) :
    left.Nodup ∧ ∀ x ∈ left, x ∈ active := by
  induction exits generalizing active with
  | nil => simp [consume] at ok; simp [←ok,unique]
  | cons x xs ih =>
    rw [consume] at ok
    split at ok
    · obtain ⟨uniq,covered⟩ := ih (unique.erase _) ok
      exact ⟨uniq,fun a h => List.mem_of_mem_erase (covered a h)⟩
    · contradiction

theorem projected {past batch : ControlLog} (prefixOnly : Prior past n)
    (accepted : check n past batch = some k) :
    (∀ i c, (i,c) ∈ batch → i = n) ∧ ((beginnings batch).map Op.id).Nodup ∧
    (∀ x ∈ beginnings batch, x.id ∉ (beginnings past).map Op.id) ∧
    ∃ left, consume (unfinalized past n) (endings batch) = some left ∧
      left.length + (beginnings batch).length = k := by
  simp [check,guard,Option.bind_eq_some_iff,allPrior prefixOnly] at accepted
  obtain ⟨⟨_,time⟩,⟨unique,_⟩,fresh,left,ok,_,size⟩ := accepted
  exact ⟨fun i c hit => time i c hit,unique,fun x hit => by
    simpa using (fresh x hit).2,left,ok,size⟩

theorem appendUnique (early : Prior past n) (unique : Unique past)
    (yes : check n past batch = some k) : Unique (past ++ batch) := by
  obtain ⟨_,same,fresh,_⟩ := projected early yes
  unfold Unique beginnings
  rw [List.filterMap_append,List.map_append,List.nodup_append]
  refine ⟨unique,same,?_⟩
  rintro a hit b hb rfl
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp hb
  exact fresh x member hit

theorem rescan (early : Prior past n) (unique : Unique past)
    (yes : check n past batch = some k) :
    (unfinalized (past ++ batch) (n+1)).length = k := by
  obtain ⟨same,newIds,fresh,left,paid,equation⟩ := projected early yes
  have old := uniqueScan unique n
  have current := uniqueScan (appendUnique early unique yes) (n+1)
  have rem := consumeUnique old paid
  have both : (left ++ beginnings batch).Nodup := by
    refine List.nodup_append.mpr ⟨rem.1,uniqueOps newIds,?_⟩
    rintro a hit b hb rfl
    have mem := (subscan past n).subset (rem.2 a hit)
    exact fresh a hb (List.mem_map.mpr ⟨a,mem,rfl⟩)
  have sameSet : ∀ x, x ∈ unfinalized (past ++ batch) (n+1) ↔ x ∈ left ++ beginnings batch := by
    intro x
    rw [update early same,List.mem_append,remaining old paid,started,finished]
    simp only [show ∀ c, (∃ i, (i,c) ∈ batch) ↔ (n,c) ∈ batch from fun c =>
      ⟨fun ⟨i,h⟩ => (same i c h) ▸ h,fun h => ⟨n,h⟩⟩]
  have equal := Nat.le_antisymm (distinctCost current (fun x => (sameSet x).mp))
    (distinctCost both (fun x => (sameSet x).mpr))
  rw [equal,List.length_append,equation]

-- Cursor and entry audit of the actual winning control frames. Eligibility
-- and authentication remain premises of FrameShape. A failed PUT adds no
-- frame here. Its competitor is the information needed for a rescan.
inductive Run : List Batch → Nat → Prop where
  | start : Run [] 0
  | win {history : List Batch} {n k : Nat} {f : Batch} {v : View} {q : Control → Prop}
      (past : Run history n) (shape : FrameShape v f q) (next : f.ordinal = n)
      (accepted : check n (events history) (facts f) = some k) :
      Run (history ++ [f]) (n+1)

theorem contiguous (h : Run frames n) : Replay 0 frames n := by
  induction h with
  | start => exact .done _
  | win _ shape next _ ih => exact join ih (.next shape next (.done _))

theorem scanned (h : Run frames n) : Prior (events frames) n :=
  fun _ _ hit => (interval (contiguous h) hit).2

theorem uniqueHistory (h : Run frames n) : Unique (events frames) := by
  induction h with
  | start => simp [Unique,beginnings,events]
  | win past _ _ accepted ih =>
      simpa [events] using appendUnique (scanned past) ih accepted

theorem boundBegin (h : Run frames n) (hit : (i,Control.beginRevoke op) ∈ events frames) :
    op.beginOrdinal = i := by
  induction h with
  | start => simp [events] at hit
  | @win history n k f v q past _ cursor accepted ih =>
    rw [show events (history ++ [f]) = events history ++ facts f by simp [events]] at hit
    rcases List.mem_append.mp hit with old | new
    · exact ih old
    have here := (projected (scanned past) accepted).1 _ _ new
    have fresh := (OpenOperations.exact accepted).2.2.2.2 op (started.mpr ⟨i,new⟩)
    exact fresh.1.trans here.symm

theorem winCount (h : Run frames n)
    (accepted : check n (events frames) (facts f) = some k) :
    (FrameDecision.budget (n+1) (events (frames ++ [f]))).1 = k := by
  simpa [FrameDecision.budget,events] using rescan (scanned h) (uniqueHistory h) accepted

theorem room (h : Run frames n) :
    (unfinalized (events frames) n).length ≤ maxOpen ∧
    n + 2 + (unfinalized (events frames) n).length + retryMargin < maxSQL := by
  cases h with
  | start => decide
  | win past _ _ accepted =>
    have facts := OpenOperations.exact accepted
    have count := winCount past accepted
    simp only [FrameDecision.budget] at count
    rw [count]
    exact ⟨facts.2.1,facts.2.2.1⟩

theorem canBegin (h : Run frames n) : BeginDecision frames n := by
  refine ⟨contiguous h,?_⟩
  apply (beginExact _ _).mpr
  have := (room h).2
  omega

theorem roomAfter (h : Run frames n) (loss : lost ≤ retryMargin)
    (progress : done ≤ (unfinalized (events frames) n).length) :
    CanBeginRestore (n+done+lost) ((unfinalized (events frames) n).length-done) := by
  have := (room h).2
  rw [beginExact]
  omega

#print axioms allPrior
#print axioms started
#print axioms finished
#print axioms subsetMap
#print axioms subscan
#print axioms uniqueOps
#print axioms uniqueScan
#print axioms consumeUnique
#print axioms projected
#print axioms appendUnique
#print axioms rescan
#print axioms contiguous
#print axioms scanned
#print axioms uniqueHistory
#print axioms boundBegin
#print axioms winCount
#print axioms room
#print axioms canBegin
#print axioms roomAfter
end Wvn.ControlHistory
