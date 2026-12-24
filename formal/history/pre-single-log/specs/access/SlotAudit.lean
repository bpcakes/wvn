import SlotHandoff
/- sharded MUT-SLOT-01/02. One current Slot. UID availability includes
   siblings. A positive audit is consumed on handoff. Crash discards
   that audit without changing the persistent retirement history. -/
namespace Wvn.SlotAudit

structure State where
  perUid : Bool
  uid : Nat
  lease : Nat
  spent : List Nat
  fenced : Bool
  hints : Bool
  deriving DecidableEq

inductive Loss where
  | overflow | droppedFlag | disconnect | sparseChange
  deriving DecidableEq

def invalidate (s : State) (_ : Loss) : State := {s with hints := false}
def reboot (s : State) := {s with fenced := false, hints := false}
def confirmed (s : State) (clear : Bool) := {s with fenced := clear}

def retire (s : State) (next : Nat) (occupied : List Nat) (fresh isolated : Bool) : Option State :=
  if s.perUid ∧ fresh ∧ isolated ∧ next ≠ s.uid ∧ next ∉ s.spent ∧ next ∉ occupied then
    some {s with uid := next, spent := s.uid :: s.spent, fenced := true, hints := false}
  else none

structure Reset where
  tokenRestricted : Bool
  current : Bool
  retained : Bool
  scanned : Bool
  equal : Bool
  deriving DecidableEq

def handoff (s : State) (r : Reset) (newLease : Nat) : Option State :=
  if s.fenced ∧ s.uid ∉ s.spent ∧ s.lease ≠ newLease ∧
     (r.tokenRestricted = true → s.perUid = true) ∧ r.current ∧ r.retained ∧ r.scanned ∧ r.equal
  then some {s with lease := newLease, fenced := false, hints := false}
  else none

theorem restart (s : State) (r : Reset) (n : Nat) :
    handoff (reboot s) r n = none ∧ (reboot s).hints = false ∧ (reboot s).spent = s.spent := by
  simp [handoff,reboot]

theorem unknown (s : State) (r : Reset) (n : Nat) :
    handoff (confirmed s false) r n = none := by simp [handoff,confirmed]

theorem noSame (mode : s.perUid = false) : retire s u xs fresh isolated = none := by
  simp [retire,mode]

theorem fresh (ok : retire s u xs freshDir separated = some t) :
    s.perUid = true ∧ freshDir = true ∧ separated = true ∧
    u ≠ s.uid ∧ u ∉ s.spent ∧ u ∉ xs ∧ t.uid = u ∧ t.spent = s.uid :: s.spent ∧
    t.fenced = true ∧ t.hints = false := by
  unfold retire at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem allowed (ok : handoff s r n = some t) :
    s.fenced = true ∧ s.uid ∉ s.spent ∧ s.lease ≠ n ∧
    (r.tokenRestricted = true → s.perUid = true) ∧
    r.current = true ∧ r.retained = true ∧ r.scanned = true ∧ r.equal = true ∧
    t.uid = s.uid ∧ t.spent = s.spent ∧ t.lease = n ∧ t.fenced = false ∧ t.hints = false := by
  unfold handoff at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    simp [h]
    exact h.2.2.2.1
  · contradiction

theorem isolated (replaced : retire s u siblings dir separated = some t)
    (granted : handoff t r n = some out) :
    SlotHandoff.issue ⟨s.perUid,r.tokenRestricted,false,dir,decide (s.uid = u),
      separated,r.current,r.retained,decide (s.lease ≠ n),r.scanned,r.equal⟩ = true := by
  obtain ⟨per,ready,safe,diff,_⟩ := fresh replaced
  have sameLease : t.lease = s.lease := by
    unfold retire at replaced
    split at replaced
    · cases Option.some.inj replaced; rfl
    · contradiction
  obtain ⟨_,_,changed,_,a,b,c,d,_⟩ := allowed granted
  rw [sameLease] at changed
  simp [SlotHandoff.issue,SlotHandoff.valid,SlotHandoff.separated,per,ready,safe,Ne.symm diff,changed,a,b,c,d]

inductive Step : State → State → Prop where
  | boot : Step s (reboot s)
  | loss (reason : Loss) : Step s (invalidate s reason)
  | audit (clear : Bool) : Step s (confirmed s clear)
  | cache : Step s {s with hints := true}
  | rotate (ok : retire s u xs dir separate = some t) : Step s t
  | issue (ok : handoff s r n = some t) : Step s t

inductive Trace : State → State → Prop where
  | start : Trace s s
  | next (steps : Trace s t) (step : Step t u) : Trace s u

theorem permanent (h : Trace s t) : s.spent ⊆ t.spent := by
  induction h with
  | start => exact fun _ h => h
  | next _ step ih =>
    cases step with
    | rotate ok =>
      rw [(fresh ok).2.2.2.2.2.2.2.1]
      exact fun _ h => List.mem_cons_of_mem _ (ih h)
    | issue ok =>
      rw [(allowed ok).2.2.2.2.2.2.2.2.2.1]
      exact ih
    | _ => exact ih

theorem nonReuse (first : retire s u xs dir separate = some t) (later : Trace t v)
    (ok : handoff v r n = some w) : w.uid ≠ s.uid := by
  have spent : s.uid ∈ t.spent := by simp [(fresh first).2.2.2.2.2.2.2.1]
  obtain ⟨_,notSpent,_,_,_,_,_,_,same,_⟩ := allowed ok
  intro eq
  apply notSpent
  rw [← same,eq]
  exact permanent later spent

-- Losing the watcher invalidates the whole cache. A silent missing
-- event has no observation until the host receives a loss indication.
def observed (s : State) (x : Watch.Seen) : Watch.Seen :=
  {x with overflow := x.overflow || !s.hints}

theorem lost (s : State) (reason : Loss) (op : Watch.Op) (x : Watch.Seen) :
    Watch.hashes op (observed (invalidate s reason) x) :=
  Watch.afterOverflow _ (by simp [observed,invalidate]) op

#print axioms restart
#print axioms unknown
#print axioms noSame
#print axioms fresh
#print axioms allowed
#print axioms isolated
#print axioms permanent
#print axioms nonReuse
#print axioms lost
end Wvn.SlotAudit
