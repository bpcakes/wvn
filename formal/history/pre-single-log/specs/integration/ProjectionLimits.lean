import TraceSpec
/- sharded PROJ-00/01/04/05. Both normative documents use Action and
   the same five Stutter reasons. Deleted-coordinate tests serve as
   controls for any proposed reduction of the shared state. -/
namespace Wvn.ProjectionLimits
open TraceSpec

inductive Label where
  | cache | telemetry | heartbeat | query | staleSweep | ignoreStaleReport | landing
  deriving DecidableEq

def classify : Label → Tag Label
  | .cache => .stutter .cacheHit
  | .telemetry => .stutter .telemetryFlush
  | .heartbeat => .stutter .idleHeartbeat
  | .query => .stutter .readOnlyQuery
  | .staleSweep | .ignoreStaleReport => .stutter .ignoredNoOpInput
  | .landing => .action .landing

theorem exhaustive (why : Reason) : ∃ label, classify label = .stutter why := by
  cases why with
  | cacheHit => exact ⟨.cache,rfl⟩
  | telemetryFlush => exact ⟨.telemetry,rfl⟩
  | idleHeartbeat => exact ⟨.heartbeat,rfl⟩
  | readOnlyQuery => exact ⟨.query,rfl⟩
  | ignoredNoOpInput => exact ⟨.staleSweep,rfl⟩

theorem agreement {m : Machine S Label} (x : Label) (unchanged : x ≠ .landing) :
    allowed m s (classify x) t ↔ s = t := by
  cases x <;> simp_all [classify,allowed]

theorem ignored (m : Machine S Label) (s : S) :
    allowed m s (classify .staleSweep) s ∧ allowed m s (classify .ignoreStaleReport) s := ⟨rfl,rfl⟩

theorem namedStutter {m : Machine S Label} :
    ¬allowed m s (.action .ignoreStaleReport) s := fun h => h.1 rfl

-- Negative control for the old action-only interpretation referenced
-- in sharded PROJ-00. A named ignored Action cannot be an identity edge.
theorem incompatibility {m : Machine S Label} :
    allowed m s (classify .ignoreStaleReport) s ∧
    ¬allowed m s (.action .ignoreStaleReport) s :=
  ⟨rfl,namedStutter⟩

theorem heartbeat (m : Machine S Label) (s : S) : allowed m s (classify .heartbeat) s := rfl

-- Projecting an event delta from two endpoints requires observations of
-- both endpoints. A function of equal retained inputs can never separate
-- two distinct answers, whether or not a digest is carried as well.
theorem determined {erase : S → C} {answer : S → A}
    (same : erase x = erase y) (different : answer x ≠ answer y) :
    ¬∃ alpha : C → A, ∀ s, alpha (erase s) = answer s := by
  rintro ⟨f,correct⟩
  exact different ((correct x).symm.trans ((congrArg f same).trans (correct y)))

structure Extra (C : Type) where
  declared : C
  replies : List Nat
  receipts : List Nat
  outbox : List Nat

-- Erasing a reply, Receipt or outbox coordinate generally loses
-- observable state. All three are explicit in Wal.
theorem missing {C : Type} (declared : C) :
    (¬∃ f : C → List Nat, ∀ s : Extra C, f s.declared = s.replies) ∧
    (¬∃ f : C → List Nat, ∀ s : Extra C, f s.declared = s.receipts) ∧
    (¬∃ f : C → List Nat, ∀ s : Extra C, f s.declared = s.outbox) := by
  let a : Extra C := ⟨declared,[],[],[]⟩
  let b : Extra C := ⟨declared,[1],[2],[3]⟩
  exact ⟨determined (x := a) (y := b) rfl (by simp [a,b]),
         determined (x := a) (y := b) rfl (by simp [a,b]),
         determined (x := a) (y := b) rfl (by simp [a,b])⟩

def emitted {C : Type} (before after : Extra C) := after.outbox.drop before.outbox.length

theorem delta (before after : Extra C) (appended : after.outbox = before.outbox ++ xs) :
    emitted before after = xs := by simp [emitted,appended]

theorem stale (s : Extra C) : emitted s s = [] := by simp [emitted]

theorem batch (a b c : Extra C) (ab : b.outbox = a.outbox ++ xs) (bc : c.outbox = b.outbox ++ ys) :
    emitted a c = emitted a b ++ emitted b c := by
  rw [delta a b ab,delta b c bc]
  apply delta
  simp [ab,bc]

-- Dropping an old prefix is correct within one append-only lineage.
-- Replacing the database can shorten the list and invalidate this law.
theorem restoreBoundary (c : C) :
    let a : Extra C := ⟨c,[],[],[1,2]⟩
    let b : Extra C := ⟨c,[],[],[3]⟩
    emitted a b = [] ∧ a.outbox ≠ b.outbox ∧ ¬∃ xs, b.outbox = a.outbox ++ xs := by
  simp [emitted]

#print axioms exhaustive
#print axioms agreement
#print axioms ignored
#print axioms namedStutter
#print axioms incompatibility
#print axioms heartbeat
#print axioms determined
#print axioms missing
#print axioms delta
#print axioms stale
#print axioms batch
#print axioms restoreBoundary
end Wvn.ProjectionLimits
