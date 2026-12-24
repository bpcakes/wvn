/- Heterogeneous Write-Actor items. D is the entire metadata and catalog
   view, E the outbox entry, R the outcome. A failed operation may have
   already changed arbitrary fields of its private copy. -/
namespace Wvn.Savepoints
variable {D E R : Type}

structure Attempt (D E R : Type) where
  tentative : D
  emitted : List E
  accepted : Bool
  response : R

abbrev Item (D E R : Type) := D → Attempt D E R

structure View (D E R : Type) where
  db : D
  events : List E
  replies : List R

def step (s : View D E R) (op : Item D E R) : View D E R :=
  let a := op s.db
  { db := if a.accepted then a.tentative else s.db
    events := if a.accepted then s.events ++ a.emitted else s.events
    replies := s.replies ++ [a.response] }

def run (s : View D E R) (ops : List (Item D E R)) := ops.foldl step s

theorem serial (s : View D E R) (a b : List (Item D E R)) :
    run s (a ++ b) = run (run s a) b := List.foldl_append

theorem rejected (s : View D E R) (i : Item D E R) (fail : (i s.db).accepted = false) :
    (step s i).db = s.db ∧ (step s i).events = s.events ∧
    (step s i).replies = s.replies ++ [(i s.db).response] := by simp [step,fail]

theorem siblings (s t : View D E R) (ops : List (Item D E R))
    (db : s.db = t.db) (outbox : s.events = t.events) :
    (run s ops).db = (run t ops).db ∧ (run s ops).events = (run t ops).events := by
  induction ops generalizing s t with
  | nil => exact ⟨db,outbox⟩
  | cons i ops ih =>
    exact ih (step s i) (step t i) (by simp [step,db]) (by simp [step,db,outbox])

theorem rollbackTo (s : View D E R) (pre post : List (Item D E R)) (i : Item D E R)
    (fail : (i (run s pre).db).accepted = false) :
    (run s (pre ++ i :: post)).db = (run s (pre ++ post)).db ∧
    (run s (pre ++ i :: post)).events = (run s (pre ++ post)).events := by
  rw [serial,serial s pre post]
  have h := rejected _ _ fail
  exact siblings _ _ post h.1 h.2.1

theorem linearReply (s : View D E R) (ops : List (Item D E R)) :
    ∃ delta, (run s ops).replies = s.replies ++ delta ∧ delta.length = ops.length := by
  induction ops generalizing s with
  | nil => exact ⟨[],by simp [run]⟩
  | cons i ops ih =>
    obtain ⟨tail,ordered,same⟩ := ih (step s i)
    refine ⟨(i s.db).response :: tail,?_,by simp [same]⟩
    change (run (step s i) ops).replies = _
    rw [ordered]
    simp [step]

def preserves (P : D → Prop) (i : Item D E R) :=
  ∀ s, P s → (i s).accepted = true → P (i s).tentative

theorem allPrefixes (P : D → Prop) (s : View D E R) (ops : List (Item D E R))
    (valid : P s.db) (safe : ∀ i, i ∈ ops → preserves P i) : P (run s ops).db := by
  induction ops generalizing s with
  | nil => exact valid
  | cons i ops ih =>
    apply ih (step s i) _ (fun j m => safe j (.tail _ m))
    simp only [step]
    split
    · exact safe i (.head _) _ valid (by assumption)
    · exact valid

-- A private prefix may be dropped by rollback or a crash. Each durable
-- boundary releases the matching catalog, outbox and ordered responses.
inductive History (s : View D E R) : List (Item D E R) → View D E R → Prop where
  | start : History s [] s
  | abort {xs t} (past : History s xs t) (lost : List (Item D E R)) (size : lost.length ≤ 32) :
      History s xs t
  | commit {xs t} (past : History s xs t) (group : List (Item D E R)) (size : group.length ≤ 32) :
      History s (xs ++ group) (run t group)

theorem durable {s t : View D E R} {xs : List (Item D E R)}
    (h : History s xs t) : t = run s xs ∧
    ∃ delta, t.replies = s.replies ++ delta ∧ delta.length = xs.length := by
  have eq : t = run s xs := by
    induction h with
    | start => rfl
    | abort _ _ _ ih => exact ih
    | commit _ _ _ ih => rw [serial,ih]
  exact ⟨eq,eq.symm ▸ linearReply s xs⟩

-- Time validity at statement execution alone entails no visibility-time bound.
theorem delayedCommit :
    ∃ checkTime expiry commitTime : Nat,
      checkTime < expiry ∧ checkTime ≤ commitTime ∧ ¬commitTime < expiry :=
  ⟨0,1,1,by decide⟩

#print axioms serial
#print axioms rejected
#print axioms siblings
#print axioms rollbackTo
#print axioms linearReply
#print axioms allPrefixes
#print axioms durable
#print axioms delayedCommit
end Wvn.Savepoints
