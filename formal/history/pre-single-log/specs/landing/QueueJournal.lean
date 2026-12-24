import QueueCodec
import Coordination
/- §§3.1, 7.2, 8. Project sys.queue_admissions for one Repository.
   Rows are the ordered Issue mappings from the authenticated shard.
   A retry can read its durable assignment. Only a new assignment can
   admit a QueueEntry. Restore never materializes a transient admission. -/
namespace Wvn.QueueJournal
open QueueAdmission JournalFrame Coordination

structure Row where
  repo : Nat
  request : Nat
  value : Nat

def fresh (repo : Nat) (s : Counter) (r : Row) :=
  r.repo = repo ∧ s.assigned r.request = none ∧ r.value = s.high + 1 ∧ QueueAdmission.Valid r.value

def applyRow (repo : Nat) (s : Counter) (r : Row) : Option Counter :=
  if r.repo = repo ∧ s.assigned r.request = none ∧ s.high < maxSQL-1 ∧ r.value = s.high+1
  then some (issue s r.request).1 else none

def replay (repo : Nat) (s : Counter) : List Row → Option Counter
  | [] => some s
  | r :: rest => (applyRow repo s r).bind fun t => replay repo t rest

structure Sound (s : Counter) : Prop where
  ledger : Good s
  bounded : s.high < maxSQL
  valid : ∀ k n, s.assigned k = some n → QueueAdmission.Valid n

structure Extends (s t : Counter) : Prop where
  high : s.high ≤ t.high
  keeps : ∀ k n, s.assigned k = some n → t.assigned k = some n

theorem origin : Sound initial :=
  ⟨by simp [Good,initial],by decide,by simp [initial]⟩

variable {s t u : Counter} {repo : Nat} {r : Row} {xs ys : List Row}

theorem applied : applyRow repo s r = some t ↔ fresh repo s r ∧ t = (issue s r.request).1 := by
  unfold applyRow fresh QueueAdmission.Valid
  split
  · next ok =>
    obtain ⟨id,new,space,number⟩ := ok
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨⟨id,new,number,by omega,by omega⟩,eq.symm⟩,fun h => h.2.symm⟩
  · next bad =>
    refine ⟨by intro eq; contradiction,?_⟩
    rintro ⟨⟨id,new,number,_,small⟩,_⟩
    exact False.elim (bad ⟨id,new,by omega,number⟩)

theorem advances (ok : applyRow repo s r = some t) :
    t.high = r.value ∧ s.high < t.high ∧ t.assigned r.request = some r.value ∧ Extends s t := by
  obtain ⟨⟨_,new,eq,_⟩,rfl⟩ := applied.mp ok
  have next : (issue s r.request).1.high = s.high+1 := by simp [issue,new]
  exact ⟨by rw [eq,next],by rw [next]; omega,by simp [issue,new,eq],
         by rw [next]; omega,fun _ _ h => stable h _⟩

theorem sound (prior : Sound s) (ok : applyRow repo s r = some t) : Sound t := by
  obtain ⟨next,_,recorded,keeps⟩ := advances ok
  obtain ⟨⟨_,new,_,bounds⟩,rfl⟩ := applied.mp ok
  refine ⟨safeIssue prior.ledger _,next ▸ bounds.2,?_⟩
  intro k n hit
  by_cases same : k = r.request
  · rw [same,recorded] at hit
    exact Option.some.inj hit ▸ bounds
  · exact prior.valid k n (by simpa [issue,new,same] using hit)

theorem splitCut (xs ys : List Row) :
    replay repo s (xs ++ ys) = (replay repo s xs).bind (fun c => replay repo c ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons h xs ih =>
    cases ok : applyRow repo s h <;> simp [replay,ok,ih]

theorem durable (prior : Sound s) (ok : replay repo s xs = some t) :
    Sound t ∧ Extends s t ∧ (∀ r ∈ xs, t.assigned r.request = some r.value) := by
  induction xs generalizing s with
  | nil =>
    cases ok
    exact ⟨prior,⟨Nat.le_refl _,fun _ _ h => h⟩,by simp⟩
  | cons h xs ih =>
    rw [replay] at ok
    obtain ⟨m,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,assigned,inc⟩ := advances step
    obtain ⟨good,later,all⟩ := ih (sound prior step) tail
    refine ⟨good,⟨Nat.le_trans inc.high later.high,fun k n hit => later.keeps k n (inc.keeps k n hit)⟩,?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | inTail
    · exact later.keeps _ _ assigned
    · exact all x inTail

structure Local where
  counter : Counter
  entries : List Key

def restore (repo : Nat) (cut : Local) (suffix : List Row) :=
  (replay repo cut.counter suffix).map fun c => Local.mk c []

theorem anyCut (prefixRows : replay repo initial xs = some s)
    (allRows : replay repo initial (xs ++ ys) = some t) (entries : List Key) :
    restore repo ⟨s,entries⟩ ys = some ⟨t,[]⟩ ∧ Extends s t ∧ Sound t ∧
    ∀ x ∈ xs ++ ys, t.assigned x.request = some x.value := by
  have ⟨good,_,complete⟩ := durable origin allRows
  rw [splitCut,prefixRows,Option.bind_some] at allRows
  exact ⟨by simp [restore,allRows],(durable (durable origin prefixRows).1 allRows).2.1,good,complete⟩

theorem retryAfterRestore (ok : replay repo initial xs = some s) (hit : r ∈ xs)
    (recovered : replay repo s ys = some t) (again : Row) (same : again.request = r.request) :
    issue t again.request = (t,r.value) ∧ applyRow repo t again = none := by
  obtain ⟨prior,_,known⟩ := durable origin ok
  have mapped := (durable prior recovered).2.1.keeps _ _ (known r hit)
  simp [issue,applyRow,same,mapped]

theorem laterAdmission (ok : replay repo initial xs = some s) (hit : r ∈ xs)
    (recovered : replay repo s ys = some t) (new : applyRow repo t row = some u) :
    r.value < row.value ∧ QueueAdmission.Valid row.value ∧
    ∀ bytes, QueueCodec.encode row.value = some bytes → QueueCodec.decode bytes ≠ some r.value := by
  obtain ⟨prior,_,known⟩ := durable origin ok
  have bound := prior.ledger.1 _ _ (known r hit)
  have last := (durable prior recovered).2.1.high
  have ⟨eq,greater,_,_⟩ := advances new
  refine ⟨by omega,(applied.mp new).1.2.2.2,?_⟩
  intro bytes now old
  have same := Option.some.inj ((QueueCodec.roundTrip.mpr now).symm.trans old)
  omega

theorem rebuild (prior : Sound s) (ok : replay repo s xs = some t)
    (past : History ⟨s.high,prior.bounded⟩ issued) :
    History ⟨t.high,(durable prior ok).1.bounded⟩ issued :=
  .recover past (durable prior ok).2.1.high

theorem disjoint (a b : Entry Row) (k : Nat) (wa : a.writes k) (wb : b.writes k) :
    ¬ Independent a b := fun ok => (ok k).1 wa |>.1 wb

#print axioms origin
#print axioms applied
#print axioms advances
#print axioms sound
#print axioms splitCut
#print axioms durable
#print axioms anyCut
#print axioms retryAfterRestore
#print axioms laterAdmission
#print axioms rebuild
#print axioms disjoint
end Wvn.QueueJournal
