import DeleteLedger
import PackAttempts

/- PS-MUT-GC-01 and PS-CORE-03..04. An orphan decision binds the
   actual DeleteTarget and its authorization sample. The external
   provider supplies terminal disposition for a fenced population
   of outstanding operations. Age is not evidence of disposition. -/
namespace Wvn.DeleteFence
open DeleteRecords OrphanAdmission IncarnationCode
open WireCbor (Data)

def authorize (record : Data) (x : Sample) (s : DeleteCut.State) :
    Option (Attempt × DeleteCut.State) := do
  let q ← DeleteRecords.parse record
  let .pack k := q.target | none
  let e := (IncarnationCode.read k.incarnation).1
  guard (validFor e k.incarnation ∧ e ≤ x.owner ∧ q.observed = x.modified ∧
    q.authorized = x.now)
  return (q,← mark x s)

theorem tied (ok : authorize record x s = some (q,t)) :
    DeleteRecords.parse record = some q ∧
    (∃ k e, q.target = .pack k ∧ validFor e k.incarnation = true ∧ e ≤ x.owner) ∧
    q.observed = x.modified ∧ q.authorized = x.now ∧ mark x s = some t := by
  simp [authorize,Option.bind_eq_some_iff] at ok
  obtain ⟨q',typed,rest⟩ := ok
  split at rest
  · simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨ep,bound,age,atMark⟩,_,marked,rfl,rfl⟩ := rest
    exact ⟨typed,⟨_,_,by assumption,ep,bound⟩,age,atMark,by assumption⟩
  · contradiction

theorem safe (ok : authorize record x s = some (q,t))
    (before : DeleteCut.safe s)
    (after : LogReplay.replay (DeleteCut.step DeleteCut.both) t ops = some u) :
    q.observed + 86400000 < q.authorized ∧
    x.fenced + 600000 ≤ q.authorized ∧ x.owner = x.tipEpoch ∧
    x.applied = x.tipLen ∧ x.pending = false ∧
    s.puts = 0 ∧ s.offers = 0 ∧ s.active = false ∧ u.offers = 0 ∧ u.active = false := by
  obtain ⟨_,_,a,b,h⟩ := tied ok
  obtain ⟨old,wait,live,cut,idle,puts,offers,inactive⟩ := boundary h
  exact ⟨by omega,by omega,live,cut,idle,puts,offers,inactive,noCommit h before after⟩

theorem drained (ok : authorize record x s = some (q,t))
    (notLater : sent ≤ x.fenced) (terminal : settled ≤ sent + bound)
    (limit : bound ≤ 600000) : settled ≤ q.authorized := by
  obtain ⟨_,_,_,time,mark⟩ := tied ok
  rw [time]
  exact provider mark notLater (by omega)

theorem anotherEpoch {k : DeleteAuthority.Key} (ok : authorize record x s = some (q,t))
    (validKey : DeleteAuthority.valid k = true) (next : validFor e k.incarnation = true)
    (later : x.owner < e) : DeleteRecords.name q.target ≠ DeleteAuthority.physical k := by
  obtain ⟨parsed,⟨object,old,tag,formed,order⟩,_⟩ := tied ok
  have well := (authorized parsed).1
  intro address
  have same := TargetNames.distinct (b := .pack k) well validKey address
  rw [same] at tag
  cases tag
  simp only [validFor,decide_eq_true_eq] at next formed
  omega

theorem nextSerial {db : DeleteAuthority.Store α} {k : DeleteAuthority.Key}
    {pending : List DeleteAuthority.Intent} (fresh : IncarnationCode.fresh w = some (w',idStr))
    (newer : k.incarnation = idStr)
    (old : ∀ a ∈ pending, IncarnationCode.used w a.key.incarnation) :
    (pending.foldl DeleteAuthority.remove db) k = db k := by
  apply DeleteAuthority.fresh
  intro a m eq
  have used := old a m
  rw [← eq,newer] at used
  exact (newName fresh).1 used

theorem exactDrain : 60000 ≤ (600000 : Nat) ∧ 300000 < (600000 : Nat) := by decide
-- Unused serials, abandoned requests and skipped epochs make no
-- difference. Keep the start of every attempt, including timeouts.
theorem sparse (starts : List (Nat × Nat))
    (bounds : ∀ p ∈ starts, p.1 < LogBounds.M ∧ p.2 < U)
    (ordered : starts.Pairwise fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) :
    (starts.map fun p => IncarnationCode.name p.1 p.2).Nodup := by
  apply List.pairwise_map.mpr
  refine ordered.imp_of_mem ?_
  intro p q hp hq lt eq
  have same := noCollision (bounds p hp).1 (bounds p hp).2 (bounds q hq).1 (bounds q hq).2 eq
  omega

#print axioms tied
#print axioms safe
#print axioms drained
#print axioms anotherEpoch
#print axioms nextSerial
#print axioms exactDrain
#print axioms sparse

end Wvn.DeleteFence
