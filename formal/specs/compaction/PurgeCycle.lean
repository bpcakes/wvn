import PurgeScope
/- PS-WIRE-DEL-01. The provider hands over a frozen scan after all
   older refills have settled. Each target has its own intent and a
   projection of provider events in order. A checked earlier purge
   cannot give credit after that cache key is populated again. -/
namespace Wvn.PurgeCycle
open DeleteRecords (Attempt Target)
open DeleteLedger (State Event perform initial ready)
open PurgeScope (Cut includes work)
open LogReplay (replay)
open WireCbor (Data)

structure Job where
  intent : Data
  present : Bool
  events : List Event

structure Fence where
  cut : Cut
  epoch : Nat
  pins : List Nat
  scan : List Target
  inFlight : List Target
  used : List (Target × String)
  stopped : Bool

def frozen (c : Fence) :=
  c.stopped && decide (0 < c.epoch ∧ c.epoch < LogBounds.M ∧
    c.cut.ordinal < LogBounds.M - 2 ∧ c.scan.Nodup) &&
  c.scan.all DeleteRecords.valid &&
  !c.inFlight.any (includes c.cut) && PurgeRecovery.allDrained c.epoch c.pins

def resume (c : Fence) (j : Job) : Option (Attempt × State) := do
  let q ← DeleteRecords.parse j.intent
  guard (q.target ∈ work c.cut c.scan ∧ (q.target,q.id) ∉ c.used)
  return (q,← replay (perform q c.epoch) (initial j.present) j.events)

def complete (c : Fence) (j : Job) : Option Target := do
  let (q,s) ← resume c j
  guard (s.durable = ⟨.done,false⟩)
  return q.target

def acknowledge (c : Fence) (jobs : List Job) :=
  frozen c && (jobs.mapM (complete c)).any fun keys =>
    decide keys.Nodup && (work c.cut c.scan).all (fun k => decide (k ∈ keys))

theorem safe (yes : acknowledge c jobs = true) :
    c.stopped = true ∧ (∀ t ∈ c.inFlight, includes c.cut t = false) ∧
      ∀ p ∈ c.pins, c.epoch ≤ p := by
  have h := (Bool.and_eq_true_iff.mp yes).1
  simp only [frozen,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨stop,_⟩,_⟩,free⟩,pins⟩ := h
  exact ⟨stop,by simpa using free,fun _ m => PurgeRecovery.reader pins m⟩

theorem coverage {jobs : List Job} (run : jobs.mapM (complete c) = some keys) (key : k ∈ keys) :
    ∃ j ∈ jobs, complete c j = some k := by
  induction jobs generalizing keys with
  | nil => cases (show [] = keys from Option.some.inj run); simp at key
  | cons j js ih =>
    simp [Option.bind_eq_some_iff] at run
    obtain ⟨x,hit,tail,rest,rfl⟩ := run
    rcases List.mem_cons.mp key with eq|m
    · exact ⟨j,List.mem_cons_self,by rw [eq,hit]⟩
    · obtain ⟨y,i,yes⟩ := ih rest m
      exact ⟨y,List.mem_cons_of_mem _ i,yes⟩

theorem terminalOnly (act : PurgeRecovery.step s action = some t)
    (start : s.stage ≠ .done) (last : t.stage = .done) : ∃ n, action = .confirm n := by
  cases action with
  | begin e pins => simp [PurgeRecovery.step] at act; rw [← act.2] at last; contradiction
  | delete => simp [PurgeRecovery.step] at act; rw [← act.2] at last; contradiction
  | crash => cases act; contradiction
  | confirm r => exact ⟨r,rfl⟩

theorem receipt (ok : replay (perform q ep) s xs = some t)
    (start : s.durable.stage ≠ .done) (last : ready t) :
    ∃ r ms, r ≤ 1 ∧ ms < LogBounds.M ∧ Event.finish (DeleteRecords.done q r ms) ∈ xs := by
  induction xs generalizing s with
  | nil =>
    cases ok
    exact False.elim (start (congrArg PurgeRecovery.Record.stage last))
  | cons x xs ih =>
    obtain ⟨u,first,tail⟩ := LogReplay.committedPrefixes _ s t (before := [x]) (after := xs) ok
    have act : perform q ep s x = some u := first
    by_cases next : u.durable.stage = .done
    · obtain ⟨a,step,advance⟩ := DeleteLedger.refinement act
      obtain ⟨n,rfl⟩ := terminalOnly advance start next
      have kind : ∃ rec, x = .finish rec := by
        cases x
        case finish record => exact ⟨record,rfl⟩
        all_goals simp [DeleteLedger.project,Option.bind_eq_some_iff,guard] at step
      obtain ⟨rec,rfl⟩ := kind
      obtain ⟨_,_,_,out,_,terminal,ms,clock,rfl⟩ := DeleteLedger.receipt act
      exact ⟨out,ms,by omega,clock,List.mem_cons_self⟩
    · obtain ⟨r,m,b,l,mem⟩ := ih tail next
      exact ⟨r,m,b,l,List.mem_cons_of_mem _ mem⟩

theorem terminal (ok : acknowledge c jobs = true) (m : k ∈ c.scan) (need : includes c.cut k = true) :
    ∃ j ∈ jobs, ∃ q s, DeleteRecords.parse j.intent = some q ∧ q.target = k ∧
      (k,q.id) ∉ c.used ∧ replay (perform q c.epoch) (initial j.present) j.events = some s ∧
      s.durable.present = false ∧ ∃ r ms, r ≤ 1 ∧ ms < LogBounds.M ∧
      Event.finish (DeleteRecords.done q r ms) ∈ j.events := by
  simp only [acknowledge,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨_,keys,out,_,hits⟩ := ok
  have old := of_decide_eq_true (List.all_eq_true.mp hits k (List.mem_filter.mpr ⟨m,need⟩))
  obtain ⟨j,mem,step⟩ := coverage out old
  simp [complete,resume,Option.bind_eq_some_iff,guard] at step
  obtain ⟨q,s,⟨a,parse,⟨_,fresh⟩,trace,rfl⟩,done,rfl⟩ := step
  exact ⟨j,mem,a,s,parse,rfl,fresh,trace,congrArg PurgeRecovery.Record.present done,
    receipt trace (by simp [initial]) done⟩

theorem interrupted (ok : resume c j = some (q,s)) (clock : time < LogBounds.M) :
    ∃ rest, complete c {j with events := j.events ++ rest} = some q.target := by
  simp [resume,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,read,valid,events,rfl⟩ := ok
  obtain ⟨finished,after,ready'⟩ := DeleteLedger.recover read clock events
  refine ⟨DeleteLedger.recovery a s time,?_⟩
  unfold ready at ready'
  simp [complete,resume,read,valid.1,valid.2,LogReplay.append,events,after,ready',guard]

#print axioms safe
#print axioms coverage
#print axioms terminalOnly
#print axioms receipt
#print axioms terminal
#print axioms interrupted

end Wvn.PurgeCycle
