import PurgeInventory
import TargetNames
import OrphanAdmission

/- PS-WIRE-DEL-01. Refine one element of a frozen inventory with
   the actual DeleteIntentRecord and DeleteDoneRecord. Lost provider
   results leave either physical state possible. A crash drops the
   reply but preserves both durable stages and the actual object. -/
namespace Wvn.DeleteLedger
open PurgeRecovery DeleteRecords
open LogReplay (replay)
open WireCbor (Data)

structure State where
  durable : Record
  reply : Option Nat
  deriving DecidableEq

def initial (present : Bool) : State := ⟨⟨.open,present⟩,none⟩

inductive Event where
  | start (pins : List Nat)
  | erased (received : Bool)
  | absent
  | uncertain
  | finish (record : Data)
  | crash

def project (q : Attempt) (epoch : Nat) (s : State) : Event → Option (Action × Option Nat)
  | .start pins => do
    guard (pins.all (fun p => decide (p ≤ epoch)))
    return (.begin epoch pins,none)
  | .erased received => some (.delete,if received then some 0 else none)
  | .absent => do
    guard (s.durable.present = false)
    return (.delete,some 1)
  | .uncertain => if s.durable.stage = .intent then some (.crash,none) else none
  | .finish record => do
    let r ← confirm q record
    guard (s.reply = some r)
    return (.confirm r,none)
  | .crash => some (.crash,none)

def perform (q : Attempt) (epoch : Nat) (s : State) (e : Event) : Option State := do
  let (a,ack) ← project q epoch s e
  return ⟨← step s.durable a,ack⟩

def ready (s : State) := s.durable = ⟨.done,false⟩

theorem refinement (ok : perform q epoch s e = some t) :
    ∃ a, project q epoch s e = some (a,t.reply) ∧ step s.durable a = some t.durable := by
  simp [perform,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,p,_,u,rfl⟩ := ok
  exact ⟨_,p,u⟩

theorem maps (ok : replay (perform q epoch) s events = some t) :
    ∃ xs, xs.length = events.length ∧ replay step s.durable xs = some t.durable := by
  induction events generalizing s with
  | nil => cases ok; exact ⟨[],rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨v,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [e]) (after := es) ok
    obtain ⟨a,_,same⟩ := refinement (q := q) (epoch := epoch) (s := s) (e := e) (t := v) left
    obtain ⟨xs,len,seq⟩ := ih right
    exact ⟨a::xs,by simp [len],by simpa [LogReplay.replay,same] using seq⟩

theorem alwaysSafe (ok : replay (perform q epoch) (initial was) events = some t) : safe t.durable := by
  obtain ⟨_,_,applied⟩ := maps ok
  exact durable applied (by simp [safe,initial])

theorem drained (ok : perform q epoch s (.start pins) = some t) (mem : i ∈ pins) : i = epoch := by
  obtain ⟨a,projected,applied⟩ := refinement ok
  simp [project,guard,Option.bind_eq_some_iff] at projected
  obtain ⟨bounds,rfl,_⟩ := projected
  simp [step] at applied
  exact Nat.le_antisymm (bounds _ mem) (reader applied.1.2 mem)

theorem receipt (ok : perform q epoch s (.finish record) = some t) :
    s.durable.stage = .intent ∧ s.durable.present = false ∧ ready t ∧
    ∃ outcome, s.reply = some outcome ∧ (outcome = 0 ∨ outcome = 1) ∧
      ∃ ms < LogBounds.M, record = done q outcome ms := by
  obtain ⟨a,projected,applied⟩ := refinement ok
  simp [project,guard,Option.bind_eq_some_iff] at projected
  obtain ⟨code,read,had,rfl,_⟩ := projected
  obtain ⟨st,absent,_,res⟩ := confirmed applied
  exact ⟨st,absent,res,code,had,(DeleteRecords.exact read).2⟩

theorem afterCrash : perform q epoch ⟨r,none⟩ (.finish record) = none := by
  simp [perform,project,guard,Option.bind_eq_some_iff]

theorem outside {q : Attempt} (validQ : valid q.target = true) (other : valid k = true) (separate : k ≠ q.target) :
    name k ≠ name q.target := fun eq => separate (TargetNames.distinct other validQ eq)

def recovery (q : Attempt) (s : State) (time : Nat) : List Event :=
  let finish := [Event.erased true,.finish (done q 0 time)]
  match s.durable.stage with
  | .open => .start [] :: finish
  | .intent => finish
  | .done => []

theorem recover (auth : parse raw = some q) (clock : time < LogBounds.M)
    (ok : replay (perform q epoch) (initial was) events = some s) :
    ∃ t, replay (perform q epoch) s (recovery q s time) = some t ∧ ready t := by
  have inv := alwaysSafe ok
  have result := issue (q := q) (authorized auth).1 (r := 0) (by decide) clock
  rcases s with ⟨⟨phase,b⟩,reply⟩
  cases phase <;> simp_all [recovery,replay,perform,step,project,allDrained,guard,ready,safe]

theorem doneStable (ok : replay (perform q epoch) s events = some t)
    (before : ready s) : ready t := by
  obtain ⟨events,_,exec⟩ := maps ok
  rw [before] at exec
  exact PurgeInventory.finalStage exec

#print axioms refinement
#print axioms maps
#print axioms alwaysSafe
#print axioms drained
#print axioms receipt
#print axioms afterCrash
#print axioms outside
#print axioms recover
#print axioms doneStable

end Wvn.DeleteLedger
