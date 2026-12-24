import QueueAllocation
import LandingGroup

/- PS-MUT-QUE-01, PS-PROJ-06. Committed allocation.
   All branches of one Repository share the serial. Caches and cleanup
   of landed entries do not participate in this counter. The wire reads
   only committed transitions, after idempotent retries have been
   resolved. Every frame sees a single pre-state. -/
namespace Wvn.QueueLedger
open WireCbor (Data)
open QueueBook (State Item apply)
open QueueAllocation (take fold high)
open LogReplay (replay)

structure Ledger where
  last : Nat
  branches : String → State

def start (last : Nat) : Ledger := ⟨last,fun _ => QueueBook.initial⟩
def atBranch (s : Ledger) (b : String) : State := {s.branches b with high := s.last}

inductive Change where
  | transition (number : Option Nat) (op : Data)
  | landed (changes : List String)

structure Event where
  branch : String
  effect : Change

def number (e : Event) :=
  match e.effect with
  | .transition n _ => n
  | .landed _ => none

def parse (repo : String) (raw : ByteArray) : Option (Option Event) := do
  let row ← RecordCbor.decode raw
  let tag ← LogSchemas.inspect row
  let .array [scope,_,fields] := row | none
  if QueueBook.str scope != some repo then return none
  if tag = 17 then
    let w ← LandingGroup.unpack row
    return some ⟨w.branch.2,.landed (w.rows.map LandingGroup.Row.change)⟩
  if tag != 16 then return none
  let .array (op::args) := fields | none
  guard (QueueBook.callerOnly op args)
  match op with
  | .array [.nat 0,.array (.nat n::.text b::_)] => return some ⟨b,.transition (some n) op⟩
  | .array [_,.array (.text b::_)] => return some ⟨b,.transition none op⟩
  | _ => none

def withdrawal : Change → Option String
  | .transition _ (.array [.nat 1,.array [_,.text k]]) => some k
  | _ => none

def separate (a b : Event) : Bool :=
  a.branch != b.branch || match withdrawal a.effect,withdrawal b.effect with
    | some x,some y => x != y
    | _,_ => false

def openFrame (repo : String) (raw : List ByteArray) : Option (List Event) := do
  let active := (← raw.mapM (parse repo)).filterMap id
  guard ((active.filterMap number).length ≤ 1 ∧ active.Pairwise (fun a b => separate a b = true))
  return active

def landed (q : State) (done : List String) : State :=
  let keep := fun name => decide (name ∉ done)
  {q with queue := q.queue.filter (fun x => keep x.change)
          landed := done ++ q.landed
          withdrawn := q.withdrawn.filter keep
          repair := q.repair.filter keep}

def update (s : Ledger) (b : String) (t : State) : Ledger :=
  ⟨t.high,fun a => if a = b then t else s.branches a⟩

def effect (s : Ledger) (e : Event) : Option State :=
  match e.effect with
  | .transition _ op => apply (atBranch s e.branch) e.branch op
  | .landed xs => some (landed (atBranch s e.branch) xs)

def step (s : Ledger) (e : Event) : Option Ledger := do
  let h ← (number e).elim (some s.last) (take s.last)
  let t ← effect s e
  guard (h = t.high)
  return update s e.branch t

def run (repo : String) (n : Nat) (frames : List (List ByteArray)) := do
  guard (n < LogBounds.M)
  let batches ← frames.mapM (openFrame repo)
  replay step (start n) batches.flatten

theorem oneAdmission (ok : openFrame repo raw = some batch) :
    (batch.filterMap number).length ≤ 1 ∧ batch.Pairwise (fun a b => separate a b = true) := by
  simp [openFrame,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,_,h,rfl⟩ := ok
  exact h

theorem survives :
    x ∈ (landed q done).queue ↔ x ∈ q.queue ∧ x.change ∉ done := by
  simp [landed]

theorem remembers (m : k ∈ done) : QueueBook.known (landed q done) k = true := by
  simp [QueueBook.known,landed,m]

theorem single (yes : step s e = some t) :
    (number e).elim (some s.last) (take s.last) = some t.last ∧
    ∀ b, b ≠ e.branch → (atBranch t b).queue = (atBranch s b).queue := by
  simp [step,Option.bind_eq_some_iff,guard] at yes
  obtain ⟨h,cut,u,_,eq,rfl⟩ := yes
  exact ⟨by rw [cut,eq]; rfl,fun _ miss => by simp [update,atBranch,miss]⟩

theorem history (ok : replay step s rows = some t) :
    fold s.last (rows.filterMap number) = some t.last := by
  induction rows generalizing s with
  | nil =>
    have st : some s = some t := ok
    cases Option.some.inj st
    rfl
  | cons x xs ih =>
    obtain ⟨u,first,tail⟩ := LogReplay.committedPrefixes step s t (before := [x]) (after := xs) ok
    have act := (single (show step s x = some u from first)).1
    rw [List.filterMap_cons]
    cases n : number x with
    | none =>
      have eq : s.last = u.last := Option.some.inj (by simpa [n] using act)
      rw [eq]
      exact ih tail
    | some k =>
      have inc : take s.last k = some u.last := by simpa [n] using act
      simp only [fold,inc,Option.bind_some]
      exact ih tail

theorem fresh (ok : replay step s rows = some t) :
    let ids := rows.filterMap number
    ids.Nodup ∧ t.last = max s.last (high ids) ∧
    ids = List.range' (s.last+1) ids.length := by
  have yes := history ok
  obtain ⟨series,_,highest⟩ := QueueAllocation.serial yes
  exact ⟨QueueAllocation.noReuse yes,highest,series⟩

theorem checkpoint (one : replay step s rows = some t) (two : replay step t suffix = some u) :
    (suffix.filterMap number).all (fun n => decide (t.last < n)) = true ∧
    ((rows ++ suffix).filterMap number).Nodup := by
  have rest : replay step s (rows ++ suffix) = some u := by rw [LogReplay.append,one]; exact two
  obtain ⟨_,_,seq⟩ := fresh two
  refine ⟨?_,(fresh rest).1⟩
  rw [seq,List.all_eq_true]
  intro n hn
  have := List.mem_range'.mp hn
  apply decide_eq_true
  omega

theorem exhausted (atEnd : s.last = LogBounds.M-1) (issue : number e = some n) :
    step s e = none := by
  have bad : take s.last n = none := by unfold take; split <;> first | rfl | omega
  simp [step,issue,bad]

#print axioms oneAdmission
#print axioms survives
#print axioms remembers
#print axioms single
#print axioms history
#print axioms fresh
#print axioms checkpoint
#print axioms exhausted

end Wvn.QueueLedger
