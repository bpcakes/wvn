import OrphanCut
/- sharded MUT-GC-01 and sharded PROJ-08. Integrate the serialized claim,
   conditional intent, late provider effect, optional completion,
   restoring an older WAL, and serving a retained key. Runs can
   interleave attempts at different physical keys without bound. -/
namespace Wvn.DeleteSafety
open DeleteScan

structure State where
  log : Log
  online : Bool
  wal : String → Prop
  retained : String → Prop
  objects : String → Prop

def init (objects : String → Prop) : State :=
  ⟨empty,true,fun _ => False,fun _ => False,objects⟩

def due (s : State) (i : Id) := s.log.issued i ∧ ¬s.log.arrived i

structure Safe (disk : Bool) (s : State) : Prop where
  trace : Run disk empty s.log
  fence : s.online = true → ∀ i, due s i → s.wal i.1
  readable : s.online = true → ∀ p, s.retained p → s.objects p ∧ ¬s.wal p

def retain (s : State) (p : String) := {s with retained := add s.retained p}
def remove {α : Type} (rows : α → Prop) (x y : α) := rows y ∧ y ≠ x

-- Each completed scan can be conservative. It may keep extra fences,
-- but can never reopen over a missing required object or an unresolved
-- physical attempt. The scanner reads neither issued nor arrived.
structure Scan (disk : Bool) (s t : State) (pages : List (List Object)) : Prop where
  observed : Listing s.log t.log pages
  events : Run disk s.log t.log
  stopped : ∀ i, t.log.issued i → s.log.issued i
  all : ∀ p, ∃ b, recover disk pages p = some b ∧ (b = true → t.wal p)
  reopen : ∀ p, t.retained p → t.objects p ∧ ¬t.wal p

inductive Step (disk : Bool) : State → State → Prop where
  | claim {s : State} {p stamp now cut}
      (ready : s.online = true)
      (read : OrphanCut.allow cut p stamp now = true)
      (atCommit : s.retained p → OrphanCut.live cut p now) :
      Step disk s {s with wal := add s.wal p}
  | intent {s : State} {x} {a : DeleteInventory.Attempt}
      (held : s.wal a.physical)
      (valid : origin disk x = some a)
      (fresh : ∀ y, s.log.rows y → x.path ≠ y.path) :
      Step disk s {s with log := put s.log x}
  | send {s : State} {x} {a : DeleteInventory.Attempt}
      (ready : s.online = true) (held : s.wal a.physical)
      (durable : s.log.rows x) (ok : origin disk x = some a)
      (first : ¬s.log.issued (key a)) :
      Step disk s {s with log := {s.log with issued := add s.log.issued (key a)}}
  | effect {s : State} {i} (inFlight : due s i) :
      Step disk s {s with objects := remove s.objects i.1,log := {s.log with arrived := add s.log.arrived i}}
  | done {s : State} {x} {a : DeleteInventory.Attempt} (definitive : s.log.arrived (key a)) (valid : confirms disk a x)
      (fresh : ∀ y, s.log.rows y → x.path ≠ y.path) :
      Step disk s {s with log := put s.log x}
  | publish {s : State} {p} (ready : s.online = true)
      (verified : s.objects p) (permitted : ¬s.wal p) :
      Step disk s (retain s p)
  | release {s : State} (p) : Step disk s {s with retained := remove s.retained p}
  | upload {s : State} (p) : Step disk s {s with objects := add s.objects p}
  | crash {s : State} (oldWal oldPins) :
      Step disk s {s with online := false,wal := oldWal,retained := oldPins}
  | scan {s t : State} {pages} (stopped : s.online = false) (facts : Scan disk s t pages) :
      Step disk s t
  | wait (s : State) : Step disk s s

theorem initial (disk : Bool) (objects : String → Prop) : Safe disk (init objects) := by
  exact ⟨.zero,fun _ _ h => False.elim h.1,fun _ _ h => False.elim h⟩

theorem preserved (ok : Safe disk s) (step : Step disk s t) : Safe disk t := by
  cases step with
  | wait => exact ok
  | claim ready read atCommit =>
    refine ⟨ok.trace,fun up i h => .inl (ok.fence up i h),?_⟩
    intro up p retained
    obtain ⟨present,free⟩ := ok.readable up p retained
    refine ⟨present,?_⟩
    rintro (old|rfl)
    · contradiction
    · exact (OrphanCut.decision.mp read).2.2.1 (atCommit retained)
  | intent _ valid fresh =>
    exact ⟨.next ok.trace (.mirror valid fresh),ok.fence,ok.readable⟩
  | send ready held durable valid first =>
    refine ⟨.next ok.trace (.send durable valid first),?_,ok.readable⟩
    rintro online i ⟨prior|rfl,late⟩
    · exact ok.fence online i ⟨prior,late⟩
    · exact held
  | @effect i delayed =>
    refine ⟨.next ok.trace (.effect delayed.1 delayed.2),?_,?_⟩
    · exact fun up j h => ok.fence up j ⟨h.1,fun f => h.2 (.inl f)⟩
    · intro up p protectedKey
      obtain ⟨present,free⟩ := ok.readable up p protectedKey
      exact ⟨⟨present,fun same => free (same.symm ▸ ok.fence up i delayed)⟩,free⟩
  | done definitive valid fresh =>
    exact ⟨.next ok.trace (.done definitive valid fresh),ok.fence,ok.readable⟩
  | publish ready verified permitted =>
    refine ⟨ok.trace,ok.fence,?_⟩
    rintro online p (before|rfl)
    · exact ok.readable online p before
    · exact ⟨verified,permitted⟩
  | release =>
    exact ⟨ok.trace,ok.fence,fun up p h => ok.readable up p h.1⟩
  | upload =>
    refine ⟨ok.trace,ok.fence,?_⟩
    intro up p pin
    obtain ⟨ready,h⟩ := ok.readable up p pin
    exact ⟨.inl ready,h⟩
  | crash => exact ⟨ok.trace,by simp,by simp⟩
  | scan _ facts =>
    refine ⟨append ok.trace facts.events,?_,fun _ => facts.reopen⟩
    rintro _ ⟨p,id⟩ ⟨sent,late⟩
    obtain ⟨b,read,hold⟩ := facts.all p
    exact hold (delayed ok.trace facts.events facts.observed read facts.stopped sent late)

inductive Steps (disk : Bool) (base : State) : State → Prop where
  | start : Steps disk base base
  | next {s t} (run : Steps disk base s) (ev : Step disk s t) : Steps disk base t

theorem reachable (history : Steps disk (init objects) s) : Safe disk s := by
  induction history with
  | start => exact initial disk objects
  | next _ ev ih => exact preserved ih ev

theorem noLateLoss (history : Steps disk (init objects) s) (up : s.online = true)
    (needed : s.retained p) : s.objects p ∧ ∀ id, ¬due s (p,id) := by
  have inv := reachable history
  obtain ⟨present,free⟩ := inv.readable up p needed
  exact ⟨present,fun id h => free (inv.fence up (p,id) h)⟩

-- Authorize service from a checked inventory. The WAL can keep older
-- reservations. No old reservation, even one no longer on the provider,
-- is evidence that all asynchronous attempts have completed.
structure Image where
  required : List String
  verified : List String
  previous : List String

def blocked (disk : Bool) (pages : List (List Object)) (db : Image) (p : String) : Bool :=
  db.previous.contains p || unsettled disk pages.flatten p

def permits (disk : Bool) (pages : List (List Object)) (db : Image) : Bool :=
  checked disk pages.flatten &&
    db.required.all fun p => db.verified.contains p && !blocked disk pages db p

theorem ok_iff : permits disk pages db = true ↔
    checked disk pages.flatten = true ∧
    ∀ p ∈ db.required, p ∈ db.verified ∧ p ∉ db.previous ∧ recover disk pages p = some false := by
  by_cases ok : checked disk pages.flatten = true <;>
    simp [permits,blocked,ok,recover,guard]

def installed (disk : Bool) (pages : List (List Object)) (db : Image) (e : Log)
    (physical : String → Prop) : State :=
  ⟨e,true,fun p => blocked disk pages db p,fun p => p ∈ db.required,physical⟩

theorem installable {physical : String → Prop} (offline : s.online = false) (observed : Listing s.log e pages)
    (events : Run disk s.log e) (paused : ∀ i, e.issued i → s.log.issued i)
    (objects : ∀ p ∈ db.verified, physical p) (admit : permits disk pages db = true) :
    Step disk s (installed disk pages db e physical) := by
  obtain ⟨all,good⟩ := ok_iff.mp admit
  apply Step.scan offline (pages := pages)
  refine ⟨observed,events,paused,?_,?_⟩
  · intro p
    refine ⟨unsettled disk pages.flatten p,by simp [recover,all,guard],?_⟩
    intro defer
    simp [installed,blocked,defer]
  · intro p mem
    obtain ⟨ok,free,done⟩ := good p mem
    exact ⟨objects p ok,by simp [installed,blocked,free,← (equation done).2]⟩

theorem served {physical : String → Prop} (history : Steps disk (init original) s)
    (offline : s.online = false) (observed : Listing s.log e pages)
    (events : Run disk s.log e) (paused : ∀ i, e.issued i → s.log.issued i)
    (objects : ∀ p ∈ db.verified, physical p) (admit : permits disk pages db = true)
    (required : p ∈ db.required) :
    physical p ∧ ∀ id, e.issued (p,id) → e.arrived (p,id) := by
  have act := installable offline observed events paused objects admit
  have pair := noLateLoss (Steps.next history act) (p := p) rfl required
  exact ⟨pair.1,fun id sent => Classical.byContradiction fun late => pair.2 id ⟨sent,late⟩⟩

#print axioms initial
#print axioms preserved
#print axioms reachable
#print axioms noLateLoss
#print axioms ok_iff
#print axioms installable
#print axioms served
end Wvn.DeleteSafety
