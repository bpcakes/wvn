import QueuePacket

/- PS-WIRE-TOK-01, PS-WIRE-LOG-03/05, PS-MUT-QUE-01. Pointwise
   projection of queue permission from validated, disclosed entries.
   The ordinary stop can be lifted by an explicit publication. The
   constrained stop protects both depends_on_change and co_land_group.
   Only an unconstrained caller admission or landing on this exact
   (Repository, Branch, Change) can release it. -/
namespace Wvn.QueueStop
open WireCbor (Data)
open EntryMerkle (Item)
open BundleScope (visible)

structure Site where
  repo : String
  branch : String
  change : String
  deriving DecidableEq

structure Flags where
  queued : Bool := false
  blocked : Bool := false
  constrained : Bool := false
  deriving DecidableEq

inductive Event
  | none | enter (writer : Bool) | constrain | pop | clear | abandon | publish (writer : Bool) | land
  deriving DecidableEq

def writer (fs : List Data) : Bool :=
  match fs.getLast? with
  | some (.array [.nat 2,.array []]) => true
  | _ => false

def touched (k : Site) (b c : String) := k.branch == b && k.change == c

-- The typed packet and QueueOrigin.solo separately forbid a WriterAutonomous
-- Enqueue with either field populated. Never treat a writer as a caller.
def admission (automatic hasParent hasGroup : Bool) : Event :=
  if automatic then .enter true
  else if hasParent || hasGroup then .constrain else .enter false

def decode (k : Site) : Data → Event
  | .array [_,.nat 16,.array (.array [.nat 0,.array [_,.text b,.text c,_,parent,group]]::fs)] =>
    if touched k b c then
      admission (writer fs) (!LogSchemas.notPresent parent) (!LogSchemas.notPresent group)
    else .none
  | .array [_,.nat 16,.array (.array [_,.array (.text b::.text c::_)]::_)] =>
    if touched k b c then .pop else .none
  | .array [_,.nat 10,.array (.text c::fs)] =>
    if k.change == c then .publish (writer fs) else .none
  | .array [_,.nat 11,.array (.text c::.nat a::_)] =>
    if k.change != c then .none else if a == 2 then .clear else if a == 1 then .abandon else .none
  | .array [_,.nat 17,.array (_::.array (_::.text b::_::_::_::.array xs::_)::_)] =>
    if xs.any (fun x => match x with
      | .array (.text c::_) => touched k b c
      | _ => false) then .land else .none
  | _ => .none

def action (k : Site) (e : Item) :=
  if e.scope = some k.repo then decode k e.body else .none

def clears : Event → Bool
  | .enter false | .constrain | .publish false | .land => true
  | _ => false

def advance (s : Flags) : Event → Flags
  | .enter w => ⟨true,w && s.blocked,w && s.constrained⟩
  | .constrain => ⟨true,false,true⟩
  | .pop => ⟨false,true,s.constrained⟩
  | .clear => ⟨false,s.queued || s.blocked,s.constrained⟩
  | .abandon => ⟨false,s.blocked,s.constrained⟩
  | .publish false => ⟨false,false,s.constrained⟩
  | .land => {}
  | _ => s

def observe (k : Site) (s : Flags) (xs : List Item) :=
  xs.foldl (fun t e => advance t (action k e)) s

def allowed (s : Flags) (e : Event) :=
  decide (e ≠ .enter true) || !(s.blocked || s.constrained)

def replay (s : Flags) : List Event → Option Flags
  | [] => some s
  | e::es => if allowed s e then replay (advance s e) es else none

theorem clearWhileQueued :
    (advance s .clear).blocked = (s.queued || s.blocked) ∧
    (advance s .clear).queued = false := ⟨rfl,rfl⟩

theorem cannotReset (before : s.blocked = true) :
    (advance s e).blocked = false ↔ clears e = true := by
  cases e <;> first | (simp [advance,clears,before]; done) | skip
  all_goals cases ‹Bool› <;> simp [advance,clears,before]

theorem stopped {s : Flags} {es : List Event} (before : s.blocked = true) (noReset : ∀ e ∈ es, clears e = false) :
    (es.foldl advance s).blocked = true := by
  induction es generalizing s with
  | nil => exact before
  | cons e es ih =>
    have h := mt (cannotReset (e := e) before).mp (by simp [noReset e (by simp)])
    exact ih (by simpa using h) (fun f mem => noReset f (by simp [mem]))

theorem forbidden (before : s.blocked = true) (noReset : ∀ e ∈ es, clears e = false) :
    replay s (es ++ .enter true :: suffix) = none := by
  induction es generalizing s with
  | nil => simp [replay,allowed,before]
  | cons e es ih =>
    have h := mt (cannotReset (e := e) before).mp (by simp [noReset e (by simp)])
    simp only [List.cons_append,replay]
    split
    · exact ih (by simpa using h) (fun f mem => noReset f (by simp [mem]))
    · rfl

theorem released (h : clears e = true) : (advance s e).blocked = false := by
  cases e <;> first | (simp [clears] at h; done) | skip
  all_goals try cases ‹Bool›
  all_goals first | rfl | contradiction

def releasesConstraint : Event → Bool
  | .enter false | .land => true
  | _ => false

theorem trigger :
    admission false dep group = .constrain ↔ dep = true ∨ group = true := by
  cases dep <;> cases group <;> decide

theorem soloRelease :
    admission automatic dep group = .enter false ↔
      automatic = false ∧ dep = false ∧ group = false := by
  cases automatic <;> cases dep <;> cases group <;> decide

theorem releaseExactly :
    releasesConstraint e = true ↔ e = .enter false ∨ e = .land := by
  cases e <;> first | (simp [releasesConstraint]; done) | skip
  all_goals cases ‹Bool› <;> decide

theorem constraintTagged : (advance s .constrain).constrained = true ∧ (advance s .constrain).queued = true :=
  ⟨rfl,rfl⟩

theorem constraintReset (h : s.constrained = true) :
    (advance s e).constrained = false ↔ releasesConstraint e = true := by
  cases e <;> first | (simp [advance,releasesConstraint,h]; done) | skip
  all_goals cases ‹Bool› <;> simp [advance,releasesConstraint,h]

theorem constraintBlocked (tagged : s.constrained = true)
    (noReset : ∀ e ∈ es, releasesConstraint e = false) :
    replay s (es ++ .enter true :: suffix) = none := by
  induction es generalizing s with
  | nil => simp [replay,allowed,tagged]
  | cons e es ih =>
    have h := mt (constraintReset (e := e) tagged).mp (by simp [noReset e (by simp)])
    simp only [List.cons_append,replay]
    split
    · exact ih (by simpa using h) (fun f mem => noReset f (by simp [mem]))
    · rfl

theorem constraintFixed : replay s [.constrain,.pop,.publish false,.enter true] = none ∧
    replay s [.constrain,.publish false,.enter false] = some ⟨true,false,false⟩ := by
  simp [replay,advance,allowed]

theorem append : observe k s (xs ++ ys) = observe k (observe k s xs) ys := by
  simp [observe,List.foldl_append]

theorem visibleOnly :
    observe k s (xs.filter (visible (some k.repo))) = observe k s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases h : visible (some k.repo) e = true
    · rw [List.filter_cons_of_pos h]
      exact ih
    · have diff : e.scope ≠ some k.repo := fun eq => h (by simp [visible,eq])
      rw [List.filter_cons_of_neg h,ih]
      simp [observe,action,diff,advance]

theorem resume :
    observe k (observe k s xs) (ys.filter (visible (some k.repo))) =
      observe k s (xs ++ ys) := by rw [visibleOnly,append]

variable {k : Site} {e : Item} {s : Flags}

theorem callerEnqueue (atRepo : e.scope = some k.repo)
    (raw : e.body = .array [r,.nat 16,.array
      (.array [.nat 0,.array [.nat n,.text k.branch,.text k.change,d,p,g]]::fs)])
    (caller : writer fs = false) :
    action k e = .constrain ↔ p ≠ .null ∨ g ≠ .null := by
  unfold action
  rw [if_pos atRepo, raw]
  change (if touched k k.branch k.change then
    admission (writer fs) (!LogSchemas.notPresent p) (!LogSchemas.notPresent g) else .none) = _ ↔ _
  have has (x : Data) : (!LogSchemas.notPresent x) = true ↔ x ≠ .null := by
    cases x <;> simp [LogSchemas.notPresent]
  rw [if_pos (by simp [touched]),caller,trigger,has,has]

theorem callerReset (atRepo : e.scope = some k.repo)
    (raw : e.body = .array [r,.nat 16,.array
      (.array [.nat 0,.array [.nat n,.text k.branch,.text k.change,d,p,g]]::fs)]) :
    action k e = .enter false ↔ writer fs = false ∧ p = .null ∧ g = .null := by
  unfold action
  rw [if_pos atRepo, raw]
  change (if touched k k.branch k.change then
    admission (writer fs) (!LogSchemas.notPresent p) (!LogSchemas.notPresent g) else .none) = _ ↔ _
  have absent (x : Data) : (!LogSchemas.notPresent x) = false ↔ x = .null := by
    cases x <;> simp [LogSchemas.notPresent]
  rw [if_pos (by simp [touched]),soloRelease,absent,absent]

theorem survives (before : s.constrained = true)
    (keep : ∀ a ∈ xs, releasesConstraint (action k a) = false) :
    (observe k s xs).constrained = true := by
  induction xs generalizing s with
  | nil => exact before
  | cons a xs ih =>
    have h := mt (constraintReset (e := action k a) before).mp (by simp [keep a (by simp)])
    exact ih (by simpa using h) (fun b mem => keep b (by simp [mem]))

theorem history (tagged : action k e = .constrain)
    (keep : ∀ a ∈ ys, releasesConstraint (action k a) = false) :
    (observe k s (xs ++ e :: ys)).constrained = true := by
  rw [append]
  change (observe k (advance _ (action k e)) ys).constrained = true
  rw [tagged]
  exact survives constraintTagged.1 keep

theorem callerRevision (atRepo : e.scope = some k.repo)
    (raw : e.body = .array [r,.nat 10,.array (.text k.change::fs)]) (caller : writer fs = false) :
    advance s (action k e) = ⟨false,false,s.constrained⟩ := by
  unfold action
  rw [if_pos atRepo, raw]
  change advance s (if (k.change == k.change) then Event.publish (writer fs) else .none) = _
  simp [caller,advance]

theorem writerRevision (atRepo : e.scope = some k.repo)
    (raw : e.body = .array [r,.nat 10,.array (.text k.change::fs)]) (auto : writer fs = true) :
    advance s (action k e) = s := by
  unfold action
  rw [if_pos atRepo,raw]
  change advance s (if (k.change == k.change) then Event.publish (writer fs) else .none) = _
  simp [auto,advance]

#print axioms clearWhileQueued
#print axioms cannotReset
#print axioms stopped
#print axioms forbidden
#print axioms released
#print axioms trigger
#print axioms soloRelease
#print axioms releaseExactly
#print axioms constraintTagged
#print axioms constraintReset
#print axioms constraintBlocked
#print axioms constraintFixed
#print axioms append
#print axioms visibleOnly
#print axioms resume
#print axioms callerEnqueue
#print axioms callerReset
#print axioms survives
#print axioms history
#print axioms callerRevision
#print axioms writerRevision

end Wvn.QueueStop
