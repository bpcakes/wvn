import LandingArgs
import TraceSpec
/- sharded MUT-LAND-03 / sharded PROJ-04. The durable cursor advance and hold
   deletion are one transaction. SweepRace represents the projection
   and clearance with two transitions. Verify an expansion for exactly
   this slice and forbid exposing its middle as a durable sample. -/
namespace Wvn.AtomicLanding
open LandingEdge

structure View where
  cursor : Nat
  held : Bool
  outcome : Cell
  deriving DecidableEq

def view (s : State) : View := ⟨s.cursor,s.held,s.outcome⟩

abbrev Ready (s : State) := s.phase = .project ∧ s.held = true ∧ s.cursor = s.checked ∧
  s.captured = s.checked ∧ s.get s.checked = s.seen ∧ (s.seen = .commit ∨ s.seen = .abort)

def middle (s : State) : State :=
  {s with phase := .clear,cursor := s.checked+1,outcome := s.seen}

def finish (s : State) : State := {middle s with phase := .released,held := false}

def projected (s : State) : View := ⟨s.cursor+1,false,s.get s.checked⟩

def expand (s : State) := if Ready s then some (middle s,finish s) else none

def machine (initial : State → Prop) : TraceSpec.Machine State Event :=
  ⟨initial,fun s e t => step s e = some t⟩

theorem project (ok : Ready s) : step s .project = some (middle s) := by
  simp [step,ok.1,guard,middle]

theorem clear (s : State) : step (middle s) .clear = some (finish s) := by
  simp [step,guard,middle,finish]

theorem durable (ok : Ready s) : view (finish s) = projected s ∧
    view (middle s) ≠ view s ∧ view (middle s) ≠ projected s := by
  obtain ⟨_,held,cursor,_,winner,_⟩ := ok
  simp [view,finish,middle,projected,held,cursor,winner]

theorem onlyClear (ok : step (middle s) e = some t) : e = .clear ∧ t = finish s := by
  cases e <;> simp [step,readyForRetry,State.racing,State.busy,middle,finish,
    guard,Option.bind_eq_some_iff] at ok ⊢
  all_goals first | exact ok.symm | grind

theorem crashImpossible : step (middle s) .crash = none := by
  simp [step,State.busy,State.racing,middle,guard]

theorem noOneStep (ok : Ready s) : step s e ≠ some (finish s) := by
  intro hit
  rcases clearPaths hit ok.2.1 rfl with rfl|rfl <;>
    simp [step,guard,readyForRetry,State.busy,State.racing,ok.1,Option.bind_eq_some_iff] at hit

theorem noEvent (ok : Ready s) :
    ¬TraceSpec.allowed (machine init) s event (finish s) := by
  have diff : s ≠ finish s := by
    intro eq
    have := congrArg State.phase eq
    simp [ok.1,finish] at this
  cases event with
  | action e => exact fun h => noOneStep ok h.2
  | stutter _ => exact diff

def path (s : State) : List (TraceSpec.Event State Event) :=
  [⟨s,.action .project,middle s⟩,⟨middle s,.action .clear,finish s⟩]

theorem forward (ok : Ready s) :
    TraceSpec.Path (machine init) s (path s) (finish s) := by
  have a : s ≠ middle s := fun eq => (durable ok).2.1 (congrArg view eq.symm)
  have b : middle s ≠ finish s := fun eq => (durable ok).2.2
    ((congrArg view eq).trans (durable ok).1)
  exact .next ⟨a,project ok⟩ (.next ⟨b,clear s⟩ .empty)

theorem reverse (ok : Ready s) (p : step s .project = some u) (c : step u e = some t) :
    expand s = some (u,t) ∧ e = .clear ∧ view t = projected s := by
  have mid := Option.some.inj (p.symm.trans (project ok))
  subst u
  obtain ⟨rfl,rfl⟩ := onlyClear c
  exact ⟨if_pos ok,rfl,(durable ok).1⟩

theorem splice (ok : Ready s) (before : TraceSpec.Path (machine init) a left s)
    (after : TraceSpec.Path (machine init) (finish s) right b) :
    TraceSpec.Path (machine init) a (left ++ path s ++ right) b :=
  TraceSpec.join (TraceSpec.join before (forward ok)) after

def run (v : OracleCbor.Value) : Option OracleCbor.Value := do
  let s ← LandingArgs.state v
  match expand s with
  | none => return .null
  | some (u,t) => return .array [LandingArgs.wire u,LandingArgs.wire t]

theorem exposed (ok : Ready s) :
    run (LandingArgs.wire s) = some (.array [LandingArgs.wire (middle s),LandingArgs.wire (finish s)]) := by
  have yes : expand s = some (middle s,finish s) := if_pos ok
  simp [run,LandingArgs.roundtrip,yes]

#print axioms project
#print axioms clear
#print axioms durable
#print axioms onlyClear
#print axioms crashImpossible
#print axioms noOneStep
#print axioms noEvent
#print axioms forward
#print axioms reverse
#print axioms splice
#print axioms exposed
end Wvn.AtomicLanding
