import LandingWorker
/- sharded PROJ-04. Executable interpretation of every Safe action of the
   two-ordinal SweepRace projection. The owner and retry count survive
   as observations of the worker and the serialized reservation. -/
namespace Wvn.LandingEdge
open ReservationSweep LandingWorker

inductive Phase where
  | ready | held | read | offer | rescan | project | clear | released | finished | offline
  deriving DecidableEq

inductive Cell where
  | empty | commit | abort | other | revoke | barrier | unobserved | rejected
  deriving DecidableEq

inductive Event where
  | reserve | crash | loseOwner | tick | compete (winner : Cell)
  | commit | replay | retry | reject | inspect | decideRead | abort | project | clear | delayed | staleInspect
  deriving DecidableEq

structure State where
  phase : Phase
  boot : Bool
  now : Nat
  first : Cell
  second : Cell
  checked : Nat
  held : Bool
  seen : Cell
  outcome : Cell
  retried : Bool
  captured : Nat
  late : Bool
  cursor : Nat
  decided : Nat
  expiry : Nat
  sampled : Nat
  owner : Bool
  retries : Nat
  orphan : Bool

def State.get (s : State) (n : Nat) := if n = 1 then s.first else s.second

def State.put (s : State) (n : Nat) (v : Cell) :=
  if n = 1 then {s with first := v} else {s with second := v}

def State.hold (s : State) : Hold := ⟨7,1,s.checked,s.decided,s.expiry⟩
def State.worker (s : State) : Context := ⟨s.boot,s.owner,s.retries,20⟩
abbrev State.racing (s : State) := s.phase ∈ [Phase.held,.read,.offer]
abbrev State.busy (s : State) := s.racing ∨ s.phase = .rescan
abbrev State.collision (s : State) := s.checked = 1 ∧ s.first ∈ [Cell.other,.revoke]
abbrev State.active (s : State) := s.owner = true ∧ s.boot = false
abbrev State.eligible (s : State) := s.active ∨ due s.worker s.hold s.now = true

-- A SyncControl appears in the tape as an occupied frame. It also
-- invalidates revalidation in this finite scope.
def State.recheck (s : State) :=
  after .rfc s.worker s.hold (some s.hold) ⟨1,1,[[.other]]⟩ s.cursor
    ⟨s.now,2,decide (s.first ≠ .revoke)⟩

def readyForRetry (s : State) := decide (s.busy ∧ s.collision ∧ s.eligible)

def step (s : State) : Event → Option State
  | .reserve => do
    guard (s.phase = .ready)
    return {s with phase := .held,held := true,decided := s.now,sampled := s.now,expiry := s.now+2}
  | .crash => do
    guard (s.boot = false ∧ s.busy)
    return {s with boot := true,owner := false,phase := .held,seen := .unobserved}
  | .loseOwner => do
    guard (s.owner = true ∧ s.retried = false ∧ s.phase = .held)
    return {s with owner := false}
  | .tick => do
    guard (s.phase = .held ∧ s.now < s.expiry)
    return {s with now := s.now+1}
  | .compete winner => do
    guard (s.racing ∧ s.checked = 1 ∧ s.first = .empty ∧ winner ∈ [Cell.other,.revoke,.barrier])
    return {s with first := winner,second := .empty}
  | .commit => do
    guard (s.racing ∧ s.get s.checked = .empty)
    return s.put s.checked .commit
  | .replay => do
    guard (s.busy ∧ s.collision ∧ s.cursor = 1)
    return {s with cursor := s.cursor+1}
  | .retry => do
    guard (readyForRetry s = true)
    let .rebind r := s.recheck | none
    return {s with
      phase := if s.phase = .rescan then .held else s.phase
      checked := r.checked,decided := r.decided,expiry := r.due,sampled := s.now
      retried := true,retries := s.retries+1,orphan := !decide s.active}
  | .reject => do
    guard (readyForRetry s = true ∧ s.recheck = .rejected)
    return {s with phase := .released,held := false,outcome := .rejected,captured := s.checked}
  | .inspect => do
    guard (s.phase = .held ∧ choose s.hold s.boot s.now none = .inspect)
    return {s with phase := .read,captured := s.checked,seen := s.get s.checked}
  | .staleInspect => do
    guard (s.phase = .held ∧ s.retried = true ∧ s.boot = false ∧ s.captured = 1 ∧ 10 ≤ s.now)
    return {s with phase := .read,seen := s.first}
  | .decideRead => do
    guard (s.phase = .read)
    let p := if s.captured ≠ s.checked then Phase.held else match s.seen with
      | .empty => .offer
      | .other | .revoke => .rescan
      | .barrier => .offline
      | _ => .project
    return {s with phase := p,captured := s.checked}
  | .abort => do
    guard (s.phase = .offer)
    let new := if s.get s.captured = .empty then s.put s.captured .abort else s
    return {new with phase := .held}
  | .project => do
    guard (s.phase = .project)
    return {s with phase := .clear,cursor := s.checked+1,outcome := s.seen}
  | .clear => do
    guard (s.phase = .clear)
    return {s with phase := .released,held := false}
  | .delayed => do
    guard (s.phase = .released)
    return {s with phase := .finished,late := decide (s.get s.checked = .empty)}

theorem beforePut (ok : step s .retry = some t) :
    t.checked = s.cursor ∧ s.checked < t.checked ∧ t.decided = s.now ∧
    t.expiry = s.now+2 ∧ t.retries = s.retries+1 ∧ t.retries ≤ 8 ∧
    t.first = s.first ∧ t.second = s.second := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,bound⟩ := ok
  split at bound
  · rename_i r h
    obtain ⟨_,_,eq,_,lt,now,exp,cap,_⟩ := projectedBeforePut h
    cases Option.some.inj bound
    exact ⟨eq,eq.symm ▸ lt,now,exp,rfl,cap,rfl,rfl⟩
  · contradiction

theorem timely (ok : step s .retry = some t) : s.owner = true ∧ s.boot = false ∧ s.now < s.expiry := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,bound⟩ := ok
  split at bound
  · rename_i r h
    obtain ⟨boot,owner,lt,_⟩ := activeOnly h
    exact ⟨owner,boot,lt⟩
  · contradiction

theorem clearPaths (ok : step s e = some t) (was : s.held = true) (released : t.held = false) :
    e = .clear ∨ e = .reject := by
  cases e <;> simp [step,guard,Option.bind_eq_some_iff] at ok ⊢ <;>
    grind [State.put]

#print axioms beforePut
#print axioms timely
#print axioms clearPaths
end Wvn.LandingEdge
