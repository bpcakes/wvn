import ReadCut

/- PS-CORE-03. A client floor is an ordinal. A cursor is a length.
   Grant and owner checks use the same verified prefix as the read.
   All times in a lease comparison are on the serving host. -/
namespace Wvn.ReadDecision
open ReadLease ReadCut

structure Request where
  start : Nat
  finish : Nat
  floor : Option Nat
  immediate : Bool
  deriving DecidableEq

def minimum (q : Request) := (q.floor.map Nat.succ).getD 0

def required (s : Local) (q : Request) :=
  q.immediate || !eligible s q.finish (minimum q)

-- HEAD observations are authenticated and ordered by the local reader.
-- Only a linearizable NotFound on the exact next ordinal issues a lease.
inductive Result where
  | absent (cert : Local) (length epoch : Nat)
  | occupied
  | failed
  deriving DecidableEq

def serve (s : Local) (q : Request) (probe : Option Result) : Option Local := do
  guard (!s.halted && q.start ≤ q.finish)
  match probe with
  | none =>
    guard (!required s q)
    return s
  | some (.absent c length epoch) =>
    guard (s.held = c.held ∧ s.cursor ≤ c.cursor ∧ q.start ≤ c.request)
    guard (current c q.finish (minimum q) length epoch)
    return c
  | _ => none

theorem cached (ok : serve s q none = some c) :
    c = s ∧ q.immediate = false ∧ eligible s q.finish (minimum q) = true := by
  simp [serve,guard,Option.bind_eq_some_iff,required] at ok
  grind

theorem inlineRead (ok : serve s q (some r) = some c) :
    r = .absent c c.cursor c.held ∧ s.held = c.held ∧ s.cursor ≤ c.cursor ∧
    q.start ≤ c.request ∧ eligible c q.finish (minimum q) = true := by
  cases r with
  | failed | occupied => simp [serve,guard] at ok
  | absent x length epoch =>
    simp [serve,guard,Option.bind_eq_some_iff,current] at ok
    grind

theorem refresh (ok : serve s q probe = some c) (need : required s q = true) :
    probe = some (.absent c c.cursor c.held) ∧ q.start ≤ c.request := by
  cases probe with
  | none =>
    obtain ⟨_,i,good⟩ := cached ok
    simp [required,i,good] at need
  | some r =>
    have h := inlineRead ok
    exact ⟨congrArg some h.1,h.2.2.2.1⟩

theorem response (ok : serve s q probe = some c) :
    c.halted = false ∧ c.request ≤ q.finish ∧ q.finish < c.request+10000 ∧
      ∀ n, q.floor = some n → n < c.cursor := by
  have yes : eligible c q.finish (minimum q) = true := by
    cases probe with
    | none => obtain ⟨rfl,_,a⟩ := cached ok; exact a
    | some r => exact (inlineRead ok).2.2.2.2
  obtain ⟨a,_,b,d,e⟩ := admission.mp yes
  exact ⟨a,b,d,fun n h => by simpa [minimum,h] using e⟩

theorem inclusive (ok : serve s q probe = some c)
    (floor : q.floor = some n) (unseen : s.cursor ≤ n) :
    probe = some (.absent c c.cursor c.held) ∧ n < c.cursor := by
  have need : required s q = true := by
    simp [required,minimum,floor,minSeenFences unseen]
  exact ⟨(refresh ok need).1,(response ok).2.2.2 _ floor⟩

theorem linear {α : Type} {h : Schedule α} {xs : List α}
    (ok : serve s q probe = some c) (need : required s q = true)
    (obs : Probe h xs c q.start sample q.finish) :
    probe = some (.absent c c.cursor c.held) ∧ xs = h.log sample ∧
    q.start ≤ sample ∧ sample ≤ q.finish ∧
    ∀ n, q.floor = some n → n < (h.log sample).length := by
  obtain ⟨x,y,z⟩ := obs.inside
  refine ⟨(refresh ok need).1,exactTip obs,Nat.le_trans x y,z,?_⟩
  rw [← exactTip obs,obs.length]
  exact (response ok).2.2.2

-- A claimed epoch occupies an ordinal at or above the stale
-- cursor. A later NotFound for that cursor contradicts linearizability.
theorem postDrain {α : Type} {h : Schedule α}
    (invoked : realStart ≤ checked) (observed : (h.log checked).length ≤ c.cursor)
    (superseded : c.cursor < (h.log claim).length)
    (waited : claim + 10500 < ack) (later : ack ≤ responseTick)
    (loss : responseTick - realStart ≤ q.finish - c.request + 500)
    (ok : serve s q probe = some c) : False := by
  have prior : checked < claim := by
    by_cases inOrder : claim ≤ checked
    · have le := (h.grows claim checked inOrder).length_le
      omega
    · omega
  have short := (response ok).2.2.1
  omega

theorem uncertainty :
    serve old ⟨1,2,none,false⟩ (some .failed) = none ∧
    serve old ⟨1,2,none,false⟩ (some .occupied) = none ∧
    serve old ⟨1,2,some 1,false⟩ none = none ∧
    serve old ⟨1,2,none,true⟩ none = none ∧
    serve old ⟨1,2,some 0,false⟩ none = some old ∧
    serve old ⟨1,10000,none,false⟩ none = none := by decide

-- The contract speaks about *real* elapsed time. Sampling a possibly
-- fast writer clock at 10,501 local ticks alone cannot certify that.
-- The extra 500 ticks here are a sufficient local implementation rule.
def realWait (ticks : Nat) := ticks - 500
theorem conservative (fast : localTicks ≤ ack - claim + 500)
    (waited : 10500 < realWait localTicks) : claim+10500 < ack := by
  unfold realWait at waited
  omega

theorem providerDrain (fast : localTicks ≤ doneAt - fence + 500)
    (waited : 600000 ≤ realWait localTicks) (sentBefore : sent ≤ fence)
    (ceiling : terminal ≤ sent + 600000) : terminal ≤ doneAt := by
  unfold realWait at waited
  omega

theorem readerAndWriter {α : Type} {h : Schedule α}
    (invoked : realStart ≤ checked) (observed : (h.log checked).length ≤ c.cursor)
    (superseded : c.cursor < (h.log claim).length)
    (fast : localTicks ≤ ack - claim + 500) (waited : 10500 < realWait localTicks)
    (later : ack ≤ responseTick) (loss : responseTick - realStart ≤ q.finish - c.request + 500)
    (ok : serve s q probe = some c) : False :=
  postDrain invoked observed superseded (conservative fast waited) later loss ok

theorem tickBoundary :
    realWait 10501 = 10001 ∧ realWait 11000 = 10500 ∧ realWait 11001 = 10501 ∧
    realWait 600499 = 599999 ∧ realWait 600500 = 600000 := by decide

#print axioms cached
#print axioms inlineRead
#print axioms refresh
#print axioms response
#print axioms inclusive
#print axioms linear
#print axioms postDrain
#print axioms uncertainty
#print axioms conservative
#print axioms providerDrain
#print axioms readerAndWriter
#print axioms tickBoundary

end Wvn.ReadDecision
