import AttemptChain

/- PS-MUT-CHK-01 and PS-PROJ-05. A candidate durable reservation
   precondition for one stateful job. Separate delivery, fsynced
   ownership, and process start. 'calls' is a ghost trace. No guard
   consults it. On a Runner restart a volatile capability is lost. -/
namespace Wvn.RunnerLedger
open AttemptChain (Origin)
open LogReplay (replay)

structure State where
  ledger : AttemptChain.State
  armed : Option Origin
  calls : List Nat
  deriving DecidableEq

def init : State := ⟨AttemptChain.initial,none,[]⟩

inductive Event where
  | message (e : AttemptChain.Event)
  | invoke (o : Origin)
  | crash

def project : Event → Option AttemptChain.Event
  | .message e => some e
  | _ => none

def arm (s : State) : AttemptChain.Event → Option Origin
  | .deliver o => some o
  | .failover => s.armed
  | _ => none

def step (s : State) : Event → Option State
  | .message e => do
    let book ← AttemptChain.step s.ledger e
    return ⟨book,arm s e,s.calls⟩
  | .invoke o => if s.armed = some o then some ⟨s.ledger,none,o.attempt::s.calls⟩ else none
  | .crash => some {s with armed := none}

def good (s : State) :=
  s.calls.Nodup ∧ (∀ n ∈ s.calls, n ∈ s.ledger.started) ∧
  ∀ o, s.armed = some o → s.ledger.live = some (o,true) ∧
    o.attempt ∈ s.ledger.started ∧ o.attempt ∉ s.calls

theorem initial : good init := by simp [init,good]

theorem send (safe : good s) (done : AttemptChain.step s.ledger e = some b) :
    good ⟨b,arm s e,s.calls⟩ := by
  obtain ⟨once,recorded,unique⟩ := safe
  cases e with
  | deliver o =>
    obtain ⟨_,new,held,seq⟩ := AttemptChain.dispatchFirst done
    refine ⟨once,?_,?_⟩
    · intro n here
      rw [seq]
      exact List.mem_cons_of_mem _ (recorded n here)
    · intro k enabled
      cases enabled
      exact ⟨held,by rw [seq]; exact .head _,fun old => new (recorded _ old)⟩
  | dispatch o =>
    rw [AttemptChain.step] at done
    split at done
    · cases done
      exact ⟨once,recorded,by simp [arm]⟩
    · contradiction
  | close o reason =>
    obtain ⟨running,which,valid,_⟩ := AttemptChain.binds done
    simp [AttemptChain.step,which,valid] at done
    subst b
    exact ⟨once,recorded,by simp [arm]⟩
  | failover => cases done; exact ⟨once,recorded,unique⟩

theorem one (safe : good s) (ok : step s e = some t) : good t := by
  cases e with
  | message e =>
    simp [step,Option.bind_eq_some_iff] at ok
    obtain ⟨b,ok,rfl⟩ := ok
    exact send safe (e := e) ok
  | invoke o =>
    simp [step] at ok
    obtain ⟨enabled,rfl⟩ := ok
    obtain ⟨_,seen,new⟩ := safe.2.2 _ enabled
    refine ⟨List.nodup_cons.mpr ⟨new,safe.1⟩,?_,by simp⟩
    intro n here
    rcases List.mem_cons.mp here with rfl|prior
    · exact seen
    · exact safe.2.1 _ prior
  | crash =>
    cases ok
    exact ⟨safe.1,safe.2.1,by simp⟩

theorem refines (ok : replay step s es = some t) (safe : good s) :
    good t ∧ replay AttemptChain.step s.ledger (es.filterMap project) = some t.ledger := by
  induction es generalizing s with
  | nil => cases ok; exact ⟨safe,rfl⟩
  | cons e es ih =>
    obtain ⟨m,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [e]) (after := es) ok
    have act : step s e = some m := left
    obtain ⟨inv,next⟩ := ih right (one safe act)
    refine ⟨inv,?_⟩
    cases e with
    | message e =>
      simp [step,Option.bind_eq_some_iff] at act
      obtain ⟨b,win,rfl⟩ := act
      simpa [List.filterMap,project,replay,win] using next
    | invoke o =>
      simp [step] at act
      obtain ⟨_,rfl⟩ := act
      exact next
    | crash => cases act; exact next

theorem oncePerAttempt (ok : replay step init es = some t) : t.calls.Nodup :=
  (refines ok initial).1.1

theorem fencedStart (ok : replay step init es = some s)
    (invoked : step s (.invoke o) = some t) :
    s.ledger.live = some (o,true) ∧ o.attempt ∉ s.calls ∧ t.armed = none := by
  simp [step] at invoked
  obtain ⟨yes,rfl⟩ := invoked
  obtain ⟨held,_,never⟩ := (refines ok initial).1.2.2 _ yes
  exact ⟨held,never,rfl⟩

theorem afterRestart : replay step s [.crash,.invoke o] = none := by
  simp [replay,step]

def first : Origin := ⟨11,2,13,1,14,15,16,1⟩
def second : Origin := ⟨11,2,13,2,17,18,16,2⟩

def launch (o : Origin) := [Event.message (.dispatch o),.message (.deliver o),.invoke o]

theorem serialReplacement :
    first.request = second.request ∧ first.kind = 2 ∧ second.kind = 2 ∧
    replay step init (launch first ++ [.crash,.message .failover,
      .message (.close first (.revoked true true true))] ++ launch second) =
      some ⟨⟨some (second,true),[2,1],[2,1]⟩,none,[2,1]⟩ := by decide

theorem noEarlyRedispatch :
    replay step init (launch first ++ [.crash,.message .failover] ++ launch second) = none ∧
    replay step init (launch first ++ [.crash,.message (.deliver first),.invoke first]) = none := by decide
-- Once an attempt has durably reserved an external start, the automatic
-- path refuses replacement. The JobKind-specific retry guard also
-- requires a signed, durable NeverStarted for a new attempt.
def strict (s : State) (e : Event) : Option State :=
  match e with
  | .message (.dispatch _) => if s.ledger.started = [] then step s e else none
  | _ => step s e

def single (s : State) :=
  s.ledger.started.length ≤ 1 ∧
  ∀ o, s.ledger.live = some (o,false) → s.ledger.started = []

theorem strictRefines (ok : strict s e = some t) : step s e = some t := by
  unfold strict at ok
  split at ok
  · split at ok <;> first | assumption | contradiction
  · exact ok

theorem serial (safe : single s) (ok : strict s e = some t) : single t := by
  have act := strictRefines ok
  cases e with
  | message msg =>
    simp [step,Option.bind_eq_some_iff] at act
    obtain ⟨book,done,rfl⟩ := act
    cases msg with
    | dispatch o =>
      have empty : s.ledger.started = [] := by
        simp only [strict] at ok
        split at ok <;> first | assumption | contradiction
      rw [AttemptChain.step] at done
      split at done <;> cases done
      simp [single,empty]
    | deliver o =>
      obtain ⟨pre,_,post,calls⟩ := AttemptChain.dispatchFirst done
      simp [single,calls,safe.2 _ pre,post]
    | close o info =>
      obtain ⟨r,h,g,_⟩ := AttemptChain.binds done
      simp [AttemptChain.step,h,g] at done
      subst book
      simp [single,safe.1]
    | failover => cases done; exact safe
  | crash => cases act; exact safe
  | invoke o =>
    simp [step] at act
    rw [← act.2]
    exact safe

theorem requestLimit (ok : replay strict init es = some t) : t.calls.length ≤ 1 := by
  have preserve : ∀ s, good s ∧ single s → replay strict s es = some t → good t ∧ single t := by
    clear ok
    induction es with
    | nil => intro s h eq; cases eq; exact h
    | cons e es ih =>
      intro s h run
      obtain ⟨m,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [e]) (after := es) run
      have act : strict s e = some m := left
      exact ih m ⟨one h.1 (strictRefines act),serial h.2 act⟩ right
  obtain ⟨⟨nd,incl,_⟩,le,_⟩ := preserve init
    ⟨initial,by simp [single,init,AttemptChain.initial]⟩ ok
  match eq : t.calls with
  | [] | [_] => simp
  | u::v::xs =>
    rw [eq] at nd incl
    have fst := incl u (.head _)
    have snd := incl v (.tail _ (.head _))
    have no : u ≠ v := by simp at nd; exact nd.1.1
    match hist : t.ledger.started with
    | [] => simp [hist] at fst
    | [_] => simp [hist] at fst snd; exact False.elim (no (fst.trans snd.symm))
    | _::_::_ => simp [hist] at le

theorem neverStartedRetry :
    replay strict init ([.message (.dispatch first),.message (.close first (.neverStarted true true))]
      ++ launch second) = some ⟨⟨some (second,true),[2,1],[2]⟩,none,[2]⟩ ∧
    replay strict init (launch first ++ [.message (.close first (.revoked true true true))] ++
      launch second) = none := by decide

#print axioms initial
#print axioms send
#print axioms one
#print axioms refines
#print axioms oncePerAttempt
#print axioms fencedStart
#print axioms afterRestart
#print axioms serialReplacement
#print axioms noEarlyRedispatch
#print axioms strictRefines
#print axioms serial
#print axioms requestLimit
#print axioms neverStartedRetry

end Wvn.RunnerLedger
