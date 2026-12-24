import LogReplay
/- PS-WIRE-CHK-04 and PS-MUT-CHK-01. One job, distinct attempts.
   A signed status concerns one complete origin. A durable stop closes
   late deliveries. A process restart alone supplies no such evidence. -/
namespace Wvn.AttemptChain
open LogBounds

structure Origin where
  repo : Nat
  kind : Nat
  job : Nat
  attempt : Nat
  runner : Nat
  signer : Nat
  request : Nat
  epoch : Nat
  deriving DecidableEq, BEq

def dispatchNeeded (kind : Nat) (strict dupSafe : Bool) :=
  !(kind == 0 && strict && dupSafe)

theorem skipOnly : dispatchNeeded k strict dupSafe = false ↔
    k = 0 ∧ strict = true ∧ dupSafe = true := by
  simp [dispatchNeeded,and_assoc]

inductive Stop where
  | neverStarted (verified fsynced : Bool)
  | settled (verified cleanup : Bool) (terminal : Nat)
  | revoked (signer runner terminated : Bool)
  deriving DecidableEq

def proof (running : Bool) : Stop → Bool
  | .neverStarted verified durable => verified && durable && !running
  | .settled verified cleanup _ => verified && cleanup
  | .revoked signer runner stopped => signer && runner && stopped

structure State where
  live : Option (Origin × Bool)
  seen : List Nat
  started : List Nat
  deriving DecidableEq

def initial : State := ⟨none,[],[]⟩

inductive Event where
  | dispatch (origin : Origin)
  | deliver (origin : Origin)
  | close (origin : Origin) (status : Stop)
  | failover

def step (s : State) : Event → Option State
  | .dispatch o =>
    if s.live = none ∧ 0 < o.attempt ∧ o.attempt < M ∧ o.attempt ∉ s.seen ∧
       (∀ n ∈ s.seen, n < o.attempt) then
      some {s with live := some (o,false), seen := o.attempt::s.seen}
    else none
  | .deliver o =>
    if s.live = some (o,false) ∧ o.attempt ∉ s.started then
      some {s with live := some (o,true), started := o.attempt::s.started}
    else none
  | .close o status =>
    match s.live with
    | none => none
    | some (p,running) =>
      if o = p ∧ proof running status then some {s with live := none} else none
  | .failover => some s

theorem dispatchFirst (ok : step s (.deliver o) = some t) :
    s.live = some (o,false) ∧ o.attempt ∉ s.started ∧
    t.live = some (o,true) ∧ t.started = o.attempt :: s.started := by
  rw [step] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.1,h.2,rfl,rfl⟩
  · contradiction

theorem stopFirst (ok : step s (.dispatch o) = some t) :
    s.live = none ∧ o.attempt ∉ s.seen ∧ t.live = some (o,false) := by
  rw [step] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.1,h.2.2.2.1,rfl⟩
  · contradiction

theorem increasing (ok : step s (.dispatch o) = some t) :
    0 < o.attempt ∧ o.attempt < M ∧ (∀ n ∈ s.seen, n < o.attempt) ∧
    t.seen = o.attempt :: s.seen := by
  rw [step] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.2,rfl⟩
  · contradiction

theorem binds (ok : step s (.close o status) = some t) :
    ∃ run, s.live = some (o,run) ∧ proof run status = true ∧ t.live = none := by
  cases h : s.live with
  | none => simp [step,h] at ok
  | some pair =>
    obtain ⟨p,r⟩ := pair
    simp [step,h] at ok
    obtain ⟨⟨rfl,good⟩,rfl⟩ := ok
    exact ⟨r,rfl,good,rfl⟩

theorem restart (live : s.live ≠ none) :
    LogReplay.replay step s [.failover,.dispatch o] = none := by
  simp [LogReplay.replay,step,live]

theorem extend (h : step s a = some t) (nd : s.started.Nodup) : t.started.Nodup := by
  cases a with
  | deliver o =>
    obtain ⟨_,fresh,_,eq⟩ := dispatchFirst h
    rw [eq]
    exact List.nodup_cons.mpr ⟨fresh,nd⟩
  | dispatch o => rw [step] at h; split at h <;> cases h; exact nd
  | close o reason =>
    obtain ⟨r,active,good,_⟩ := binds h
    simp [step,active,good] at h
    subst t
    exact nd
  | failover => cases h; exact nd

theorem eachOnce (ok : LogReplay.replay step s events = some t)
    (nd : s.started.Nodup) : t.started.Nodup := by
  induction events generalizing s with
  | nil => cases ok; exact nd
  | cons e es ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes step s t (before := [e]) (after := es) ok
    exact ih tl (extend (a := e) hd nd)

def Fenced (s : State) (n : Nat) :=
  n ∈ s.seen ∧ ∀ x r, s.live = some (x,r) → x.attempt ≠ n

theorem preserves (h : step s e = some t) (f : Fenced s n) : Fenced t n := by
  obtain ⟨hit,other⟩ := f
  cases e with
  | dispatch x =>
    have fresh := (stopFirst h).2.1
    rw [step] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_of_mem _ hit,by
        intro y r matchLive
        cases matchLive
        exact fun eq => fresh (eq.symm ▸ hit)⟩
    · contradiction
  | deliver x =>
    have same := (dispatchFirst h).1
    rw [step] at h
    split at h
    · cases h
      exact ⟨hit,by intro y r same'; cases same'; exact other _ _ same⟩
    · contradiction
  | close x status =>
    obtain ⟨r,active,good,_⟩ := binds h
    simp [step,active,good] at h
    subst t
    exact ⟨hit,by simp⟩
  | failover => cases h; exact ⟨hit,other⟩

theorem permanent (ok : LogReplay.replay step s es = some t) (f : Fenced s n) :
    Fenced t n := by
  induction es generalizing s with
  | nil => cases ok; exact f
  | cons e es ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes step s t (before := [e]) (after := es) ok
    exact ih tl (preserves (e := e) hd f)

theorem noLateStart (h : Fenced s x.attempt) : step s (.deliver x) = none := by
  have blocked : s.live ≠ some (x,false) := fun eq => h.2 x false eq rfl
  simp [step,blocked]

def a : Origin := ⟨1,3,7,1,1,9,20,1⟩
def b : Origin := ⟨1,3,7,2,2,10,20,2⟩

theorem twoSerialStarts :
    LogReplay.replay step initial [.dispatch a,.deliver a,.failover,
      .close a (.revoked true true true),.dispatch b,.deliver b] =
      some ⟨some (b,true),[2,1],[2,1]⟩ := by decide

theorem noForgottenTombstone :
    LogReplay.replay step initial [.dispatch a,.close a (.neverStarted true true),
      .failover,.dispatch b,.deliver a] = none ∧
    LogReplay.replay step initial [.dispatch a,.close a (.neverStarted true false)] = none ∧
    LogReplay.replay step initial [.dispatch a,.deliver a,.close a (.neverStarted true true)] = none := by decide

#print axioms skipOnly
#print axioms dispatchFirst
#print axioms stopFirst
#print axioms increasing
#print axioms binds
#print axioms restart
#print axioms extend
#print axioms eachOnce
#print axioms preserves
#print axioms permanent
#print axioms noLateStart
#print axioms twoSerialStarts
#print axioms noForgottenTombstone

end Wvn.AttemptChain
