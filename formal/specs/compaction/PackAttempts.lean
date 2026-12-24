import IncarnationCode

/- PS-CORE-04 and PS-MUT-PUB-01. The serial is consumed before any
   provider I/O. Used names below are ghost state. A process that loses
   its volatile counter can only write after a new successful claim. -/
namespace Wvn.PackAttempts
open IncarnationCode LogBounds

structure Writer where
  active : Bool
  high : State
  history : List String
  deriving DecidableEq

def initial : Writer := ⟨true,⟨1,0⟩,[]⟩

def good (w : Writer) := bounded w.high ∧ w.history.Nodup ∧ ∀ k ∈ w.history, used w.high k

inductive Op where
  | start (incarnation : String)
  | finish
  | timeout
  | stop
  | failover (epoch : Nat)
  deriving DecidableEq

def step (s : Writer) : Op → Option Writer
  | .start key => do
    guard s.active
    let (b,n) ← fresh s.high
    guard (key = n)
    return ⟨true,b,key::s.history⟩
  | .finish | .timeout => some s
  | .stop => some {s with active := false}
  | .failover e =>
    if s.high.epoch+1 = e ∧ e < M then some ⟨true,⟨e,0⟩,s.history⟩ else none

theorem consumed (ok : step s (.start k) = some t) :
    s.active = true ∧ fresh s.high = some (t.high,k) ∧ t.history = k::s.history := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨live,_,_,one,rfl,rfl⟩ := ok
  exact ⟨live,one,rfl⟩

theorem preserve (h : good s) (ok : step s action = some t) :
    good t ∧ ∀ k ∈ s.history, k ∈ t.history := by
  obtain ⟨range,noDup,issued⟩ := h
  cases action with
  | start k =>
    obtain ⟨_,f,eq⟩ := consumed ok
    obtain ⟨newBound,same,next,_⟩ := alloc f
    obtain ⟨notBefore,now,_⟩ := newName f
    unfold good
    rw [eq]
    refine ⟨⟨newBound,List.nodup_cons.mpr ⟨fun p => notBefore (issued k p),noDup⟩,?_⟩,
      fun i m => List.mem_cons_of_mem k m⟩
    intro i hit
    rcases List.mem_cons.mp hit with rfl|prior
    · exact now
    obtain ⟨e,a,v,le,pos,lt,id,old⟩ := issued _ prior
    exact ⟨e,a,v,le,pos,lt,id,by omega⟩
  | failover epoch =>
    simp [step] at ok
    obtain ⟨⟨rfl,lt⟩,rfl⟩ := ok
    refine ⟨⟨⟨Nat.zero_lt_succ _,lt,show 0 < U by decide⟩,noDup,?_⟩,fun i m => m⟩
    intro i hit
    obtain ⟨e,a,v,le,pos,lim,id,old⟩ := issued _ hit
    exact ⟨e,a,v,le,pos,lim,id,Or.inl (Nat.lt_succ_of_le (by omega))⟩
  | stop | finish | timeout =>
    simp [step] at ok
    subst t
    exact ⟨⟨range,noDup,issued⟩,fun i m => m⟩

theorem arbitrary (h : good s) (ok : LogReplay.replay step s events = some t) :
    good t ∧ ∀ k ∈ s.history, k ∈ t.history := by
  induction events generalizing s with
  | nil => cases ok; exact ⟨h,fun _ m => m⟩
  | cons a xs ih =>
    obtain ⟨_,one,more⟩ := LogReplay.committedPrefixes step s t (before := [a]) (after := xs) ok
    obtain ⟨g,keep⟩ := preserve h (action := a) one
    obtain ⟨g',more⟩ := ih g more
    exact ⟨g',fun i m => more i (keep i m)⟩

theorem noRetry (h : good s) (start : step s (.start k) = some t)
    (log : LogReplay.replay step t events = some u) : step u (.start k) = none := by
  obtain ⟨g,keep⟩ := arbitrary (preserve h start).1 log
  have prior : k ∈ u.history := keep k (by rw [(consumed start).2.2]; exact .head _)
  cases eq : step u (.start k) with
  | none => rfl
  | some v => exact False.elim ((newName (consumed eq).2.1).1 (g.2.2 _ prior))

theorem allDistinct (ok : LogReplay.replay step initial ops = some t) : t.history.Nodup := by
  have g : good initial := ⟨by unfold bounded; decide,by simp [initial],by simp [initial]⟩
  exact (arbitrary g ok).1.2.1

theorem claim (h : LogOrder.step c head = some n) (exclusive : head.tags = [1])
    (started : 0 < c.len) (view : s.high.epoch = c.epoch) :
    step s (.failover n.epoch) = some ⟨true,⟨n.epoch,0⟩,s.history⟩ := by
  rcases LogOrder.handover h started with ⟨_,_,inc,_⟩|⟨ne,_⟩
  · have bound : n.epoch < M := (LogOrder.onTip h).2.2.2.2.2.2.1
    simp [step,view,← inc,bound]
  · simp [exclusive] at ne

theorem exhaustion : fresh ⟨1,U-1⟩ = none ∧
    step ⟨true,⟨M-1,0⟩,[]⟩ (.failover M) = none := by decide

#print axioms consumed
#print axioms preserve
#print axioms arbitrary
#print axioms noRetry
#print axioms allDistinct
#print axioms claim
#print axioms exhaustion

end Wvn.PackAttempts
