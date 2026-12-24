import SequenceWire
import LogReplay
import FrameIndependence
/- T02 projection of PS-WIRE-LOG-06, PS-MUT-00 and PS-PROJ-07.
   Values start at the empty watermark 0. Request replay is a stutter
   before append. Evidence for irreversible effects is append-only. -/
namespace Wvn.SequenceFold
open SequenceWire LogBounds
open FrameIndependence (Access Key)

abbrev Counter := String × String
abbrev Idem := String × String × String

def request : Event → Request
  | .issue x => x.req
  | .record x => x.req

def identity (x : Event) : Idem := ((request x).repo,(request x).actor,(request x).idem)

def idemKey (k : Idem) := Key.idem (some k.1) k.2.1 k.2.2

theorem sameIdentity (e f : Event) :
    identity e = identity f ↔ (request e).repo = (request f).repo ∧
      (request e).actor = (request f).actor ∧ (request e).idem = (request f).idem := by
  simp only [identity, Prod.mk.injEq]

theorem anotherRepo (h : (request e).repo ≠ (request f).repo) :
    identity e ≠ identity f := fun eq => h ((sameIdentity _ _).mp eq).1
def counter (x : Issue) : Counter := (x.req.repo,x.name)
def selector : Event → Key
  | .issue x => .repoSeq x.req.repo x.name
  | .record x => .repoIrreversible x.req.repo x.scope x.domain x.key

def access (e : Event) (grantReads : List Key) : Access :=
  let keys := [selector e,idemKey (identity e)]
  ⟨grantReads ++ keys,keys⟩

structure View where
  seq : Counter → Nat
  idem : Idem → Option Event
  effects : List Effect

def empty : View := ⟨fun _ => 0,fun _ => none,[]⟩

def ready (s : View) : Event → Bool
  | .issue x => decide (increment (s.seq (counter x)) = some x.value)
  | .record _ => true

def publish (s : View) (e : Event) : View :=
  let save := fun k => if k = identity e then some e else s.idem k
  match e with
  | .issue x => ⟨fun k => if k = counter x then x.value else s.seq k,save,s.effects⟩
  | .record x => ⟨s.seq,save,x::s.effects⟩

def apply (s : View) (e : Event) : Option View :=
  if valid e ∧ s.idem (identity e) = none ∧ ready s e then some (publish s e) else none

theorem commit : apply s e = some t ↔
    valid e = true ∧ s.idem (identity e) = none ∧ ready s e = true ∧ t = publish s e := by
  unfold apply
  split
  · rename_i h
    simp [h.1,h.2.1,h.2.2,eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨a,b,c,_⟩ => h ⟨a,b,c⟩

theorem issued (ok : apply s (.issue x) = some t) :
    x.value = s.seq (counter x)+1 ∧ x.value < M ∧
    t.seq (counter x) = x.value ∧
    ∀ k, k ≠ counter x → t.seq k = s.seq k := by
  obtain ⟨_,_,test,rfl⟩ := commit.mp ok
  simp only [ready,decide_eq_true_eq,incrementIff] at test
  refine ⟨test.2,by omega,by simp [publish],?_⟩
  intro k ne
  exact if_neg ne

theorem retained (ok : apply s e = some t) :
    t.idem (identity e) = some e ∧
    (∀ k y, s.idem k = some y → t.idem k = some y) ∧
    (∀ effect ∈ s.effects, effect ∈ t.effects) := by
  obtain ⟨_,newKey,_,rfl⟩ := commit.mp ok
  have other : ∀ k y, s.idem k = some y → k ≠ identity e := by
    intro k y prev same
    subst k
    simp [newKey] at prev
  cases e <;> refine ⟨by simp [publish],?_,?_⟩
  all_goals first
    | (intro k y prev; simp [publish,other _ _ prev,prev])
    | (intro y prev; simp [publish,prev])

def bump (e : Event) (k : Counter) : Nat :=
  match e with
  | .issue x => if k = counter x then 1 else 0
  | .record _ => 0

def count (k : Counter) (events : List Event) := (events.map (fun e => bump e k)).sum

theorem delta (ok : apply s e = some t) (k : Counter) :
    t.seq k = s.seq k + bump e k := by
  cases e with
  | issue x =>
    obtain ⟨inc,_,hit,other⟩ := issued ok
    by_cases same : k = counter x
    · simp [bump,same,hit,inc]
    · simp [bump,same,other k same]
  | record x =>
    obtain ⟨_,_,_,rfl⟩ := commit.mp ok
    rfl

abbrev replay := LogReplay.replay apply

theorem exactCount (ok : replay s xs = some t) (k : Counter) :
    t.seq k = s.seq k + count k xs := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay] at ok; simp [ok,count]
  | cons e xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [e]) (after := xs) ok
    have d := delta (e := e) (s := s) (t := m) first k
    rw [ih tail,d]
    simp [count,Nat.add_assoc]

theorem monotone (ok : replay s xs = some t) (k : Counter) : s.seq k ≤ t.seq k := by
  rw [exactCount ok k]; omega

theorem fromEmpty (ok : replay empty xs = some t) (k : Counter) : t.seq k = count k xs := by
  rw [exactCount ok]
  simp [empty]

theorem effectsPermanent (ok : replay s xs = some t) (mem : e ∈ s.effects) :
    e ∈ t.effects := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay] at ok; exact ok ▸ mem
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) ok
    exact ih tail ((retained (s := s) (e := a) (t := m) first).2.2 _ mem)

theorem effectsLogged (ok : apply s (.record e) = some t) :
    e ∈ t.effects ∧ t.seq = s.seq := by
  obtain ⟨_,_,_,rfl⟩ := commit.mp ok
  exact ⟨List.mem_cons_self,rfl⟩

theorem replayStable (ok : replay s xs = some t) (stored : s.idem k = some e) :
    t.idem k = some e := by
  induction xs generalizing s with
  | nil => simp [replay,LogReplay.replay] at ok; exact ok ▸ stored
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes apply s t (before := [a]) (after := xs) ok
    exact ih tail ((retained (s := s) (e := a) (t := m) first).2.1 _ _ stored)

theorem noSecondCommit (one : apply s a = some m) (suffix : replay m xs = some t)
    (same : identity b = identity a) : apply t b = none := by
  have stored := replayStable suffix (retained one).1
  simp [apply,same,stored]

theorem increasing (left : apply s (.issue a) = some m)
    (middle : replay m xs = some n) (right : apply n (.issue b) = some t)
    (same : counter a = counter b) : a.value < b.value := by
  have first := (issued left).2.2.1
  have le := monotone middle (counter b)
  rw [same] at first
  rw [(issued right).1]
  omega

theorem stopAtLimit (atLimit : s.seq (counter x) = M-1) :
    apply s (.issue x) = none := by
  simp [apply, ready, atLimit, exhaustion]

theorem conflictingActor (h : identity a = identity b) :
    FrameIndependence.admit [access a p,access b q] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact FrameIndependence.pairConflict (k := idemKey (identity b))
    ok (by simp [access,h]) (Or.inr (by simp [access]))

theorem conflictingSequence (h : counter a = counter b) :
    FrameIndependence.admit [access (.issue a) p,access (.issue b) q] = false := by
  have sel : selector (.issue a) = selector (.issue b) := by
    simp [counter,Prod.mk.injEq] at h
    simp [selector,h.1,h.2]
  apply Bool.eq_false_iff.mpr
  intro ok
  exact FrameIndependence.pairConflict (k := selector (.issue b))
    ok (by simp [access,sel]) (Or.inr (by simp [access]))

#print axioms sameIdentity
#print axioms anotherRepo
#print axioms commit
#print axioms issued
#print axioms retained
#print axioms delta
#print axioms exactCount
#print axioms monotone
#print axioms fromEmpty
#print axioms effectsPermanent
#print axioms effectsLogged
#print axioms replayStable
#print axioms noSecondCommit
#print axioms increasing
#print axioms stopAtLimit
#print axioms conflictingActor
#print axioms conflictingSequence

end Wvn.SequenceFold
