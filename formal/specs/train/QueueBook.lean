import QueueDependencies
import LogReplay
import LogSchemas

/- PS-MUT-QUE-01. Branch-local admission and failure index. The
   withdrawal list records removed names, never evidence of approval.
   The full status function is separate, as are admission signatures,
   the repository-wide allocator, and the landing group check. -/
namespace Wvn.QueueBook
open SequenceWire (Digest)
open WireCbor (Data)

structure Item where
  number : Nat
  change : String
  expected : Digest
  parent : Option String
  deriving DecidableEq

structure State where
  high : Nat
  queue : List Item
  withdrawn : List String
  repair : List String
  landed : List String := []
  deriving DecidableEq

def initial : State := ⟨0,[],[],[],[]⟩
def names (xs : List Item) := xs.map Item.change
def find (xs : List Item) (k : String) := xs.find? (fun x => x.change == k)
def next (s : State) (k : String) := (find s.queue k).bind Item.parent
def known (s : State) (k : String) := (find s.queue k).isSome || s.landed.contains k

def add (s : State) (q : Nat) (k : String) (d : Digest) (p : Data) : Option State := do
  let parent ← SequenceWire.readString p
  guard (s.high + 1 = q ∧ q < LogBounds.M ∧ k ∉ names s.queue ∧
    QueueDependencies.ok (next s) (known s) k parent = true)
  return {s with
    high := q, queue := s.queue ++ [⟨q,k,d,parent⟩],
    withdrawn := s.withdrawn.erase k, repair := s.repair.erase k}

def reserves (k : String) (x : Item) := x.change != k

def remove (s : State) (k : String) (eviction : Option Nat) : Option State := do
  let x ← find s.queue k
  let rest := s.queue.filter (reserves k)
  match eviction with
  | none => return {s with queue := rest,withdrawn := k::s.withdrawn}
  | some n =>
    guard (x.number = n)
    return {s with queue := rest,repair := k::s.repair}

def str : Data → Option String
  | .text k => some k
  | _ => none

def apply (s : State) (branch : String) : Data → Option State
  | .array [.nat 0,.array [.nat n,.text b,.text k,d,p,_]] => do
    guard (branch = b)
    add s n k (← Digest.read d) p
  | .array [.nat 1,.array [.text b,.text k]] => do
    guard (branch = b)
    remove s k none
  | .array [.nat 2,.array [.text b,.text k,.nat q,_]] => do
    guard (branch = b)
    remove s k (some q)
  | _ => none

def callerOnly (op : Data) (fields : List Data) : Bool :=
  match op,fields.getLast? with
  | .array [.nat 1,_],some (.array [.nat 2,_]) => false
  | .array [.nat 0,.array [_,_,_,_,p,g]],some (.array [.nat 2,_]) =>
      LogSchemas.notPresent p && LogSchemas.notPresent g
  | _,_ => true

def step (repo branch : String) (s : State) (raw : ByteArray) : Option State := do
  let value ← RecordCbor.decode raw
  guard (LogSchemas.inspect value = some 16)
  let .array [.text r,_,.array (op::args)] := value | none
  guard (r = repo ∧ callerOnly op args = true)
  apply s branch op

theorem fresh (ok : add s n k d p = some t) :
    s.high < t.high ∧ t.high = n ∧ n < LogBounds.M ∧ k ∉ names s.queue ∧
    ∃ parent, SequenceWire.readString p = some parent ∧
      QueueDependencies.ok (next s) (known s) k parent = true ∧
      t.queue = s.queue ++ [⟨n,k,d,parent⟩] := by
  simp [add,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨parent,h,⟨pos,lim,noDup,good⟩,rfl⟩ := ok
  exact ⟨show s.high < n by omega,rfl,lim,noDup,_,h,good,rfl⟩

theorem nextId (ok : add s n k d p = some t) : n = s.high + 1 := by
  simp [add,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,⟨same,_,_⟩,_⟩ := ok
  exact same.symm

theorem noShrink (ok : remove s k choice = some t) :
    t.high = s.high ∧ t.queue = s.queue.filter (reserves k) := by
  cases choice <;> simp [remove,guard,Option.bind_eq_some_iff] at ok <;> grind

theorem withdrawn (ok : remove s k none = some t) :
    t.withdrawn = k::s.withdrawn ∧ t.repair = s.repair := by
  simp [remove,Option.bind_eq_some_iff] at ok
  grind

theorem evicted (ok : remove s k (some q) = some t) :
    t.withdrawn = s.withdrawn ∧ t.repair = k::s.repair ∧
    ∃ x, find s.queue k = some x ∧ x.number = q := by
  simp [remove,guard,Option.bind_eq_some_iff] at ok
  grind

theorem exactlyOne (ok : remove s k mode = some t) :
    x ∈ t.queue ↔ x ∈ s.queue ∧ x.change ≠ k := by
  simp [(noShrink ok).2,reserves]

theorem retainedChild (ok : remove s k mode = some t) (m : x ∈ s.queue)
    (other : x.change ≠ k) (child : x.parent = some k) :
    x ∈ t.queue ∧ x.parent = some k := ⟨(exactlyOne ok).mpr ⟨m,other⟩,child⟩

theorem noAutoWithdrawal :
    callerOnly (.array [.nat 1,op]) [a,b,i,q,.array [.nat 2,.array []]] = false := rfl

theorem monotone (ok : step repo branch s raw = some t) : s.high ≤ t.high := by
  simp [step,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,_,_,h⟩ := ok
  split at h
  · split at h <;> try contradiction
    simp only [Option.bind_some] at h
    unfold apply at h
    split at h
    · simp [guard,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,_,a⟩ := h
      exact Nat.le_of_lt (fresh a).1
    · simp [guard,Option.bind_eq_some_iff] at h
      exact Nat.le_of_eq (noShrink h.2).1.symm
    · simp [guard,Option.bind_eq_some_iff] at h
      exact Nat.le_of_eq (noShrink h.2).1.symm
    · contradiction
  · contradiction

theorem retained (ok : LogReplay.replay (step repo branch) s xs = some t) : s.high ≤ t.high := by
  induction xs generalizing s with
  | nil => cases ok; exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨mid,h,tail⟩ := LogReplay.committedPrefixes (step repo branch) s t
      (before := [x]) (after := xs) ok
    exact Nat.le_trans (monotone (show step repo branch s x = some mid from h)) (ih tail)

theorem noReadmission (added : add s n k d p = some t)
    (later : LogReplay.replay (step repo branch) t xs = some u) :
    add u n k d p = none := by
  have high := (fresh added).2.1
  have ge := retained later
  have bad : ¬ u.high < n := by omega
  have skip : u.high + 1 ≠ n := by omega
  simp [add,guard,skip]

#print axioms fresh
#print axioms nextId
#print axioms noShrink
#print axioms withdrawn
#print axioms evicted
#print axioms exactlyOne
#print axioms retainedChild
#print axioms noAutoWithdrawal
#print axioms monotone
#print axioms retained
#print axioms noReadmission

end Wvn.QueueBook
