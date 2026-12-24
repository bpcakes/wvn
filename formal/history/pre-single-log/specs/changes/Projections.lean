/-
§§5,8,9. Extensional models for three uses of derived data. They
exclude the physical encoding, parser and time-to-query.
-/
namespace Wvn.Projection
variable {Event Key Value File Term : Type}

-- An event ID denotes one immutable payload. A later causal value for
-- the same field supersedes its ancestor. Concurrent values remain visible.
def Frontier (field : Event → Key) (precedes : Event → Event → Prop)
    (log : List Event) (key : Key) (e : Event) :=
  e ∈ log ∧ field e = key ∧ ¬∃ f, f ∈ log ∧ field f = key ∧ precedes e f

theorem deterministic (field : Event → Key) (precedes : Event → Event → Prop)
    (a b : List Event) (seen : ∀ e, e ∈ a ↔ e ∈ b) :
    Frontier field precedes a = Frontier field precedes b := by
  funext k e
  apply propext
  simp only [Frontier, seen]

theorem duplicate (field : Event → Key) (precedes : Event → Event → Prop)
    (log : List Event) (e : Event) (seen : e ∈ log) :
    Frontier field precedes (e :: log) = Frontier field precedes log := by
  apply deterministic
  intro f
  constructor
  · intro h
    rcases List.mem_cons.mp h with eq | old
    · exact eq.symm ▸ seen
    · exact old
  · exact fun h => .tail _ h

theorem concurrent {field : Event → Key} {precedes : Event → Event → Prop}
    {log : List Event} {k : Key} {e f : Event}
    (a : Frontier field precedes log k e) (b : Frontier field precedes log k f) :
    ¬precedes e f ∧ ¬precedes f e :=
  ⟨fun h => a.2.2 ⟨f,b.1,b.2.1,h⟩,fun h => b.2.2 ⟨e,a.1,a.2.1,h⟩⟩

-- A complete delta names every replaced or removed file. Removed files
-- have no terms. An unchanged file uses the immutable base posting set.
def scan (tokens : Value → Term → Prop) (s : File → Option Value) (t : Term) (f : File) :=
  ∃ v, s f = some v ∧ tokens v t

def postings (base delta : Term → File → Prop) (changed : File → Prop)
    (t : Term) (f : File) := (base t f ∧ ¬ changed f) ∨ (changed f ∧ delta t f)

theorem indexMatchesScan (tokens : Value → Term → Prop)
    (base next : File → Option Value) (changed : File → Prop)
    (complete : ∀ f, ¬ changed f → base f = next f) :
    postings (scan tokens base) (scan tokens next) changed = scan tokens next := by
  funext t f
  apply propext
  by_cases hit : changed f
  · simp [postings,hit]
  · simp [postings,scan,hit,complete f hit]

-- Abstract structural merge on independent named entries. No semantics
-- of Rust, TOML or JavaScript is assumed merely from a syntax category.
open Classical in
noncomputable def overlay (base next : Key → Value) (delta : Key → Prop) :=
  fun k => if delta k then next k else base k

theorem commute (base left right : Key → Value) (a b : Key → Prop)
    (agree : ∀ k, a k → b k → left k = right k) :
    overlay (overlay base left a) right b = overlay (overlay base right b) left a := by
  funext k
  by_cases x : a k
  · by_cases y : b k
    · simp [overlay,x,y,agree k x y]
    · simp [overlay,x,y]
  · simp [overlay,x]

-- Import by (Repository, Git object). A shared object does not override
-- another Repository's mapping. Export has a many-to-one reverse index.
def record (imports : Nat → Nat → Option Nat) (repo oid rev : Nat) :=
  fun r o => if r = repo ∧ o = oid then some rev else imports r o

theorem fork (imports : Nat → Nat → Option Nat) (r s oid rev : Nat) (other : s ≠ r) :
    record imports r oid rev s oid = imports s oid := by simp [record,other]

def reverseIndex (exported : Nat → Nat → Nat → Nat) (repo profile oid revision : Nat) :=
  exported repo profile revision = oid

theorem allMatches (exported : Nat → Nat → Nat → Nat) (repo profile a b : Nat)
    (same : exported repo profile a = exported repo profile b) :
    reverseIndex exported repo profile (exported repo profile a) a ∧
    reverseIndex exported repo profile (exported repo profile a) b := ⟨rfl,same.symm⟩

#print axioms deterministic
#print axioms duplicate
#print axioms concurrent
#print axioms indexMatchesScan
#print axioms commute
#print axioms fork
#print axioms allMatches
end Wvn.Projection
