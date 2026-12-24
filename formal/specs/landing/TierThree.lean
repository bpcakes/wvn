import CheckHistory
import ScopeMaterial

/- PS-WIRE-POL-01. Static exclusions plus state_key paths at the entire
   admitted prefix. Dispatch contains an operation digest, not a path.
   Distinguish an operation without a logged path binding from a proven
   disjoint path. No inference from job name or deployment module data. -/
namespace Wvn.TierThree
open WireCbor (Data)
open SequenceWire (Digest)
open RepositoryAccess (Path)
open CheckHistory (History Block)

def fixed (p : Path) :=
  decide (".wvn" ∈ p ∨ "migrations" ∈ p) ||
    (decide (".sqlx" ∉ p) && p.getLast?.any fun name => (UnicodePath.fold name).endsWith ".sql")

inductive Fact
  | state (key : Path) (effect : Option Digest)
  | dispatch (effect : Digest) (origin : ByteArray)
  | never (origin : ByteArray)
  deriving DecidableEq

def read (r : String) : Data → Option (List Fact)
  | .array [.text repo,.nat 19,.array [.nat 1,
      .array [.array [.text owner,_,_,.text name],_,_,op,_,_,_,_,_]]] => do
    guard (owner = repo)
    if r ≠ repo then return []
    let ref ← match op with
      | .null => some none
      | _ => some <$> Digest.read op
    return [.state (name.splitOn "/") ref]
  | .array [.text repo,.nat 13,.array [job@(.array [.text owner,.nat 3,_,_,_,_,_,_]),
       .array [_,_,_,_,_,_,_,_,op,_]]] => do
    guard (owner = repo)
    if r ≠ repo then return []
    return [.dispatch (← Digest.read op) (← JournalCbor.encodeAt 32 job)]
  | .array [.text repo,.nat 14,.array [_,job@(.array [.text owner,.nat 3,_,_,_,_,_,_]),
       .nat 3,_,_,_]] => do
    guard (owner = repo)
    if r ≠ repo then return []
    return [.never (← JournalCbor.encodeAt 32 job)]
  | .array [_,.nat 19,.array [.nat 1,_]] => none
  | .array [_,.nat 13,.array [.array [_,.nat 3,_,_,_,_,_,_],_]] => none
  | .array [_,_,_] => some []
  | _ => none

def notes (repo : String) (entries : List Data) :=
  (entries.mapM (read repo)).map List.flatten

def index (repo : String) (history : History) := notes repo (history.flatMap Block.slots)

def bound (xs : List Fact) (op : Digest) :=
  xs.any fun
    | .state _ (some id') => decide (op = id')
    | _ => false

-- PrefixJobs verifies ordinal order, exact prior dispatch, a unique
-- settlement and its signature. The exception compares all eight
-- canonical origin fields. A new attempt on the same operation has
-- its own obligation, including on an empty residual.
def complete (xs : List Fact) :=
  xs.all fun
    | .dispatch op job => bound xs op || decide (.never job ∈ xs)
    | _ => true

def keys (xs : List Fact) := xs.filterMap fun
  | .state p _ => some p
  | _ => none

inductive Decision
  | excluded
  | missingBinding
  | eligible
  deriving DecidableEq

def decidePath (xs : List Fact) (p : Path) :=
  if fixed p || decide (p ∈ keys xs) then Decision.excluded
  else if complete xs then Decision.eligible else Decision.missingBinding

theorem slot (ok : index repo h = some xs) (frame : f ∈ h)
    (mem : e ∈ f.slots) (found : read repo e = some fs) (hit : x ∈ fs) : x ∈ xs := by
  simp [index,notes,Option.map_eq_some_iff] at ok
  obtain ⟨values,scan,rfl⟩ := ok
  have pos : e ∈ h.flatMap Block.slots := List.mem_flatMap.mpr ⟨f,frame,mem⟩
  obtain ⟨ys,m,same⟩ := EvidenceClosure.allInputs scan pos
  cases Option.some.inj (same.symm.trans found)
  exact List.mem_flatten.mpr ⟨_,m,hit⟩

theorem excludes (hit : Fact.state p e ∈ xs) : p ∈ keys xs :=
  List.mem_filterMap.mpr ⟨_,hit,rfl⟩

theorem staticBlock (isFixed : fixed p = true) : decidePath xs p = .excluded := by
  simp [decidePath,isFixed]

theorem loggedBlock (hit : Fact.state p e ∈ xs) : decidePath xs p = .excluded := by
  simp [decidePath,excludes hit]

theorem linked (ok : complete xs = true) (job : Fact.dispatch op origin ∈ xs)
    (possible : Fact.never origin ∉ xs) :
    ∃ p, Fact.state p (some op) ∈ xs := by
  have active : bound xs op || decide (Fact.never origin ∈ xs) :=
    List.all_eq_true.mp ok _ job
  have yes : bound xs op = true := by simpa [possible] using active
  obtain ⟨f,hit,good⟩ := List.any_eq_true.mp yes
  cases f with
  | dispatch _ _ | never _ => contradiction
  | state p id' =>
    cases id' with
    | none => contradiction
    | some d => simp at good; exact ⟨p,good.symm ▸ hit⟩

theorem replacement (a : earlier ≠ later) :
    complete [.dispatch op earlier,.never earlier,.dispatch op later] = false := by
  simp [complete,bound,Ne.symm a]

theorem stopped : complete [.dispatch op origin,.never origin] = true := by
  simp [complete]

theorem unknown (pending : Fact.dispatch op origin ∈ xs)
    (possible : Fact.never origin ∉ xs)
    (missing : ∀ p, Fact.state p (some op) ∉ xs) : decidePath xs p ≠ .eligible := by
  have no : complete xs ≠ true := by
    intro ok
    obtain ⟨q,h⟩ := linked ok pending possible
    exact missing q h
  simp [decidePath,no]
  split <;> simp

#print axioms slot
#print axioms excludes
#print axioms staticBlock
#print axioms loggedBlock
#print axioms linked
#print axioms replacement
#print axioms stopped
#print axioms unknown

end Wvn.TierThree
