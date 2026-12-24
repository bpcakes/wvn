import QueueCohort

/- PS-WIRE-LOG-05, PS-WIRE-REL-01. Approval by itself conveys no
   autonomous landing authority. A filtered observation checks the
   lower bound on hidden slots and relies on the authenticated writer
   for the foreign roster. It cannot recompute that roster. -/
namespace Wvn.QueueLanding
open QueueProjection QueueCohort
open EntryMerkle (Hash)

structure Past where
  repo : String
  branch : String
  change : String
  revision : SequenceWire.Digest
  spent : Option String
  deriving DecidableEq

def mark (q : List Row) (p : Position) : Past :=
  ⟨p.repo,p.branch,p.change,p.revision,(linked q p).map Group.id⟩

def visible (r : String) (ps : List Position) := ps.filter (fun p => p.repo == r)
def prior (r : String) (xs : List Past) := xs.filter (fun p => p.repo == r)
-- The durable occurrence test is a necessary condition. QueueLineage
-- additionally intersects these occurrences with the live Branch index.
def landed (xs : List Past) (r b c : String) :=
  xs.any fun y => y.repo == r && y.branch == b && y.change == c

def permission (q : List Row) (p : Position) :=
  !p.automatic || (lookup q p).any (fun x => decide (x.expected = p.revision))

def ordered (past : List Past) (q : List Row) (p : Position) :=
  ((lookup q p).bind Row.parent).all fun k =>
    p.earlier.contains k || landed past p.repo p.branch k

def valid (past : List Past) (q : List Row) (p : Position) :=
  permission q p && ordered past q p &&
    (linked q p).all (fun g => !(past.filterMap Past.spent).contains g.id)

def full (h : Hash) (past : List Past) (q : List Row) (ps : List Position) :=
  ps.all fun p => valid past q p && (linked q p).all (matchesGroup h q ps p)

def filtered (past : List Past) (q : List Row) (ps : List Position) (n : Nat) (attested : Bool) :=
  decide (n < 64) && ps.all fun p => valid past q p &&
    (linked q p).all (fun g => attested && decide (g.count - 1 ≤ n))

theorem active (ok : permission q p = true) (auto : p.automatic = true) :
    ∃ x, lookup q p = some x ∧ x.expected = p.revision := by
  simpa [permission,auto,Option.any_eq_true] using ok

theorem withdrawn (auto : p.automatic = true) (empty : lookup q p = none) :
    permission q p = false := by simp [permission,auto,empty]

theorem stale (auto : p.automatic = true) (found : lookup q p = some x)
    (diff : x.expected ≠ p.revision) : permission q p = false := by
  simp [permission,auto,found,diff]

theorem dependency (ok : ordered past q p = true) (m : lookup q p = some x)
    (dep : x.parent = some k) :
    k ∈ p.earlier ∨ landed past p.repo p.branch k = true := by
  simpa [ordered,m,dep] using ok

theorem committed (ok : full h past q ps = true) (m : p ∈ ps) (hit : linked q p = some g) :
    matchesGroup h q ps p g = true ∧ g.id ∉ past.filterMap Past.spent := by
  have yes := List.all_eq_true.mp ok p m
  simp [valid,hit] at yes
  exact ⟨yes.2,by simpa using yes.1.2⟩

theorem necessary (ok : filtered past q ps n trusted = true)
    (m : p ∈ ps) (hit : linked q p = some g) : trusted = true ∧ g.count - 1 ≤ n := by
  simpa [hit] using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p m)).2

theorem sameLookup (site : p.repo = r) :
    lookup (localRows r q) p = lookup q p := by
  subst r
  induction q with
  | nil => rfl
  | cons x q ih =>
    by_cases h : x.repo = p.repo
    · simp [lookup,localRows,h,List.find?_cons] at ih ⊢
      rw [ih]
    · simp [lookup,localRows,h,identifies,same] at ih ⊢
      exact ih

theorem localMark (site : p.repo = r) :
    mark (localRows r q) p = mark q p := by simp [mark,linked,sameLookup site]

#print axioms active
#print axioms withdrawn
#print axioms stale
#print axioms dependency
#print axioms committed
#print axioms necessary
#print axioms sameLookup
#print axioms localMark
end Wvn.QueueLanding
