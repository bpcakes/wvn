import Capabilities
/- §§1, 7.3 and 8. Principal IDs are authenticated before lookup. Absence
   from the root registry covers both unknown and revoked principals. -/
namespace Wvn.Sponsor
open Capabilities

inductive Subject where
  | revision | event | claim | slotLease | resourceLease | release | deployment
  deriving DecidableEq

structure Record where
  subject : Subject
  provenance : Provenance

def Admit (roots : Registry) (r : Record) := Attributed roots r.provenance

structure Rules where
  humanOnly : Bool
  independent : Bool

def eligible (roots : Registry) (policy : Rules) (p : Provenance) :=
  Attributed roots p ∧ (policy.humanOnly = true → roots p.sponsor = some .Human)

structure IndependentReview (roots : Registry) (policy : Rules)
    (author approver : Provenance) : Prop where
  authorValid : eligible roots policy author
  approverValid : eligible roots policy approver
  thread : approver.thread ≠ author.thread
  actor : approver.actor ≠ author.actor
  root : policy.independent = true → approver.sponsor ≠ author.sponsor

variable {roots : Registry} {r : Record} {policy : Rules} {p q : Provenance}

theorem mandatory (ok : Admit roots r) :
    roots r.provenance.sponsor = some .Human ∨ roots r.provenance.sponsor = some .Fleet := by
  obtain ⟨k,eq,_⟩ := ok
  cases k
  · exact .inl eq
  · exact .inr eq

theorem direct (ok : Attributed roots p) (cli : p.agent = none) :
    roots p.sponsor = some .Human ∧ p.actor = p.sponsor := by
  obtain ⟨k,eq,h⟩ := ok
  exact ⟨(h cli).1 ▸ eq,(h cli).2⟩

theorem absent (unknown : roots r.provenance.sponsor = none) : ¬Admit roots r := by
  intro ok
  rcases mandatory ok with h | h <;> rw [unknown] at h <;> contradiction

theorem noSelf (same : p.thread = q.thread ∨ p.actor = q.actor) :
    ¬IndependentReview roots policy p q := by
  intro ok
  exact same.elim (fun h => ok.thread h.symm) fun h => ok.actor h.symm

theorem distinctRoots (enforced : policy.independent = true) (same : p.sponsor = q.sponsor) :
    ¬IndependentReview roots policy p q := fun ok => ok.root enforced same.symm

theorem humanOnly (required : policy.humanOnly = true) (fleet : roots p.sponsor = some .Fleet) :
    ¬eligible roots policy p := by
  intro ok
  have human := ok.2 required
  rw [fleet] at human
  contradiction

-- A quorum counts distinct root IDs, never the number of Agent threads.
-- The caller supplies membership and verified votes for one exact override.
structure Quorum (roots : Registry) (owners : List Nat) (threshold : Nat)
    (attested : Nat → Prop) (votes : List Nat) : Prop where
  nonzero : 0 < threshold
  enough : threshold ≤ votes.length
  unique : votes.Nodup
  eligible : ∀ id ∈ votes, id ∈ owners ∧ roots id ≠ none ∧ attested id

theorem duplicate {owners : List Nat} {n id : Nat} {votes : List Nat} {signed : Nat → Prop}
    (seen : id ∈ votes) : ¬Quorum roots owners n signed (id :: votes) :=
  fun ok => (List.nodup_cons.mp ok.unique).1 seen

def enrolled : Registry
  | 1 => some .Human
  | 2 => some .Fleet
  | _ => none

def worker : Provenance := ⟨7,2,some .agy,some 9,41,40,some 5⟩
def human : Provenance := ⟨1,1,none,none,22,22,none⟩

theorem autonomous : IndependentReview enrolled ⟨false,true⟩ worker human := by
  refine ⟨⟨⟨.Fleet,rfl,?_⟩,?_⟩,⟨⟨.Human,rfl,fun _ => ⟨rfl,rfl⟩⟩,?_⟩,
    by decide,by decide,fun _ => by decide⟩ <;> simp [worker]

theorem noPretendHuman : ¬Attributed enrolled {worker with actor := 2, agent := none} := by
  intro ok
  have wrong := (direct ok rfl).1
  change some PrincipalKind.Fleet = some PrincipalKind.Human at wrong
  contradiction

theorem twoOwners : Quorum enrolled [1,2] 2 (fun id => id ≤ 2) [1,2] := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro id h
  simp at h
  rcases h with rfl | rfl <;> simp [enrolled]

-- sharded MUT-POL-02. A threshold alone misses the Human condition.
def HumanVote (roots : Registry) (owners votes : List Nat) :=
  (∃ h ∈ owners, roots h = some .Human) → ∃ h ∈ votes, roots h = some .Human

structure PolicyQuorum (roots : Registry) (owners : List Nat) (threshold : Nat)
    (attested : Nat → Prop) (votes : List Nat) : Prop extends
    Quorum roots owners threshold attested votes where
  human : HumanVote roots owners votes

theorem noFleetOnly (live : a ∈ owners) (humanRoot : roots a = some .Human)
    (allFleet : ∀ i ∈ votes, roots i = some .Fleet) :
    ¬PolicyQuorum roots owners t proof votes := by
  intro valid
  obtain ⟨i,hit,h⟩ := valid.human ⟨a,live,humanRoot⟩
  rw [allFleet i hit] at h
  contradiction

theorem countInsufficient :
    Quorum enrolled [1,2] 1 (fun _ => True) [2] ∧
    ¬PolicyQuorum enrolled [1,2] 1 (fun _ => True) [2] := by
  constructor
  · exact ⟨by decide,by decide,by decide,by simp [enrolled]⟩
  · exact noFleetOnly (a := 1) (by decide) rfl (by simp [enrolled])

#print axioms mandatory
#print axioms direct
#print axioms absent
#print axioms noSelf
#print axioms distinctRoots
#print axioms humanOnly
#print axioms duplicate
#print axioms autonomous
#print axioms noPretendHuman
#print axioms twoOwners
#print axioms noFleetOnly
#print axioms countInsufficient
end Wvn.Sponsor
