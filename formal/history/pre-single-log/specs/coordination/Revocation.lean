import JournalFrame
/- Durable broadcast evidence at the winning FinalizeRevoke ordinal.
   Each registration through that prefix must have projected this operation.
   Later registrations take the finalized deny set at creation. -/
namespace Wvn.Revocation
open JournalFrame

inductive Subject where
  | signer (id : Nat)
  | sponsor (id : Nat)
  | runner (id : Nat)
  | token (id : Nat)
  | issuer (id : Nat)
  deriving DecidableEq

structure Op where
  id : Nat
  subject : Subject
  beginOrdinal : Nat
  deriving DecidableEq

inductive Control where
  | create (repo : Nat)
  | beginRevoke (op : Op)
  | finalizeRevoke (op : Op)
  | beginRestore (install : Nat)
  | finalizeRestore (install : Nat)
  | other (id : Nat)
  deriving DecidableEq

-- The control list projects registration and revocation events with
-- their source frame ordinal, so positions within frames are irrelevant.
abbrev ControlLog := List (Nat × Control)
abbrev Sync := Nat → List Op
def Active (log : ControlLog) (repo : Nat) := ∃ i, (i, Control.create repo) ∈ log
def Complete (log : ControlLog) (seen : Sync) (op : Op) :=
  ∀ r, Active log r → op ∈ seen r

structure Ready (log : ControlLog) (seen : Sync) (op : Op) (n : Nat) : Prop where
  begun : (op.beginOrdinal, Control.beginRevoke op) ∈ log
  prior : op.beginOrdinal < n
  fresh : ∀ i, (i, Control.finalizeRevoke op) ∉ log
  projected : Complete log seen op

def Denied (atFinalize : ControlLog) (seen : Sync) (inherited : Sync) (r : Nat) (s : Subject) :=
  ∃ op, op.subject = s ∧
    ((Active atFinalize r ∧ op ∈ seen r) ∨ (¬Active atFinalize r ∧ op ∈ inherited r))

theorem newBeforeFinalize (before : ControlLog) (seen : Sync) (op : Op) (r i : Nat)
    (missing : op ∉ seen r) :
    ¬ Ready (before ++ [(i,.create r)]) seen op n := by
  intro ok
  exact missing (ok.projected r ⟨i, by simp⟩)

theorem revalidate (before additions : ControlLog) (seen : Sync) (op : Op)
    (current : Complete before seen op)
    (extra : ∀ r, Active additions r → op ∈ seen r) : Complete (before ++ additions) seen op := by
  rintro r ⟨i,mem⟩
  rcases List.mem_append.mp mem with left | right
  · exact current r ⟨i,left⟩
  · exact extra r ⟨i,right⟩

theorem noEarlyAck (ok : Ready log seen op n) (active : Active log r) : op ∈ seen r :=
  ok.projected r active

theorem covered (ok : Ready log seen op n) (inherited : Sync)
    (new : ¬Active log r → op ∈ inherited r) : Denied log seen inherited r op.subject := by
  refine ⟨op,rfl,?_⟩
  by_cases earlier : Active log r
  · exact .inl ⟨earlier,ok.projected r earlier⟩
  · exact .inr ⟨earlier,new earlier⟩

theorem exactOperation (ok : Ready log seen op n) (active : Active log r)
    (only : seen r = [other]) : op = other := by
  simpa [only] using ok.projected r active

theorem noSecondFinalize (log : ControlLog) (op : Op) (i n : Nat) (seen : Sync) :
    ¬ Ready (log ++ [(i,.finalizeRevoke op)]) seen op n := by
  intro h
  exact h.fresh i (by simp)

theorem interrupted (log : ControlLog) (seen : Sync) (op : Op)
    (live : Active log r) (missing : op ∉ seen r) : ¬∃ n, Ready log seen op n := by
  rintro ⟨n,ok⟩
  exact missing (ok.projected r live)

-- A closed control prefix must contain and validate every referenced begin.
def Settled (log : ControlLog) :=
  ∀ i op, (i,Control.beginRevoke op) ∈ log → ∃ j, i < j ∧ (j,Control.finalizeRevoke op) ∈ log

theorem mustResume (openOp : (i,Control.beginRevoke op) ∈ log)
    (unfinished : ∀ j, (j,Control.finalizeRevoke op) ∉ log) : ¬Settled log := by
  intro done
  obtain ⟨j,_,mem⟩ := done i op openOp
  exact unfinished j mem

theorem frozenRosterFails :
    let op : Op := ⟨1,.runner 3,1⟩
    let start : ControlLog := [(0,.create 5),(1,.beginRevoke op)]
    let seen : Sync := fun r => if r = 5 then [op] else []
    Complete start seen op ∧ ¬Complete (start ++ [(2,.create 6)]) seen op := by
  intro op start seen
  constructor
  · rintro r ⟨i,h⟩
    simp [start] at h
    simp [seen,h.2]
  · intro done
    have := done 6 ⟨2, by simp⟩
    simp [seen] at this

-- An authentic full control history is distinct from the prefix against
-- which a finalization was prepared. An ordinal includes the whole frame.
def before (log : ControlLog) (n : Nat) : ControlLog :=
  log.filter fun x => x.1 < n

structure Finalized (log : ControlLog) (syncedAt : Nat → Sync) (op : Op) (n : Nat) : Prop where
  won : (n,Control.finalizeRevoke op) ∈ log
  checked : Ready (before log n) (syncedAt n) op n
  exclusive : ∀ repo, (n,Control.create repo) ∉ log

theorem ackCoverage (ok : Finalized log syncedAt op n) (active : (i,Control.create r) ∈ log)
    (registered : i ≤ n) : op ∈ syncedAt n r := by
  rcases Nat.lt_or_eq_of_le registered with prior | equal
  · exact noEarlyAck ok.checked ⟨i,by simp [before,active,prior]⟩
  · subst i
    exact False.elim (ok.exclusive r active)

theorem oneFinalize (a : Finalized log syncedAt op m) (b : Finalized log syncedAt op n) :
    m = n := by
  rcases Nat.lt_trichotomy m n with less | same | more
  · exact False.elim (b.checked.fresh m (by simp [before,a.won,less]))
  · exact same
  · exact False.elim (a.checked.fresh n (by simp [before,b.won,more]))

theorem prepareOnly (missing : (n,Control.finalizeRevoke op) ∉ log) :
    ¬ Finalized log syncedAt op n := fun h => missing h.won

theorem sameFrameRegistration (created : (n,Control.create repo) ∈ log) :
    ¬ Finalized log syncedAt op n := fun h => h.exclusive repo created

def Recovered (log : ControlLog) (syncedAt : Nat → Sync) :=
  ∀ i op, (i,Control.beginRevoke op) ∈ log → op.beginOrdinal = i ∧
    ∃ n, Finalized log syncedAt op n

theorem allSettled (ok : Recovered log syncedAt) : Settled log := by
  intro i op seen
  obtain ⟨rfl,n,finalized⟩ := ok _ _ seen
  exact ⟨n,finalized.checked.prior,finalized.won⟩

#print axioms newBeforeFinalize
#print axioms revalidate
#print axioms noEarlyAck
#print axioms covered
#print axioms exactOperation
#print axioms noSecondFinalize
#print axioms interrupted
#print axioms mustResume
#print axioms frozenRosterFails
#print axioms ackCoverage
#print axioms oneFinalize
#print axioms prepareOnly
#print axioms sameFrameRegistration
#print axioms allSettled
end Wvn.Revocation
