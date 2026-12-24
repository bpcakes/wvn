import Service
import Authority
/- §§3.1, 4.2. The daemon and trusted host supervisor share verified
   immutable content, never a caller's permission. Logical paths here
   are resolved against one immutable Revision. Only the logical result
   is observable. Physical offsets, neighboring IDs and gaps are absent.
   Authorization at handoff requires a current decision or refusal. -/
namespace Wvn.ReadPath
open Authority
variable {B P : Type}

abbrev Cache (B : Type) := Nat → Option B

def Verified (source : Nat → B) (cache : Cache B) :=
  ∀ m bytes, cache m = some bytes → bytes = source m

def insertEntry (cache : Cache B) (m : Nat) (bytes : B) : Cache B :=
  fun i => if i = m then some bytes else cache i

inductive Fill (source : Nat → B) : Cache B → Prop where
  | start : Fill source (fun _ => none)
  | fetch {cache : Cache B} (before : Fill source cache)
      (m : Nat) (bytes : B) (verified : bytes = source m) :
      Fill source (insertEntry cache m bytes)
  | evict {cache : Cache B} (before : Fill source cache) (m : Nat) :
      Fill source (fun i => if i = m then none else cache i)

variable {src : Nat → B} {cache other : Cache B}

theorem cacheValid (run : Fill src cache) : Verified src cache := by
  induction run with
  | start => simp [Verified]
  | fetch _ m value verified ih =>
    intro i bytes found
    by_cases same : i = m
    · subst i
      have eq : value = bytes := by simpa [insertEntry] using found
      exact eq.symm.trans verified
    · exact ih i bytes (by simpa [insertEntry,same] using found)
  | evict _ m ih =>
    intro i bytes found
    by_cases same : i = m
    · simp [same] at found
    · exact ih i bytes (by simpa [same] using found)

structure Request where
  grant : Grant
  actor : Nat
  verb : Nat
  requested : Place → Prop
  stream : Nat
  release : Nat
  ordered : stream ≤ release

def permitted (q : Request) (p : Place) :=
  q.requested p ∧ May q.grant q.stream q.actor q.verb p ∧
  May q.grant q.release q.actor q.verb p

-- Resolve from the authorized logical namespace, including the Repository.
-- The local content cache is consulted only for its immutable payload.
open Classical in
noncomputable def answer (db : DB Nat) (cache : Cache B) (q : Request) (p : Place) :=
  if permitted q p then (db p).bind cache else none

variable {db alt : DB Nat} {q : Request} {p : Place} {bytes : B}

theorem release (run : Fill src cache) (h : answer db cache q p = some bytes) :
    permitted q p ∧ ∃ m, db p = some m ∧ bytes = src m := by
  by_cases allowed : permitted q p
  · rcases found : db p with _ | m
    · simp [answer,allowed,found] at h
    · exact ⟨allowed,m,rfl,cacheValid run m bytes (by simpa [answer,allowed,found] using h)⟩
  · simp [answer,allowed] at h

theorem afterRevocation (db : DB Nat) (cache : Cache B)
    (revoked : ¬ q.grant.valid q.release ∨ q.grant.expires ≤ q.release ∨
      q.actor ≠ q.grant.actor ∨ q.grant.deny p.path ∨ p.repo ≠ q.grant.repo) :
    answer db cache q p = none := by
  have denied : ¬ permitted q p := by
    rintro ⟨_,_,valid,before,actor,repo,_,_,deny⟩
    rcases revoked with a | b | c | d | e
    · exact a valid
    · exact Nat.not_lt_of_ge b before
    · exact c actor
    · exact deny d
    · exact e repo
  simp [answer,denied]

def Complete (db : DB Nat) (cache : Cache B) (q : Request) :=
  ∀ p m, permitted q p → db p = some m → cache m ≠ none

theorem completeAnswer (run : Fill src cache) (warm : Complete db cache q) (allowed : permitted q p)
    {m : Nat} (entry : db p = some m) : answer db cache q p = some (src m) := by
  cases h : cache m with
  | none => exact False.elim (warm p m allowed entry h)
  | some value =>
    have eq := cacheValid run m value h
    simp [answer,allowed,entry,h,eq]

-- Different neighbors, physical Pack groupings, cache histories and
-- other subscribers cannot alter the returned logical result on a hit.
theorem independent (first : Fill src cache) (second : Fill src other)
    (warm : Complete db cache q) (also : Complete alt other q)
    (same : ∀ p, permitted q p → db p = alt p) :
    answer db cache q = answer alt other q := by
  funext p
  by_cases allowed : permitted q p
  · have eq := same p allowed
    cases found : db p with
    | none => simp [answer,allowed,← eq,found]
    | some m =>
      exact (completeAnswer first warm allowed found).trans
        (completeAnswer second also allowed (eq.symm.trans found)).symm
  · simp [answer,allowed]

-- A resolved member of the selected Branch must also have a durable
-- non-deleting Pack, even when the answer is served from cache.
theorem backed {edge : Nat → Nat → Prop} {inside : P → Nat → Prop}
    {tree : Nat → Nat} {s : Service.State P} {branch rev : Nat}
    (history : Service.History edge inside tree s)
    (selected : s.tips q.grant.repo branch = some rev)
    (resolved : ∀ p m, p.repo = q.grant.repo → db p = some m → Graph.Reach edge (tree rev) m)
    (run : Fill src cache) (h : answer db cache q p = some bytes) :
    ∃ m, db p = some m ∧ bytes = src m ∧ Store.ReadableAt inside s.world m := by
  obtain ⟨rights,m,found,value⟩ := release run h
  have repo := rights.2.2.2.2.2.1
  exact ⟨m,found,value,Service.branchReadable history selected m (resolved _ _ repo found)⟩

#print axioms cacheValid
#print axioms release
#print axioms afterRevocation
#print axioms completeAnswer
#print axioms independent
#print axioms backed
end Wvn.ReadPath
