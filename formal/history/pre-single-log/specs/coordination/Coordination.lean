/-
§8. One projection per Task, per Resource lease name or per Sequence
allocator. The transition at the authority is serialized. Effects outside
that authority require a participant that enforces the same fencing token.
-/
namespace Wvn.Coordination

structure Claim where
  owner : Nat
  event : Nat
  generation : Nat
  fence : Nat
  deriving DecidableEq

structure Task where
  current : Option Claim
  high : Nat
  nextFence : Nat

def take (t : Task) (owner event : Nat) (online : Bool) : Task :=
  if online && t.current.isNone then
    ⟨some ⟨owner, event, t.high+1, t.nextFence⟩, t.high+1, t.nextFence+1⟩
  else t

def release (t : Task) (c : Claim) : Task :=
  if t.current = some c then {t with current := none} else t

theorem provisional (t : Task) (a e : Nat) : take t a e false = t := rfl

theorem exclusive {t : Task} {c : Claim} (live : t.current = some c) (a e : Nat) :
    take t a e true = t := by simp [take, live]

theorem staleRelease {t : Task} {new old : Claim}
    (live : t.current = some new) (mismatch : old ≠ new) : release t old = t := by
  simp [release, live, Ne.symm mismatch]

theorem sameOwner {t : Task} {c : Claim} (live : t.current = some c)
    (bound : c.generation ≤ t.high) (event : Nat) :
    let next := take (release t c) c.owner event true
    next.current = some ⟨c.owner,event,t.high+1,t.nextFence⟩ ∧ release next c = next := by
  have neq : c.generation ≠ t.high+1 := by omega
  have diff : c ≠ (⟨c.owner,event,t.high+1,t.nextFence⟩ : Claim) :=
    fun h => neq (congrArg Claim.generation h)
  have again : (take (release t c) c.owner event true).current =
      some ⟨c.owner,event,t.high+1,t.nextFence⟩ := by simp [take, release, live]
  exact ⟨again, staleRelease again diff⟩

-- A Format-1 projection preserves exact identity, including through a
-- round-trip. No owner-only release is interpreted as an exact release.
theorem roundTrip {X : Type} (out : Claim → X) (back : X → Claim)
    (preserves : ∀ c, back (out c) = c) {old new : Claim} (different : old ≠ new) :
    out old ≠ out new := by
  intro same
  exact different ((preserves old).symm.trans ((congrArg back same).trans (preserves new)))

structure Lease where
  token : Nat
  expires : Nat
  deriving DecidableEq

def renew (l : Lease) (token now later : Nat) :=
  if token = l.token ∧ now < l.expires ∧ l.expires ≤ later then {l with expires := later}
  else l

theorem expiry (l : Lease) {token now later : Nat} (late : l.expires ≤ now) :
    renew l token now later = l := by simp [renew, Nat.not_lt_of_ge late]

theorem noStaleHeartbeat (l : Lease) {token now later : Nat} (old : token < l.token) :
    renew l token now later = l := by simp [renew, Nat.ne_of_lt old]

-- High-water data and the request ledger must outlive a rollback.
-- A serial operation returns the old result on retry and allocates once.
structure Counter where
  high : Nat
  assigned : Nat → Option Nat

def issue (s : Counter) (key : Nat) : Counter × Nat :=
  match s.assigned key with
  | some n => (s,n)
  | none => (⟨s.high+1, fun k => if k = key then some (s.high+1) else s.assigned k⟩, s.high+1)

def Good (s : Counter) :=
  (∀ k n, s.assigned k = some n → n ≤ s.high) ∧
  ∀ a b n, s.assigned a = some n → s.assigned b = some n → a = b

theorem safeIssue {s : Counter} (ok : Good s) (key : Nat) : Good (issue s key).1 := by
  unfold issue
  split
  · exact ok
  · constructor
    · intro k n hit
      by_cases same : k = key
      · simp [same] at hit
        exact Nat.le_of_eq hit.symm
      · simp [same] at hit
        exact Nat.le_trans (ok.1 k n hit) (Nat.le_succ _)
    · intro a b n ha hb
      by_cases x : a = key <;> by_cases y : b = key
      · exact x.trans y.symm
      · simp [x] at ha
        simp [y] at hb
        have prior := ok.1 _ _ hb
        omega
      · simp [x] at ha
        simp [y] at hb
        have prior := ok.1 _ _ ha
        omega
      · simp [x] at ha
        simp [y] at hb
        exact ok.2 a b n ha hb

theorem stable {s : Counter} {k n : Nat} (earlier : s.assigned k = some n) (key : Nat) :
    (issue s key).1.assigned k = some n := by
  unfold issue
  split
  · exact earlier
  next fresh =>
    have diff : k ≠ key := fun eq => by rw [eq, fresh] at earlier; contradiction
    simp [diff, earlier]

theorem retry {s : Counter} {k n : Nat} (earlier : s.assigned k = some n) (later : List Nat) :
    let t := later.foldl (fun c x => (issue c x).1) s
    issue t k = (t,n) := by
  induction later generalizing s with
  | nil => simp [issue, earlier]
  | cons a _ ih => exact ih (stable earlier a)

def initial : Counter := ⟨0,fun _ => none⟩

-- Two distinct keys receive the same number if the first acknowledged
-- assignment disappears when an old database is installed.
theorem rollbackReissues :
    (issue initial 0).2 = (issue initial 1).2 ∧
    (issue initial 0).2 ≠ (issue (issue initial 0).1 1).2 := by decide

#print axioms provisional
#print axioms exclusive
#print axioms staleRelease
#print axioms sameOwner
#print axioms roundTrip
#print axioms expiry
#print axioms noStaleHeartbeat
#print axioms safeIssue
#print axioms stable
#print axioms retry
#print axioms rollbackReissues
end Wvn.Coordination
