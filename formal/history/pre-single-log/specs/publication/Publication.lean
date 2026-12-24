/-
§3.1, §3.3. A serialized Write-Actor decision is scoped by Repository,
Actor and idempotency key. Request hashes and response byte strings are
opaque IDs. This is the strict expected-heads path. A stale offline
edit may later be handled by the separate divergence/rebase transition.
-/
namespace Wvn.Publication

structure Key where
  repo : Nat
  actor : Nat
  name : Nat
  deriving DecidableEq

structure Request where
  key : Key
  hash : Nat
  reply : Nat
  change : Nat
  expected : Nat → Prop
  revision : Nat
  session : Nat

structure DB where
  records : Key → Option (Nat × Nat)
  heads : Nat → Nat → Nat → Prop
  sessions : Nat → Prop
  log : List (Key × Nat)
  epoch : Nat

inductive Result where
  | denied | conflict | expired | stale | incomplete
  | accepted (bytes : Nat)
  deriving DecidableEq

structure Input where
  req : Request
  authorized : Prop
  inTime : Prop
  validDelta : Prop

def insert (s : DB) (q : Request) : DB where
  records k := if k = q.key then some (q.hash, q.reply) else s.records k
  heads repo change := if repo = q.key.repo ∧ change = q.change
                       then fun r => r = q.revision else s.heads repo change
  sessions id := s.sessions id ∧ id ≠ q.session
  log := (q.key, q.revision) :: s.log
  epoch := s.epoch + 1

open Classical in
noncomputable def decide (s : DB) (x : Input) : DB × Result :=
  let q := x.req
  if ¬x.authorized then (s, .denied) else
  match s.records q.key with
  | some (digest, bytes) =>
      if digest = q.hash then (s, .accepted bytes) else (s, .conflict)
  | none =>
      if ¬(s.sessions q.session ∧ x.inTime) then (s, .expired)
      else if s.heads q.key.repo q.change ≠ q.expected then (s, .stale)
      else if ¬x.validDelta then (s, .incomplete)
      else (insert s q, .accepted q.reply)

variable {s : DB} {x : Input} {k : Key} {d r : Nat}

theorem retryFirst (auth : x.authorized) (prior : s.records x.req.key = some (d,r)) :
    decide s x = (s, if d = x.req.hash then .accepted r else .conflict) := by
  by_cases same : d = x.req.hash <;> simp [decide, auth, prior, same]

theorem fresh (auth : x.authorized) (absent : s.records x.req.key = none)
    (openNow : s.sessions x.req.session) (valid : x.inTime)
    (heads : s.heads x.req.key.repo x.req.change = x.req.expected)
    (complete : x.validDelta) :
    decide s x = (insert s x.req, .accepted x.req.reply) := by
  simp [decide, auth, absent, openNow, valid, heads, complete]

theorem mutation (changed : (decide s x).1 ≠ s) :
    x.authorized ∧ s.records x.req.key = none ∧ (s.sessions x.req.session ∧ x.inTime) ∧
    s.heads x.req.key.repo x.req.change = x.req.expected ∧ x.validDelta ∧
    decide s x = (insert s x.req, .accepted x.req.reply) := by
  unfold decide at changed
  dsimp only at changed
  split at changed
  · exact False.elim (changed rfl)
  next authorized =>
    split at changed
    · split at changed <;> exact False.elim (changed rfl)
    next absent =>
      split at changed
      · exact False.elim (changed rfl)
      next session =>
        split at changed
        · exact False.elim (changed rfl)
        next heads =>
          split at changed
          · exact False.elim (changed rfl)
          next complete =>
            have ok := Classical.byContradiction session
            have same := Classical.byContradiction heads
            have auth := Classical.byContradiction authorized
            have done := Classical.byContradiction complete
            exact ⟨auth, absent, ok, same, done, fresh auth absent ok.1 ok.2 same done⟩

theorem atomic (changed : (decide s x).1 ≠ s) :
    let t := (decide s x).1
    t.records x.req.key = some (x.req.hash, x.req.reply) ∧
    t.log = (x.req.key, x.req.revision) :: s.log ∧ t.epoch = s.epoch + 1 ∧
    (∀ i, t.heads x.req.key.repo x.req.change i ↔ i = x.req.revision) ∧
    ¬ t.sessions x.req.session := by
  have eq := (mutation changed).2.2.2.2.2
  simp [eq, insert]

theorem stable (x : Input) (row : s.records k = some (d,r)) :
    (decide s x).1.records k = some (d,r) := by
  by_cases same : (decide s x).1 = s
  · rw [same, row]
  obtain ⟨_, absent, _, _, _, eq⟩ := mutation same
  have other : k ≠ x.req.key := by
    intro sameKey
    rw [sameKey, absent] at row
    contradiction
  simp [eq, insert, other, row]

-- The working copy is private. A crash before durability discards it.
-- Post-commit retry reads only the durable result. There is no reply
-- transition from a tentative state in the companion TLC model.
noncomputable def fold (s : DB) : List Input → DB
  | [] => s
  | a :: xs => fold (decide s a).1 xs

theorem serial (s : DB) (a b : List Input) :
    fold s (a ++ b) = fold (fold s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem forever (row : s.records k = some (d,r)) (xs : List Input) :
    (fold s xs).records k = some (d,r) := by
  induction xs generalizing s with
  | nil => exact row
  | cons a _ ih => exact ih (stable a row)

theorem atMostOnce (write : (decide s x).1 ≠ s) (later : List Input)
    {retry : Input} (same : retry.req.key = x.req.key) (auth : retry.authorized) :
    let after := fold (decide s x).1 later
    decide after retry =
      (after, if x.req.hash = retry.req.hash then .accepted x.req.reply else .conflict) := by
  apply retryFirst auth
  rw [same]
  exact forever (atomic write).1 later

#print axioms retryFirst
#print axioms fresh
#print axioms stable
#print axioms forever
#print axioms mutation
#print axioms atomic
#print axioms serial
#print axioms atMostOnce
end Wvn.Publication
