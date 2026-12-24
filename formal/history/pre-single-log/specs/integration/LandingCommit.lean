import Reservation
/- One Repository shard with singleton frames. See ShardedReplay for batches.
   §§3.3 and 8. Checked-prefix restriction. A durable L1 row stores the next
   ordinal of the journal prefix checked by Reservation.Allowed. Assume
   conditional creation, a complete stable prefix, local locks through
   the decision, and immutable request and evidence digests. Equality
   of prefixes follows from append-only extension, not length alone. -/
namespace Wvn.LandingCommit
open JournalProjection Reservation

def Decided (s : State) (id : Nat) :=
  id ∈ s.aborted ∨ ∃ c ∈ s.commits, c.id = id

structure Held (s : State) (q : Request) (c : Commit) : Prop where
  allowed : Allowed s q
  unused : ¬ Decided s c.id
  generation : c.authorityGeneration = q.generation
  time : c.decidedAt = q.d.ctx.now
  target : c.branch = (q.d.facts.repo,q.branch)
  revision : c.final = q.d.final
  history : c.revisions = [⟨q.d.facts.change,q.d.final,q.d.facts.base q.d.final,
    q.d.facts.tree q.d.final,true⟩]
  overrideId : c.policyOverride = q.exception.map (·.id)

def writeAt (log : List Entry) (position : Nat) (e : Entry) :=
  if position = log.length then log ++ [e] else log

variable {s : State} {q : Request} {c : Commit} {id : Nat}
variable {prior more : List Entry} {e : Entry}

theorem occupied (prior more : List Entry) (winner late : Entry) :
    writeAt (prior ++ winner :: more) prior.length late = prior ++ winner :: more := by
  simp [writeAt]

theorem wonAtCheckedPrefix
    (won : writeAt (prior ++ more) prior.length e ≠ prior ++ more) : more = [] := by
  cases more with
  | nil => rfl
  | cons h t => exact False.elim (won (occupied prior t h e))

theorem projected (s : State) (prior : List Entry) (e : Entry) :
    project s (writeAt prior prior.length e) = step (project s prior) e := by
  simp [writeAt,project,List.foldl_append]

-- Same-ID recognition must survive every intervening journal entry,
-- even when a later Landing has moved this Branch a second time.
theorem permanent (was : Decided s id) (more : List Entry) :
    Decided (project s more) id := by
  induction more generalizing s with
  | nil => exact was
  | cons e rest ih =>
    apply ih (s := step s e)
    cases e <;> try exact was
    · rcases was with aborted | ⟨prior,hit,rfl⟩
      · exact .inl aborted
      · exact .inr ⟨prior,.tail _ hit,rfl⟩
    · exact was.imp_left (List.mem_cons_of_mem _)
    · simp only [step]
      split <;> exact was

theorem noSecondDecision {later : Commit} (same : later.id = c.id) (more : List Entry) :
    ¬ Held (project (step s (.commitLanding c)) more) q later := by
  intro held
  apply held.unused
  exact permanent (.inr ⟨c,.head _,same.symm⟩) more

theorem afterAbort (more : List Entry) :
    ¬ Held (project (step s (.abortLanding c.id)) more) q c :=
  fun held => held.unused (permanent (.inl (.head _)) more)

theorem winningLanding (reserved : Held (project s prior) q c)
    (won : writeAt (prior ++ more) prior.length (.commitLanding c) ≠ prior ++ more) :
    let before := project s (prior ++ more)
    let after := project s (writeAt (prior ++ more) prior.length (.commitLanding c))
    Allowed before q ∧ c.authorityGeneration = before.generation ∧
    c.decidedAt ≤ before.ceiling ∧ after.tips (q.d.facts.repo,q.branch) = some q.d.final ∧
    c ∈ after.commits ∧ Decided after c.id ∧
    (∀ k ∈ c.delta, after.packs k) ∧
    (∀ b, c.affected b → after.scopes q.d.facts.repo b = before.scopes q.d.facts.repo b + 1) := by
  obtain rfl := wonAtCheckedPrefix won
  simp only [List.append_nil,projected]
  refine ⟨reserved.allowed,reserved.generation.trans reserved.allowed.generation,
    reserved.time ▸ reserved.allowed.ceiling,?_,.head _,.inr ⟨c,.head _,rfl⟩,
    fun k hit => .inr hit,?_⟩
  · rw [← reserved.target]
    simp [step,reserved.revision]
  · intro b affected
    simp [step,reserved.target,Taint.revert,affected]

-- The L1 observation cannot be reused blindly after its chosen slot
-- loses a race. Even an unbounded suffix cannot erase a revocation.
theorem revokedForever (s : State) (repo signer : Nat) (more : List Entry) :
    (project (step s (.revokeSigner repo signer)) more).revoked repo signer := by
  suffices keep : ∀ t : State, t.revoked repo signer → (project t more).revoked repo signer from
    keep _ (.inr ⟨rfl,rfl⟩)
  induction more with
  | nil => exact fun _ h => h
  | cons e rest ih =>
    intro t h
    apply ih (step t e)
    cases e <;> try exact h
    · simp only [step]
      split <;> exact h
    · exact .inl h

theorem staleSigner (s : State) (more : List Entry) {signer : Nat}
    (trusted : ¬ q.d.ctx.taintedSigner q.d.facts.repo signer) :
    ¬ Allowed (project (step s (.revokeSigner q.d.facts.repo signer)) more) q := by
  intro ok
  apply trusted
  rw [ok.signer]
  exact revokedForever _ _ _ _

def exampleCommit : Commit where
  id := 9
  authorityGeneration := 0
  decidedAt := 100
  branch := (1,7)
  final := 1
  revisions := [⟨1,1,0,1,true⟩]
  delta := [(1,5)]
  affected := fun _ => False
  policyOverride := none

theorem exampleHeld : Held sampleState sample exampleCommit := by
  refine ⟨admitted,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp [Decided,sampleState]

theorem lateChoiceFails :
    let revoke := Entry.revokeSigner 1 12
    let win := Entry.commitLanding exampleCommit
    Held sampleState sample exampleCommit ∧
    writeAt [revoke] 0 win = [revoke] ∧ writeAt [revoke] 1 win = [revoke,win] ∧
    ¬ Allowed (project sampleState [revoke]) sample := by
  exact ⟨exampleHeld,rfl,rfl,staleSigner sampleState [] (q := sample) (signer := 12) id⟩

#print axioms occupied
#print axioms wonAtCheckedPrefix
#print axioms projected
#print axioms permanent
#print axioms noSecondDecision
#print axioms afterAbort
#print axioms winningLanding
#print axioms revokedForever
#print axioms staleSigner
#print axioms exampleHeld
#print axioms lateChoiceFails
end Wvn.LandingCommit
