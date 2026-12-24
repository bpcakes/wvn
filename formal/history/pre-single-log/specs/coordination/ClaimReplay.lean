import AuthorityLog
/- One Task, confirmed events only. An event ID cannot be submitted twice
   as a fresh acquisition. Replaying a historical answer never grants the
   right to affect a later Claim. The owner stands for the bound thread. -/
namespace Wvn.ClaimReplay
open Coordination AuthorityLog

abbrev Log := List AuthorityLog.Op
noncomputable def task (log : Log) := (replay log).authority.durable.task
def seen (log : Log) (id : Nat) := ∃ owner, Op.take owner id ∈ log

def active (log : Log) (c : Claim) (generation : Nat) :=
  Rollback.Allowed (replay log).authority generation ∧ (task log).current = some c

open Classical in
noncomputable def request (log : Log) (owner id generation : Nat) : Log :=
  if Rollback.Allowed (replay log).authority generation ∧ ¬seen log id ∧
      (task log).current = none then appendAt log log.length (.take owner id) else log

open Classical in
noncomputable def relinquish (log : Log) (c : Claim) (generation : Nat) : Log :=
  if active log c generation then appendAt log log.length (.release c) else log

variable {log : Log} {id owner generation : Nat} {c : Claim}

theorem seenForever (h : seen log id) (more : Log) : seen (log ++ more) id := by
  obtain ⟨thread,present⟩ := h
  exact ⟨thread,List.mem_append_left _ present⟩

theorem historical (h : seen log id) (more : Log) :
    request (log ++ more) owner id generation = log ++ more := by
  simp [request,seenForever h more]

theorem fresh (ok : Rollback.Allowed (replay log).authority generation)
    (new : ¬seen log id) (free : (task log).current = none) (a : Nat) :
    let t := request log a id generation
    let issued := Claim.mk a id ((task log).high+1) (task log).nextFence
    seen t id ∧ active t issued generation := by
  dsimp only
  rw [request,if_pos ⟨ok,new,free⟩]
  constructor
  · exact ⟨a,by simp [appendAt]⟩
  · unfold active task
    rw [appendFresh]
    unfold task at free
    exact ⟨ok,by simp [applyOp,Rollback.commit,take,free]⟩

theorem exactRelease (held : active log c generation) :
    (task (relinquish log c generation)).current = none ∧
    (task (relinquish log c generation)).high = (task log).high := by
  have item := held.2
  rw [relinquish,if_pos held]
  unfold task at item ⊢
  rw [appendFresh]
  simp [applyOp,Rollback.commit,release,item]

theorem staleRelease {new : Claim} (live : (task log).current = some new) (other : c ≠ new) :
    relinquish log c generation = log := by
  simp [relinquish,active,live,Ne.symm other]

theorem revokedToken (ops more : Log) :
    let later := ops ++ .barrier :: more
    let old := (replay ops).authority.generation
    request later owner id old = later ∧ relinquish later c old = later := by
  simp [request,relinquish,active,AuthorityLog.staleGeneration]

-- A checkpoint of just the active Claim and a high-water mark cannot
-- recognize a delayed acquisition request after a successful release.
theorem delayedRetry :
    let a := take Rollback.first.task 7 11 true
    let b := release a ⟨7,11,1,0⟩
    b.current = none ∧ (take b 7 11 true).current = some ⟨7,11,2,1⟩ ∧
    request [.take 7 11,.release ⟨7,11,1,0⟩] 7 11 0 =
      [.take 7 11,.release ⟨7,11,1,0⟩] := by
  have used : seen [.take 7 11] 11 := ⟨7,.head _⟩
  exact ⟨rfl,rfl,historical used [.release ⟨7,11,1,0⟩]⟩

-- A Format-1 reference uses the exact mapped event and generation.
abbrev ExternalId := Nat × Nat

structure Mapping where
  imported : ExternalId → Option Claim
  exported : Claim → Option ExternalId
  agrees : ∀ c i, exported c = some i → imported i = some c

theorem mapped (m : Mapping) {a b : Claim} {x : ExternalId}
    (l : m.exported a = some x) (r : m.exported b = some x) : a = b :=
  Option.some.inj ((m.agrees _ _ l).symm.trans (m.agrees _ _ r))

theorem retryAfterTransfer (m : Mapping) {x : ExternalId} {old new : Claim}
    (original : m.exported old = some x) (live : (task log).current = some new)
    (different : old ≠ new) :
    (m.imported x).map (fun c => relinquish log c generation) = some log := by
  rw [m.agrees _ _ original,Option.map_some,staleRelease live different]

#print axioms seenForever
#print axioms historical
#print axioms fresh
#print axioms exactRelease
#print axioms staleRelease
#print axioms revokedToken
#print axioms delayedRetry
#print axioms mapped
#print axioms retryAfterTransfer
end Wvn.ClaimReplay
