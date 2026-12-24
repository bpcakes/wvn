import Rollback
import Taint
/- One Repository shard, singleton frames. revoke represents SyncControl.
   Ordinal projection of the external authority, §§3.1, 3.3 and 8.
   Conditional immutable slots are shared by all event kinds. A proposal
   has the next ordinal of a complete prefix, never a caller-selected
   alternative location. A writer that loses a race must replay the prefix
   and revalidate its authority, including on retries. -/
namespace Wvn.AuthorityLog
open Coordination Rollback

inductive Op where
  | issue (request : Nat)
  | take (owner event : Nat)
  | release (claim : Claim)
  | retract (repo : Nat) (affected : Nat → Prop)
  | revoke (repo signer : Nat)
  | barrier

structure State where
  authority : Rollback.State
  scopes : Taint.Generation
  revoked : Nat → Nat → Prop

def empty : State := ⟨Rollback.start,fun _ _ => 0,fun _ _ => False⟩

noncomputable def applyOp (s : State) : Op → State
  | .issue k => {s with authority := allocate s.authority k}
  | .take a e => {s with authority := commit s.authority {s.authority.durable with task := take s.authority.durable.task a e true}}
  | .release c => {s with authority := commit s.authority {s.authority.durable with task := release s.authority.durable.task c}}
  | .retract a affected => {s with scopes := Taint.revert s.scopes a affected}
  | .revoke a k => {s with revoked := fun repo key => s.revoked repo key ∨ (repo = a ∧ key = k)}
  | .barrier => {s with authority := resume (install s.authority first)}

noncomputable def replay (events : List Op) := events.foldl applyOp empty

-- Conditional insert. The append location is independent of request key.
def appendAt (log : List Op) (ordinal : Nat) (op : Op) :=
  if ordinal = log.length then log ++ [op] else log

theorem appendFresh (log : List Op) (op : Op) :
    replay (appendAt log log.length op) = applyOp (replay log) op := by
  simp [appendAt,replay,List.foldl_append]

theorem lateNoEffect (log after : List Op) (winner stale : Op) :
    appendAt (log ++ winner :: after) log.length stale = log ++ winner :: after := by
  simp [appendAt]

theorem resumeExact (log : List Op) :
    let before := replay log
    let later := replay (appendAt log log.length .barrier)
    later.authority.generation = before.authority.generation+1 ∧
    later.authority.projection = before.authority.durable ∧
    later.scopes = before.scopes ∧ later.revoked = before.revoked := by
  rw [appendFresh]
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Extends (a b : State) : Prop where
  onward : ∀ t, Later t a.authority → Later t b.authority
  online : b.authority.online
  generations : ∀ r d, a.scopes r d ≤ b.scopes r d
  signers : ∀ r k, a.revoked r k → b.revoked r k

theorem one (s : State) (op : Op) (live : s.authority.online) :
    Extends s (applyOp s op) := by
  have ok : Allowed s.authority s.authority.generation := ⟨live,rfl⟩
  cases op with
  | issue k => exact ⟨fun _ h => .next h (.number _ k ok),live,fun _ _ => Nat.le_refl _,fun _ _ => id⟩
  | take a e => exact ⟨fun _ h => .next h (.acquire _ a e ok),live,fun _ _ => Nat.le_refl _,fun _ _ => id⟩
  | release c => exact ⟨fun _ h => .next h (.giveUp _ c ok),live,fun _ _ => Nat.le_refl _,fun _ _ => id⟩
  | barrier => exact ⟨fun _ h => .next (.next h (.restore _ first)) (.activate _),
                       True.intro,fun _ _ => Nat.le_refl _,fun _ _ => id⟩
  | retract r affected => exact ⟨fun _ => id,live,Taint.monotone _ r affected,fun _ _ => id⟩
  | revoke _ _ => exact ⟨fun _ => id,live,fun _ _ => Nat.le_refl _,fun _ _ => Or.inl⟩

theorem extendsFold (s : State) (live : s.authority.online) (ops : List Op) :
    Extends s (ops.foldl applyOp s) := by
  induction ops generalizing s with
  | nil => exact ⟨fun _ => id,live,fun _ _ => Nat.le_refl _,fun _ _ => id⟩
  | cons a xs ih =>
    have step := one s a live
    have tail := ih _ step.online
    exact ⟨fun _ h => tail.onward _ (step.onward _ h),tail.online,
      fun r d => Nat.le_trans (step.generations r d) (tail.generations r d),
      fun r k h => tail.signers r k (step.signers r k h)⟩

theorem invariant (ops : List Op) :
    (replay ops).authority.online ∧ Sound (replay ops).authority := by
  have h := extendsFold empty True.intro ops
  exact ⟨h.online,Rollback.always (h.onward _ .start)⟩

theorem suffix (ops more : List Op) : Extends (replay ops) (replay (ops ++ more)) := by
  simpa only [replay,List.foldl_append] using extendsFold (replay ops) (invariant ops).1 more

theorem stableMapping (ops later : List Op) (k : Nat) :
    let assigned := (issue (replay ops).authority.durable.allocator k).2
    let active := (replay (ops ++ (.issue k) :: later)).authority
    issue active.projection.allocator k = (active.durable.allocator,assigned) ∧
    ∀ other, active.projection.allocator.assigned other = some assigned → other = k := by
  have initial := allocated (replay ops).authority k
  have post := suffix (ops ++ [.issue k]) later
  have ok := invariant ((ops ++ [.issue k]) ++ later)
  have link : (replay (ops ++ [.issue k])).authority = allocate (replay ops).authority k := by
    simp [replay,List.foldl_append,applyOp]
  rw [← link] at initial
  simpa only [List.append_assoc,List.singleton_append] using
    Rollback.replay initial (post.onward _ .start) ok.2 ok.1

theorem staleGeneration (ops more : List Op) :
    ¬ Allowed (replay (ops ++ .barrier :: more)).authority (replay ops).authority.generation := by
  have inc := (increases ((suffix (ops ++ [.barrier]) more).onward _ .start)).1
  have entry : (replay (ops ++ [.barrier])).authority.generation =
      (replay ops).authority.generation+1 := by
    simp [replay,List.foldl_append,applyOp,install,resume]
  rw [entry,List.append_assoc,List.singleton_append] at inc
  exact fun h => Nat.ne_of_lt inc h.2

-- Replay the independent ledgers into the decision's scope and signer
-- fields. Every later prefix, including a barrier, preserves a revocation.
def current (s : State) (ctx : Evidence.Context) :=
  {ctx with taintGen := s.scopes, taintedSigner := s.revoked}

theorem noOldReceipt (ops more : List Op) {c : Evidence.Check} {w : Evidence.Binding}
    {r : Evidence.Receipt} {affected : Nat → Prop} (ctx : Evidence.Context)
    (bound : r.binding = some w) (hit : affected w.scope)
    (issued : w.taintGen ≤ (replay ops).scopes w.repo w.scope) :
    ¬ Evidence.Accepts (current (replay (ops ++ (.retract w.repo affected) :: more)) ctx) c r := by
  apply Taint.blocksOld bound hit issued
  have later := (suffix (ops ++ [.retract w.repo affected]) more).generations
  rw [List.append_assoc,List.singleton_append] at later
  have eq : (replay (ops ++ [.retract w.repo affected])).scopes =
      Taint.revert (replay ops).scopes w.repo affected := by simp [replay,List.foldl_append,applyOp]
  rw [eq] at later
  exact later

theorem noOldSigner (ops more : List Op) (c : Evidence.Check) (r : Evidence.Receipt)
    (ctx : Evidence.Context) :
    ¬ Evidence.Accepts (current (replay (ops ++ (.revoke ctx.repo r.signer) :: more)) ctx) c r := by
  apply Evidence.taintBlocks
  have later := (suffix (ops ++ [.revoke ctx.repo r.signer]) more).signers
  rw [List.append_assoc,List.singleton_append] at later
  exact later ctx.repo r.signer (by simp [replay,List.foldl_append,applyOp])

#print axioms appendFresh
#print axioms lateNoEffect
#print axioms resumeExact
#print axioms one
#print axioms extendsFold
#print axioms invariant
#print axioms suffix
#print axioms stableMapping
#print axioms staleGeneration
#print axioms noOldReceipt
#print axioms noOldSigner
end Wvn.AuthorityLog
