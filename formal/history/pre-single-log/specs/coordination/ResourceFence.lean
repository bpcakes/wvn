import AuthorityLog
/- §8. One shared resource. A restored projection may contain an old
   unexpired lease. Both the participant and the Write-Actor must compare
   the complete token against the live authority at the time of effect. -/
namespace Wvn.ResourceFence
open Rollback Coordination

structure Token where
  generation : Nat
  fence : Nat
  owner : Nat
  deriving DecidableEq

structure Reservation where
  token : Token
  expires : Nat
  deriving DecidableEq

-- The lease-local projection ignores the start, caller and drain.
-- LeaseDrain.renew supplies those checks and the signed storage bound.
def permitted (a : State) (r : Reservation) (who : Token) (now : Nat) :=
  Allowed a who.generation ∧ r.token = who ∧ now < r.expires

open Classical in
noncomputable def heartbeat (a : State) (r : Reservation) (who : Token) (now later : Nat) :=
  if permitted a r who now ∧ r.expires ≤ later then some {r with expires := later} else none

variable {a next : State} {r renewed : Reservation} {who : Token} {now later : Nat}

theorem checked (ok : heartbeat a r who now later = some renewed) :
    permitted a r who now ∧ r.expires ≤ later ∧ renewed.token = who ∧
    renewed.expires = later ∧ permitted a renewed who now := by
  unfold heartbeat at ok
  split at ok
  · rename_i h
    obtain ⟨⟨allowed,same,before⟩,longer⟩ := h
    cases Option.some.inj ok
    exact ⟨⟨allowed,same,before⟩,longer,same,rfl,allowed,same,Nat.lt_of_lt_of_le before longer⟩
  · contradiction

theorem rejected (denied : ¬permitted a r who now) :
    heartbeat a r who now later = none := by simp [heartbeat,denied]

theorem staleAfterInstall (old : Ledger) (issued : who.generation ≤ a.generation)
    (steps : Later (install a old) next) : ¬ permitted next r who now ∧
    heartbeat next r who now later = none := by
  have blocked : ¬permitted next r who now := fun ok => retired old issued steps ok.1
  exact ⟨blocked,rejected blocked⟩

theorem staleAfterBarrier (ops more : List AuthorityLog.Op)
    (issue : who.generation = (AuthorityLog.replay ops).authority.generation) :
    let a := (AuthorityLog.replay (ops ++ .barrier :: more)).authority
    ¬permitted a r who now ∧ heartbeat a r who now later = none := by
  have blocked : ¬permitted (AuthorityLog.replay (ops ++ .barrier :: more)).authority r who now :=
    fun ok => AuthorityLog.staleGeneration _ _ (issue ▸ ok.1)
  exact ⟨blocked,rejected blocked⟩

theorem halfOpen (elapsed : r.expires ≤ now) :
    heartbeat a r who now later = none :=
  rejected (fun ok => Nat.not_lt_of_ge elapsed ok.2.2)

theorem mismatch (changed : who.fence ≠ r.token.fence ∨ who.owner ≠ r.token.owner) :
    heartbeat a r who now later = none := by
  apply rejected
  rintro ⟨_,rfl,_⟩
  simp at changed

theorem exclusive {other : Token} (first : permitted a r who now)
    (second : permitted a r other now) : who = other :=
  first.2.1.symm.trans second.2.1

theorem numericalFenceAlone :
    let a := resume (install start first)
    let old := Token.mk 0 1 4
    let r := Reservation.mk old 20
    (renew ⟨r.token.fence,r.expires⟩ old.fence 10 30).expires = 30 ∧
      heartbeat a r old 10 30 = none ∧ ¬permitted a r old 10 := by
  have stale := staleAfterInstall (a := start) (r := ⟨⟨0,1,4⟩,20⟩)
    (who := ⟨0,1,4⟩) (now := 10) (later := 30) first (Nat.le_refl _) (.next .start (.activate _))
  exact ⟨rfl,stale.2,stale.1⟩

theorem liveExample :
    heartbeat start ⟨⟨0,1,4⟩,20⟩ ⟨0,1,4⟩ 10 30 = some ⟨⟨0,1,4⟩,30⟩ := by
  simp [heartbeat,permitted,Allowed,start]

#print axioms checked
#print axioms rejected
#print axioms staleAfterInstall
#print axioms staleAfterBarrier
#print axioms halfOpen
#print axioms mismatch
#print axioms exclusive
#print axioms numericalFenceAlone
#print axioms liveExample
end Wvn.ResourceFence
