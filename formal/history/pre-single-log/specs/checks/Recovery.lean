import Revocation
import JournalProjection
/- §§6.4 and 7.2. The origin ledger is local to the authenticated runner.
   A deployment can require additional external reconciliation after cleanup.
   Only non-overlap of runner attempts is addressed here. -/
namespace Wvn.Recovery
open JobBinding JournalProjection

noncomputable def predispatch (s : State) (q : Request) (ordinal : Nat) : State :=
  if duplicateAllowed q then s else step s (.dispatchJob q ordinal)

def Uncertain (s : State) (q : Request) := s.pending (key q) = some q

theorem omitted (safe : duplicateAllowed q = true) (s : State) (n : Nat) :
    predispatch s q n = s := by simp [predispatch,safe]

theorem retained (required : duplicateAllowed q = false) (s : State) (n g high : Nat) :
    Uncertain (step (predispatch s q n) (.barrier g high)) q := by
  simp [Uncertain,predispatch,required,step]

theorem settlement (s : State) (q : Request) (n : Nat) (pins : ReceiptPacks)
    (openJob : Uncertain s q) (later : s.issuedAt (key q) < n) :
    ¬Uncertain (step s (.settleJob (origin q) n pins)) q := by
  have same : originKey (origin q) = key q := rfl
  unfold Uncertain at *
  simp [step,matchesOrigin,same,openJob,later]

theorem foreignSettlement (s : State) (q : Request) (o : Origin)
    (n : Nat) (pins : ReceiptPacks) (different : origin q ≠ o)
    (openJob : Uncertain s q) : Uncertain (step s (.settleJob o n pins)) q := by
  unfold Uncertain at *
  by_cases same : key q = originKey o
  · simp [step,matchesOrigin,←same,openJob,different]
  · simp [step,same,openJob]

theorem staleSettlement (s : State) (q other : Request) (n : Nat) (pins : ReceiptPacks)
    (stale : q.authorityGeneration ≠ other.authorityGeneration ∨
      q.runner ≠ other.runner ∨ q.signer ≠ other.signer ∨
      q.requestHash ≠ other.requestHash ∨ q.kind ≠ other.kind)
    (openJob : Uncertain s q) : Uncertain (step s (.settleJob (origin other) n pins)) q := by
  apply foreignSettlement s q _ n pins _ openJob
  intro same
  obtain ⟨_,kind,_,_,runner,signer,request,generation⟩ := (originExact q other).mp same
  simp [generation,kind,request,runner,signer] at stale

-- A cut can fall on either side of the dispatch or settlement.
theorem afterCut (s : State) (q : Request) (n j cursor : Nat) (pins : ReceiptPacks)
    (required : duplicateAllowed q = false) :
    let log := [Entry.dispatchJob q n,.settleJob (origin q) j pins]
    Uncertain (project (project s (log.take cursor)) (log.drop cursor)) q ↔ j ≤ n := by
  dsimp only
  rw [cut]
  by_cases early : j ≤ n
  · exact iff_of_true (settleEarly _ _ _ _ _ early) early
  · have retainedOrigin : Uncertain (predispatch s q n) q := by
      simp [Uncertain,predispatch,required,step]
    simp only [predispatch,required,Bool.false_eq_true,if_false] at retainedOrigin
    exact iff_of_false (settlement _ _ _ _ retainedOrigin
      (by simpa [step] using Nat.lt_of_not_ge early)) early

-- Control is an authenticated ordinal history. syncedAt n reports
-- durable Repository projections when control frame n won. A Runner
-- identity and the signer's enrolled key need not be the same ID.
structure History where
  control : Revocation.ControlLog
  syncedAt : Nat → Revocation.Sync
  confirmed : Nat → Nat × Nat → Prop

structure Fence (q : Request) (h : History) where
  revoke : Revocation.Op
  stop : Revocation.Op
  atRevoke : Nat
  atStop : Nat
  created : Nat
  signer : revoke.subject = .signer q.signer
  runner : stop.subject = .runner q.runner
  distinct : revoke.id ≠ stop.id
  active : (created,Revocation.Control.create q.binding.repo) ∈ h.control
  prior : created ≤ atRevoke ∧ created ≤ atStop
  revoked : Revocation.Finalized h.control h.syncedAt revoke atRevoke
  fenced : Revocation.Finalized h.control h.syncedAt stop atStop
  terminated : h.confirmed q.runner q.key

theorem bothSynced (f : Fence q h) :
    f.revoke ∈ h.syncedAt f.atRevoke q.binding.repo ∧
    f.stop ∈ h.syncedAt f.atStop q.binding.repo ∧
    (f.atRevoke,Revocation.Control.finalizeRevoke f.revoke) ∈ h.control ∧
    (f.atStop,Revocation.Control.finalizeRevoke f.stop) ∈ h.control ∧
    h.confirmed q.runner q.key :=
  ⟨Revocation.ackCoverage f.revoked f.active f.prior.1,
   Revocation.ackCoverage f.fenced f.active f.prior.2,
   f.revoked.won,f.fenced.won,f.terminated⟩

theorem exactFence (f : Fence q h) :
    f.revoke.subject = .signer q.signer ∧ f.stop.subject = .runner q.runner ∧
    f.revoke.id ≠ f.stop.id :=
  ⟨f.signer,f.runner,f.distinct⟩

inductive Local where
  | absent | running | exited | clean | never | stopped
  deriving DecidableEq

def receiveLease : Local → Local
  | .absent => .running
  | x => x

def SafeRetry (history : History) (q : Request) (state : Local) (signed : Request → Local → Prop) :=
  duplicateAllowed q = true ∨
    (state = .never ∧ signed q .never) ∨ (state = .clean ∧ signed q .clean) ∨
      (state = .stopped ∧ Nonempty (Fence q history))

theorem exclusion (ok : SafeRetry history q state signed) (required : duplicateAllowed q = false) :
    state ≠ .running ∧ receiveLease state ≠ .running := by
  rcases ok with yes | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · rw [required] at yes
    contradiction
  all_goals simp [receiveLease]

theorem noExitOnly (required : duplicateAllowed q = false) :
    ¬SafeRetry history q .exited signed := by simp [SafeRetry,required]

theorem terminalNever (n : Nat) :
    (List.replicate n ()).foldl (fun x _ => receiveLease x) Local.never = .never := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,receiveLease] using ih

#print axioms omitted
#print axioms retained
#print axioms settlement
#print axioms foreignSettlement
#print axioms staleSettlement
#print axioms afterCut
#print axioms bothSynced
#print axioms exactFence
#print axioms exclusion
#print axioms noExitOnly
#print axioms terminalNever
end Wvn.Recovery
