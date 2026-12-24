import JournalFrame
import JournalProjection
/- Vector cuts count frames, including a frame containing several effects.
   The vector gives separate, ordered projections. Cross-shard admission,
   authenticated gap-free reads and routing are explicit preconditions. -/
namespace Wvn.ShardedReplay
open JournalFrame
abbrev Fact := JournalProjection.Entry
abbrev Row := JournalProjection.State
abbrev Logs := Store Fact
abbrev Image := Shard → Row

def decode (frames : List (Frame Fact)) : List Fact :=
  frames.flatMap fun f => f.entries.map (·.payload)

noncomputable def replay (start : Row) (frames : List (Frame Fact)) :=
  JournalProjection.project start (decode frames)

def take (logs : Logs) (c : Vector) : Logs := fun sh => (logs sh).take (c sh)
def drop (logs : Logs) (c : Vector) : Logs := fun sh => (logs sh).drop (c sh)
noncomputable def fold (start : Image) (logs : Logs) : Image :=
  fun sh => replay (start sh) (logs sh)

-- The ordinal on a decoded job effect is its outer frame's ordinal.
-- A Repository cannot close someone else's active attempt.
def locatedAt (sh : Shard) (n : Nat) : Fact → Prop
  | .dispatchJob q i => sh = .repo q.binding.repo ∧ i = n
  | .settleJob o i _ => sh = .repo o.repo ∧ i = n
  | .decideTargetEffect e => sh = .repo e.key.origin.repo ∧ e.ordinal = n
  | _ => True

def Aligned (f : Frame Fact) :=
  ∀ e ∈ f.entries, locatedAt f.shard f.ordinal e.payload

theorem dispatchAt (valid : Aligned f)
    (hit : JournalProjection.Entry.dispatchJob q i ∈ f.entries.map (·.payload)) :
    f.shard = .repo q.binding.repo ∧ i = f.ordinal := by
  obtain ⟨entry,h,equal⟩ := List.mem_map.mp hit
  have check := valid entry h
  rwa [equal,locatedAt] at check

theorem settleAt (valid : Aligned f)
    (hit : JournalProjection.Entry.settleJob o j packs ∈ f.entries.map (·.payload)) :
    f.shard = .repo o.repo ∧ j = f.ordinal := by
  obtain ⟨entry,h,equal⟩ := List.mem_map.mp hit
  have check := valid entry h
  rwa [equal,locatedAt] at check

theorem decisionAt (valid : Aligned f)
    (hit : JournalProjection.Entry.decideTargetEffect d ∈ f.entries.map (·.payload)) :
    f.shard = .repo d.key.origin.repo ∧ d.ordinal = f.ordinal := by
  obtain ⟨entry,h,equal⟩ := List.mem_map.mp hit
  have check := valid entry h
  rwa [equal,locatedAt] at check

theorem laterFrame {s : Row} (valid : Aligned f)
    (hit : JournalProjection.Entry.settleJob o j packs ∈ f.entries.map (·.payload))
    (openJob : s.pending (JournalProjection.key q) = some q)
    (resolved : (JournalProjection.step s (.settleJob o j packs)).pending
      (JournalProjection.key q) = none) :
    f.shard = .repo q.binding.repo ∧ o = JobBinding.origin q ∧
    s.issuedAt (JournalProjection.key q) < f.ordinal := by
  obtain ⟨repo,ordinal⟩ := settleAt valid hit
  obtain ⟨exactOrigin,later⟩ := JournalProjection.exactOrigin openJob resolved
  subst o
  exact ⟨repo,rfl,ordinal ▸ later⟩

theorem sameFrameOpen (valid : Aligned f)
    (dispatch : JournalProjection.Entry.dispatchJob q i ∈ f.entries.map (·.payload))
    (settle : JournalProjection.Entry.settleJob (JobBinding.origin q) j packs ∈
      f.entries.map (·.payload)) (s : Row) :
    (JournalProjection.project s [.dispatchJob q i,.settleJob (JobBinding.origin q) j packs]).pending
       (JournalProjection.key q) = some q :=
  JournalProjection.settleEarly s q i j packs
    (Nat.le_of_eq ((settleAt valid settle).2.trans (dispatchAt valid dispatch).2.symm))

theorem splitFrame (start : Row) (xs ys : List (Frame Fact)) :
    replay (replay start xs) ys = replay start (xs ++ ys) := by
  simp [replay, decode, JournalProjection.suffix]

theorem vectorCut (start : Image) (logs : Logs) (c : Vector) :
    fold (fold start (take logs c)) (drop logs c) = fold start logs := by
  funext sh
  simp [fold,take,drop,splitFrame]

theorem newRepository (logs : Logs) (c : Vector) (missing : c (.repo r) = 0) :
    drop logs c (.repo r) = logs (.repo r) ∧ take logs c (.repo r) = [] := by
  simp [take,drop,missing]

theorem projected (start : Image) (logs : Logs) (f : Frame Fact)
    (ready : f.ordinal = (logs f.shard).length) :
    (appendAt logs f f.shard).length = f.ordinal+1 ∧
    fold start (appendAt logs f) f.shard =
      JournalProjection.project (fold start logs f.shard) (f.entries.map (·.payload)) := by
  simp [fold,appendAt,ready,replay,decode,JournalProjection.suffix]

theorem unrelated (start : Image) (logs : Logs) (f : Frame Fact) (other : sh ≠ f.shard) :
    fold start (appendAt logs f) sh = fold start logs sh := by
  simp [fold,appendAt,other]

theorem delayedWriter (logs : Logs) (pending fence : Frame Fact)
    (same : pending.shard = fence.shard) (old : pending.ordinal ≤ fence.ordinal)
    (tip : fence.ordinal = (logs fence.shard).length) :
    appendAt (appendAt logs fence) pending = appendAt logs fence := by
  apply delayed
  rw [same]
  simp [appendAt,tip]
  omega

-- For a particular shard, the selected applied length is the position
-- immediately following the barrier. A later SyncControl cannot be both
-- projected and excluded from that length.
theorem afterBarrier (xs : List (Frame Fact)) (barrier sync : Frame Fact) :
    (xs ++ [barrier,sync]).take (xs.length+1) = xs ++ [barrier] ∧
    (xs ++ [barrier,sync]).drop (xs.length+1) = [sync] := by
  have n : xs.length+1 = (xs ++ [barrier]).length := by simp
  rw [n,show xs ++ [barrier,sync] = (xs ++ [barrier]) ++ [sync] by simp]
  simp only [List.take_left, List.drop_left, and_self]

theorem beforeBarrier (xs : List (Frame Fact)) (barrier sync : Frame Fact) :
    (xs ++ [sync,barrier]).take (xs.length+2) = xs ++ [sync,barrier] := by
  apply List.take_of_length_le
  simp

structure Final where
  install : Nat
  backup : Nat
  generation : Nat
  beginOrdinal : Nat
  finalOrdinal : Nat
  repoBarriers : Nat → Option Nat

def installed (b : Final) : Vector
  | .control => b.finalOrdinal+1
  | .repo r => ((b.repoBarriers r).map Nat.succ).getD 0

def Identity (b : Final) := (b.install,b.backup,b.generation,b.finalOrdinal)

-- Verified arguments are Repository, frame ordinal, install ID,
-- new authority generation and control BeginRestoreBarrier ordinal.
abbrev Verify := Nat → Nat → Nat → Nat → Nat → Prop
structure Reopen (b : Final) (db marker : Nat × Nat × Nat × Nat)
    (active : Nat → Prop) (verified : Verify)
    (pendingRestore pendingRevoke deletion : Prop) : Prop where
  ordered : b.beginOrdinal < b.finalOrdinal
  database : db = Identity b
  host : marker = Identity b
  domain : ∀ r, active r ↔ ∃ n, b.repoBarriers r = some n
  refs : ∀ r n, b.repoBarriers r = some n →
    verified r n b.install b.generation b.beginOrdinal
  clear : ¬pendingRestore ∧ ¬pendingRevoke ∧ ¬deletion

theorem references (ok : Reopen b db marker active verified p q d) (live : active r) :
    db = marker ∧ verified r (installed b (.repo r)-1) b.install b.generation b.beginOrdinal := by
  obtain ⟨n,h⟩ := (ok.domain r).mp live
  exact ⟨ok.database.trans ok.host.symm, by simpa [installed,h] using ok.refs r n h⟩

theorem noForeign (ok : Reopen b db marker active verified p q d) (outside : ¬active r) :
    installed b (.repo r) = 0 := by
  cases h : b.repoBarriers r with
  | some n => exact False.elim (outside ((ok.domain r).mpr ⟨n,h⟩))
  | none => simp [installed,h]

theorem oldAgreement (b : Final) (active : Nat → Prop) (verified : Verify) :
    ¬ Reopen b (Identity b) (Identity b) active verified True False False :=
  fun ok => ok.clear.1 trivial

theorem nextControl (b : Final) : installed b .control = b.finalOrdinal+1 := rfl

#print axioms dispatchAt
#print axioms settleAt
#print axioms decisionAt
#print axioms laterFrame
#print axioms sameFrameOpen
#print axioms splitFrame
#print axioms vectorCut
#print axioms newRepository
#print axioms projected
#print axioms unrelated
#print axioms delayedWriter
#print axioms afterBarrier
#print axioms beforeBarrier
#print axioms references
#print axioms noForeign
#print axioms oldAgreement
#print axioms nextControl
end Wvn.ShardedReplay
