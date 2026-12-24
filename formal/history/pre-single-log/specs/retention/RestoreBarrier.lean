import VectorBackup
import ControlPrefix
/- §§3.1, 8. Step 3b completes outstanding
   SyncControl projections before closing each affected Repository.
   Step 5 checks the open control suffix as well as the latest final.
   The source of all typed events is an authenticated gap-free scan. -/
namespace Wvn.RestoreBarrier
open JournalFrame ShardedReplay

structure Begin where
  ordinal : Nat
  install : Nat
  backup : Nat
  generation : Nat

def beginOf (b : Final) : Begin := ⟨b.beginOrdinal,b.install,b.backup,b.generation⟩

-- The verified Repository scan keeps one list per frame. Projected
-- security facts and barrier references use the same ordinal lookup.
inductive RepoFact where
  | syncControl (op : Revocation.Op)
  | repoBarrier (install generation controlOrdinal : Nat)
  | other
  deriving DecidableEq

structure Scan where
  begins : List Begin
  finals : List Final
  control : Revocation.ControlLog
  syncedAt : Nat → Revocation.Sync
  repository : Nat → List (List RepoFact)
  projected : Nat → Nat -- current per-Repository lengths after catch-up
  applied : Nat -- control length at the start of this scan
  tip : Nat -- current verified control length
  past : List ControlPrefix.Batch
  suffix : List ControlPrefix.Batch

-- Derive inheritance from the authenticated control ordinals. Equal
-- ordinals cannot prove inheritance, even with arbitrary entry order.
def Scan.inherited (a : Scan) (r : Nat) (op : Revocation.Op) :=
  ∃ create final, (create,Revocation.Control.create r) ∈ a.control ∧
    (final,Revocation.Control.finalizeRevoke op) ∈ a.control ∧ final < create

def Scan.frame (a : Scan) (r n : Nat) :=
  ((a.repository r)[n]?).getD []

def Scan.seen (a : Scan) (r : Nat) (op : Revocation.Op) (n : Nat) :=
  RepoFact.syncControl op ∈ a.frame r n

def Scan.refs (a : Scan) : Verify := fun r n install generation controlOrdinal =>
  RepoFact.repoBarrier install generation controlOrdinal ∈ a.frame r n

def Active (a : Scan) (b : Final) :=
  Revocation.Active (Revocation.before a.control b.beginOrdinal)

def OpenRestore (a : Scan) (b : Final) :=
  ∃ pending ∈ a.begins, b.finalOrdinal < pending.ordinal

def through (a : Scan) (b : Final) :=
  Revocation.before a.control (b.finalOrdinal+1)

structure Ready (a : Scan) (b : Final) (db marker : Nat × Nat × Nat × Nat)
    (deleting : Prop) : Prop where
  space : ControlPrefix.Headroom a.control b.beginOrdinal
  matched : beginOf b ∈ a.begins
  recorded : b ∈ a.finals
  latest : ∀ other ∈ a.finals, other.finalOrdinal ≤ b.finalOrdinal
  -- Same-frame creation also changes the roster and conflicts.
  frozen : ∀ i r, (i,Revocation.Control.create r) ∈ a.control →
    i ≤ b.finalOrdinal → i < b.beginOrdinal
  noNew : ∀ t ∈ a.begins, t.ordinal ≤ b.finalOrdinal → t.ordinal ≤ b.beginOrdinal
  valid : Reopen b db marker (Active a b) a.refs (OpenRestore a b)
    (¬Revocation.Recovered a.control a.syncedAt) deleting
  -- The installed cut must have been closed at C_f. A later restart
  -- must independently check the live suffix, even if markers agree.
  atInstall : Revocation.Recovered (through a b) a.syncedAt
  orderedPast : ControlPrefix.Replay 0 a.past a.applied
  orderedSuffix : ControlPrefix.Replay a.applied a.suffix a.tip
  history : a.control = ControlPrefix.events (a.past ++ a.suffix)
  coveredCut : b.finalOrdinal < a.applied
  beginsAt : ∀ i inst, (i,Revocation.Control.beginRestore inst) ∈ a.control ↔
    ∃ begin ∈ a.begins, begin.ordinal = i ∧ begin.install = inst
  finalsAt : ∀ i inst, (i,Revocation.Control.finalizeRestore inst) ∈ a.control ↔
    ∃ fin ∈ a.finals, fin.finalOrdinal = i ∧ fin.install = inst
  bounded : ∀ r, installed b (.repo r) ≤ a.projected r ∧ a.projected r ≤ (a.repository r).length
  finalsValid : ∀ n op, (n,Revocation.Control.finalizeRevoke op) ∈ a.control →
    Revocation.Finalized a.control a.syncedAt op n
  caughtUp : ∀ n r op, op ∈ a.syncedAt n r → ∃ j, a.seen r op j ∧ j < a.projected r
  registeredOnce : ∀ i j r, (i,Revocation.Control.create r) ∈ a.control →
    (j,Revocation.Control.create r) ∈ a.control → i = j
  noBackfill : ∀ r op, a.inherited r op → ∀ j, ¬ a.seen r op j
  -- The durable projection at FinalizeRevoke must be justified by a
  -- specific ordinal before that Repository's fence.
  checked : ∀ n r op, n ≤ b.finalOrdinal → op ∈ a.syncedAt n r →
    Active a b r → ∃ j, a.seen r op j ∧ j+1 < installed b (.repo r)

variable {a : Scan} {b : Final}

theorem restoreFits (ok : Ready a b db marker d)
    (bound : extra ≤ (ControlPrefix.unfinalized a.control b.beginOrdinal).length) :
    CanAppend (b.beginOrdinal + 1 + extra) ∧ b.beginOrdinal + 2 + extra < maxSQL :=
  (ControlPrefix.preciseBudget ok.space bound).2

theorem frames (ok : Ready a b db marker d) :
    ControlPrefix.Replay 0 (a.past ++ a.suffix) a.tip :=
  ControlPrefix.join ok.orderedPast ok.orderedSuffix

theorem finalFrame (ok : Ready a b db marker d) :
    (b.finalOrdinal,Revocation.Control.finalizeRestore b.install) ∈ a.control :=
  (ok.finalsAt _ _).mpr ⟨b,ok.recorded,rfl,rfl⟩

theorem preFinal (ok : Ready a b db marker d) (n : Nat) (op : Revocation.Op)
    (prior : (n,Revocation.Control.finalizeRevoke op) ∈ through a b) :
    n < b.finalOrdinal := by
  obtain ⟨event,earlier⟩ := List.mem_filter.mp prior
  have final := finalFrame ok
  rw [ok.history] at final event
  have diff := ControlPrefix.distinctFinals (frames ok) final event
  have le : n ≤ b.finalOrdinal := Nat.le_of_lt_succ (by simpa using earlier)
  omega

theorem laterBegin (newer : (i,Revocation.Control.beginRestore inst) ∈ a.control)
    (late : b.finalOrdinal < i) : ¬ Ready a b db marker d := by
  intro ok
  obtain ⟨t,recorded,atOrdinal,_⟩ := (ok.beginsAt i inst).mp newer
  exact ok.valid.clear.1 ⟨t,recorded,by rw [atOrdinal]; exact late⟩

theorem laterFinal (newer : (i,Revocation.Control.finalizeRestore inst) ∈ a.control)
    (late : b.finalOrdinal < i) : ¬ Ready a b db marker d := by
  intro ok
  obtain ⟨t,recorded,atOrdinal,_⟩ := (ok.finalsAt i inst).mp newer
  exact Nat.not_lt_of_ge (ok.latest t recorded) (by rwa [atOrdinal])

theorem atBarrier (ok : Ready a b db marker d) (active : Active a b r) :
    ∃ n, b.repoBarriers r = some n ∧ n < a.projected r ∧
      RepoFact.repoBarrier b.install b.generation b.beginOrdinal ∈ a.frame r n := by
  obtain ⟨n,slot⟩ := (ok.valid.domain r).mp active
  have length := (ok.bounded r).1
  simp [installed,slot] at length
  exact ⟨n,slot,length,ok.valid.refs r n slot⟩

theorem roster (ok : Ready a b db marker d)
    (created : (i,Revocation.Control.create r) ∈ a.control) (prior : i ≤ b.finalOrdinal) :
    Active a b r ∧ 0 < installed b (.repo r) := by
  have active : Active a b r := ⟨i,by simp [Revocation.before,created,ok.frozen i r created prior]⟩
  obtain ⟨n,h⟩ := (ok.valid.domain r).mp active
  exact ⟨active,by simp [installed,h]⟩

theorem postBackup (ok : Ready a b db marker d)
    (created : (i,Revocation.Control.create r) ∈ a.control) (prior : i ≤ b.finalOrdinal)
    (missing : cut (.repo r) = (none : Option Nat)) (logs : Logs) :
    drop logs (VectorBackup.lengths cut) (.repo r) = logs (.repo r) ∧
    a.refs r (installed b (.repo r)-1) b.install b.generation b.beginOrdinal := by
  exact ⟨(newRepository _ _ (by simp [VectorBackup.lengths,missing])).1,
    (references ok.valid (roster ok created prior).1).2⟩

theorem noOpenBegin (ok : Ready a b db marker d) (hit : t ∈ a.begins) :
    t.ordinal ≤ b.beginOrdinal := by
  apply ok.noNew t hit
  exact Nat.le_of_not_gt fun after => ok.valid.clear.1 ⟨t,hit,after⟩

theorem newerFinal (other : Final) (hit : other ∈ a.finals)
    (newer : b.finalOrdinal < other.finalOrdinal) : ¬ Ready a b db marker d :=
  fun ok => Nat.not_lt_of_ge (ok.latest other hit) newer

theorem resumed (ok : Ready a b db marker d) :
    Revocation.Recovered (through a b) a.syncedAt := ok.atInstall

theorem current (ok : Ready a b db marker d) : Revocation.Recovered a.control a.syncedAt :=
  Classical.byContradiction ok.valid.clear.2.1

theorem noPending (begun : (i,Revocation.Control.beginRevoke op) ∈ a.control)
    (openOp : ∀ n, (n,Revocation.Control.finalizeRevoke op) ∉ a.control) :
    ¬ Ready a b db marker d :=
  fun ok => Revocation.mustResume begun openOp (Revocation.allSettled (current ok))

theorem afterInstall (ok : Ready a b db marker d)
    (begun : (i,Revocation.Control.beginRevoke op) ∈ a.control)
    (newer : b.finalOrdinal < i) (created : (j,Revocation.Control.create r) ∈ a.control) :
    ∃ n, (n,Revocation.Control.finalizeRevoke op) ∈ a.control ∧ b.finalOrdinal < n ∧
      ((n < j ∧ a.inherited r op) ∨ (j ≤ n ∧ ∃ k, a.seen r op k ∧ k < a.projected r)) := by
  obtain ⟨eq,n,finalized⟩ := current ok i op begun
  have later := finalized.checked.prior
  rw [eq] at later
  refine ⟨n,finalized.won,Nat.lt_trans newer later,?_⟩
  rcases Nat.lt_or_ge n j with prior | live
  · exact .inl ⟨prior,⟨j,n,created,finalized.won,prior⟩⟩
  · exact .inr ⟨live,ok.caughtUp n r op (Revocation.ackCoverage finalized created live)⟩

theorem replayToTip (ok : Ready a b db marker d) :
    a.applied + a.suffix.length = a.tip ∧ a.tip = (a.past ++ a.suffix).length ∧
    a.control = ControlPrefix.events a.past ++ ControlPrefix.events a.suffix := by
  obtain ⟨eq,total⟩ := ControlPrefix.catchUp ok.orderedSuffix a.past
  have n := ControlPrefix.length ok.orderedPast
  exact ⟨total,by rw [List.length_append]; omega,ok.history.trans eq.symm⟩

theorem postCutDenial (ok : Ready a b db marker d)
    (entry : (n,Revocation.Control.beginRevoke op) ∈ ControlPrefix.events a.suffix)
    (repo : (i,Revocation.Control.create r) ∈ a.control) :
    ∃ k, (k,Revocation.Control.finalizeRevoke op) ∈ a.control ∧ b.finalOrdinal < k ∧
      ((k < i ∧ a.inherited r op) ∨ (i < k ∧ ∃ j, a.seen r op j ∧ j < a.projected r)) := by
  obtain ⟨past,_⟩ := ControlPrefix.interval ok.orderedSuffix entry
  have active : (n,Revocation.Control.beginRevoke op) ∈ a.control := by
    rw [(replayToTip ok).2.2]
    exact List.mem_append_right _ entry
  obtain ⟨k,won,h,case⟩ := afterInstall ok active (Nat.lt_of_lt_of_le ok.coveredCut past) repo
  refine ⟨k,won,h,?_⟩
  rcases case with left | ⟨le,sync⟩
  · exact .inl left
  · have ne : i ≠ k := by
      intro eq
      subst i
      exact (ok.finalsValid k op won).exclusive r repo
    exact .inr ⟨Nat.lt_of_le_of_ne le ne,sync⟩

theorem noOrphan (ok : Ready a b db marker d)
    (finish : (n,Revocation.Control.finalizeRevoke op) ∈ a.control) :
    (op.beginOrdinal,Revocation.Control.beginRevoke op) ∈ a.control ∧ op.beginOrdinal < n := by
  have checked := (ok.finalsValid n op finish).checked
  exact ⟨(List.mem_filter.mp checked.begun).1,checked.prior⟩

-- A closed installation is insufficient for a later startup.
theorem suffixMatters :
    let op : Revocation.Op := ⟨1,.runner 3,8⟩
    let history := [(8,Revocation.Control.beginRevoke op)]
    let seen := fun (_ _ : Nat) => ([] : List Revocation.Op)
    Revocation.Recovered (Revocation.before history 7) seen ∧
    ¬ Revocation.Recovered history seen := by
  dsimp
  constructor
  · simp [Revocation.Recovered,Revocation.before]
  · intro ok
    obtain ⟨_,n,done⟩ := ok _ _ (.head _)
    have hit := done.won
    simp at hit

theorem synced (ok : Ready a b db marker d)
    (created : (i,Revocation.Control.create r) ∈ a.control)
    (begun : (j,Revocation.Control.beginRevoke op) ∈ through a b) (early : i ≤ j) :
    ∃ n k, (n,Revocation.Control.finalizeRevoke op) ∈ through a b ∧
      j < n ∧ n < b.finalOrdinal ∧ a.seen r op k ∧ k+1 < installed b (.repo r) := by
  obtain ⟨same,n,done⟩ := resumed ok j op begun
  have later := done.checked.prior
  rw [same] at later
  have le : n ≤ b.finalOrdinal := by
    have := (List.mem_filter.mp done.won).2
    exact Nat.le_of_lt_succ (by simpa using this)
  have beforeFinal := Nat.le_trans early (Nat.le_of_lt later)
  have byCut := Nat.le_trans beforeFinal le
  have registration : (i,Revocation.Control.create r) ∈ through a b := by
    simp [through,Revocation.before,created,Nat.lt_succ_of_le byCut]
  have syncedHere := Revocation.ackCoverage done registration beforeFinal
  obtain ⟨k,seen,covered⟩ := ok.checked n r op le syncedHere (roster ok created byCut).1
  exact ⟨n,k,done.won,later,preFinal ok n op done.won,seen,covered⟩

theorem allActive (ok : Ready a b db marker d) (active : Active a b r)
    (begun : (j,Revocation.Control.beginRevoke op) ∈ through a b) :
    a.inherited r op ∨ ∃ k, a.seen r op k ∧ k+1 < installed b (.repo r) := by
  obtain ⟨i,created⟩ := active
  have member : (i,Revocation.Control.create r) ∈ through a b := by
    obtain ⟨hit,before⟩ := List.mem_filter.mp created
    have old : i < b.beginOrdinal := by simpa using before
    have limit := Nat.lt_trans old ok.valid.ordered
    simp [through,Revocation.before,hit,Nat.lt_succ_of_lt limit]
  obtain ⟨_,n,done⟩ := resumed ok j op begun
  rcases Nat.lt_or_ge n i with prior | live
  · exact .inl ⟨i,n,(List.mem_filter.mp member).1,(List.mem_filter.mp done.won).1,prior⟩
  · have le : n ≤ b.finalOrdinal :=
      Nat.le_of_lt_succ (by simpa using (List.mem_filter.mp done.won).2)
    exact .inr (ok.checked n r op le (Revocation.ackCoverage done member live) ⟨i,created⟩)

theorem noInheritedOpen (ok : Ready a b db marker d) (active : Active a b r)
    (openAtCut : op ∈ ControlPrefix.unfinalized a.control b.beginOrdinal) :
    ¬a.inherited r op := by
  rintro ⟨i,n,created,won,early⟩
  obtain ⟨j,hit⟩ := active
  have eq := ok.registeredOnce i j r created (List.mem_filter.mp hit).1
  have short : j < b.beginOrdinal := by simpa using (List.mem_filter.mp hit).2
  obtain ⟨h,begun,_,still⟩ := (ControlPrefix.openIff _ _ _).mp openAtCut
  obtain ⟨same,_,_⟩ := current ok h op begun
  have first := (ok.finalsValid n op won).checked.prior
  have := still n won (by omega)
  omega

theorem beforeFence (ok : Ready a b db marker d) (active : Active a b r)
    (begun : (i,Revocation.Control.beginRevoke op) ∈ a.control) (early : i < b.beginOrdinal)
    (localRequired : ¬ a.inherited r op) :
    ∃ j n, b.repoBarriers r = some n ∧ j < n ∧ n < a.projected r ∧
      RepoFact.syncControl op ∈ a.frame r j ∧
      RepoFact.repoBarrier b.install b.generation b.beginOrdinal ∈ a.frame r n := by
  have member : (i,Revocation.Control.beginRevoke op) ∈ through a b := by
    have := Nat.lt_trans early ok.valid.ordered
    simp [through,Revocation.before,begun,Nat.lt_succ_of_lt this]
  have present : ∃ j, a.seen r op j ∧ j+1 < installed b (.repo r) := by
    rcases allActive ok active member with inherited | seen
    · contradiction
    · exact seen
  obtain ⟨j,sync,earlier⟩ := present
  obtain ⟨n,slot,projected,barrier⟩ := atBarrier ok active
  exact ⟨j,n,slot,by simpa [installed,slot] using earlier,projected,sync,barrier⟩

theorem inheritsWithoutWrite (ok : Ready a b db marker d) (active : Active a b r)
    (credit : a.inherited r op) :
    ∃ n, b.repoBarriers r = some n ∧ n < a.projected r ∧
      RepoFact.repoBarrier b.install b.generation b.beginOrdinal ∈ a.frame r n ∧
      ∀ j, ¬ a.seen r op j := by
  obtain ⟨n,slot,bound,barrier⟩ := atBarrier ok active
  exact ⟨n,slot,bound,barrier,ok.noBackfill r op credit⟩

theorem openBeforeFence (ok : Ready a b db marker d) (active : Active a b r)
    (hit : op ∈ ControlPrefix.unfinalized a.control b.beginOrdinal) :
    ∃ j n, b.repoBarriers r = some n ∧ j < n ∧ n < a.projected r ∧
      RepoFact.syncControl op ∈ a.frame r j ∧
      RepoFact.repoBarrier b.install b.generation b.beginOrdinal ∈ a.frame r n := by
  obtain ⟨_,begun,early,_⟩ := (ControlPrefix.openIff _ _ _).mp hit
  exact beforeFence ok active begun early (noInheritedOpen ok active hit)

theorem noMissingSync (active : Active a b r) (begun : (i,Revocation.Control.beginRevoke op) ∈ a.control)
    (early : i < b.beginOrdinal) (slot : b.repoBarriers r = some n)
    (localRequired : ¬a.inherited r op) (missing : ∀ j, j < n → ¬a.seen r op j) : ¬ Ready a b db marker d := by
  intro ok
  obtain ⟨j,k,same,lt,_,seen,_⟩ := beforeFence ok active begun early localRequired
  obtain rfl := Option.some.inj (same.symm.trans slot)
  exact missing _ lt seen

-- Arbitrarily many delayed effects on different shards, and arbitrary
-- subsequent history. Quiescence fixes the set of old requests.
theorem delayedAll (logs : Logs) (b : Final) (old : List (Frame Fact))
    (complete : ∀ sh, installed b sh ≤ (logs sh).length)
    (frozen : ∀ f ∈ old, f.ordinal < installed b f.shard) :
    old.foldl appendAt logs = logs := by
  induction old with
  | nil => rfl
  | cons f rest ih =>
    rw [List.foldl_cons,delayed logs (Nat.lt_of_lt_of_le (frozen f (.head _)) (complete _))]
    exact ih fun g h => frozen g (.tail _ h)

#print axioms restoreFits
#print axioms frames
#print axioms finalFrame
#print axioms preFinal
#print axioms laterBegin
#print axioms laterFinal
#print axioms atBarrier
#print axioms roster
#print axioms postBackup
#print axioms noOpenBegin
#print axioms newerFinal
#print axioms resumed
#print axioms current
#print axioms noPending
#print axioms afterInstall
#print axioms replayToTip
#print axioms postCutDenial
#print axioms noOrphan
#print axioms suffixMatters
#print axioms synced
#print axioms allActive
#print axioms noInheritedOpen
#print axioms beforeFence
#print axioms inheritsWithoutWrite
#print axioms openBeforeFence
#print axioms noMissingSync
#print axioms delayedAll
end Wvn.RestoreBarrier
