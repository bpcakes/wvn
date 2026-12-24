import ShardedReplay
import Snapshot
/- §3.1. The booking, copied database, manifest and SealBackup must
   agree on the entire map, including which Repository rows are present.
   A zero default is allowed only after validating the cut roster.
   The authenticated body identity includes the extracted metadata. -/
namespace Wvn.VectorBackup
open JournalFrame ShardedReplay

abbrev Map := Shard → Option Nat
def lengths (cut : Map) : JournalFrame.Vector := fun sh => (cut sh).getD 0

structure Header where
  id : Nat
  body : Nat
  manifest : Nat
  created : Nat
  retainUntil : Nat
  generation : Nat
  cursors : Map
  keys : JournalProjection.Pack → Prop

structure Copy where
  header : Header
  tips : JournalProjection.Branch → Option Nat
  roots : Nat → Prop
  projected : Image

structure Booking where
  keys : JournalProjection.Pack → Prop
  tips : JournalProjection.Branch → Option Nat
  cursors : Map

def retention (d : Copy) : Retention.Entry Nat JournalProjection.Pack :=
  ⟨d.header.id,⟨d.roots,d.header.keys⟩,d.header.retainUntil⟩

structure Evidence where
  objects : Snapshot.Uploads Nat JournalProjection.Pack
  database : Nat → Option Copy
  manifest : Nat → Option Header
  ledger : List (Retention.Entry Nat JournalProjection.Pack)
  -- An authenticated control record at a frame ordinal and sealing time.
  seals : List (Nat × Nat × Header)
  nextBarrier : Nat

structure Committed (e : Evidence) (b : Booking) (d : Copy) (start : Image)
    (logs : Logs) (ordinal now : Nat) : Prop where
  bookedKeys : b.keys = d.header.keys
  bookedTips : b.tips = d.tips
  bookedMap : b.cursors = d.header.cursors
  db : e.database d.header.body = some d
  manifest : e.manifest d.header.manifest = some d.header
  retained : Snapshot.Sealed e.objects e.ledger now (retention d) d.header.body
  time : d.header.created ≤ now
  won : (ordinal,now,d.header) ∈ e.seals
  beforeBarrier : ordinal < e.nextBarrier
  control : ∃ n, d.header.cursors .control = some n ∧ n ≤ ordinal
  domain : ∀ r, (∃ n, d.header.cursors (.repo r) = some n) ↔
    r ∈ (d.projected .control).roster
  prefixLen : ∀ sh, lengths d.header.cursors sh ≤ (logs sh).length
  accurate : d.projected = fold start (take logs (lengths d.header.cursors))

variable {e : Evidence} {b : Booking} {d : Copy} {start : Image} {logs : Logs}
    {ordinal now : Nat}

theorem exactSeal (ok : Committed e b d start logs ordinal now) :
    (ordinal,now,d.header) ∈ e.seals ∧ ordinal < e.nextBarrier ∧
    d.header.created ≤ now ∧ now < d.header.retainUntil ∧
    e.database d.header.body = some d ∧ e.manifest d.header.manifest = some d.header :=
  ⟨ok.won,ok.beforeBarrier,ok.time,ok.retained.live.timely,ok.db,ok.manifest⟩

theorem sameDatabase (ok : Committed e b d start logs ordinal now)
    (verified : e.database d.header.body = some other) :
    b.cursors = other.header.cursors ∧ b.keys = other.header.keys ∧ b.tips = other.tips := by
  obtain rfl := Option.some.inj (verified.symm.trans ok.db)
  exact ⟨ok.bookedMap,ok.bookedKeys,ok.bookedTips⟩

theorem missingRow (ok : Committed e b d start logs ordinal now)
    (missing : d.header.cursors (.repo r) = none) :
    r ∉ (d.projected .control).roster := by
  intro listed
  obtain ⟨_,hit⟩ := (ok.domain r).mpr listed
  rw [missing] at hit
  contradiction

theorem postCut (ok : Committed e b d start logs ordinal now)
    (new : r ∉ (d.projected .control).roster) :
    d.header.cursors (.repo r) = none ∧
    drop logs (lengths b.cursors) (.repo r) = logs (.repo r) := by
  have none : d.header.cursors (.repo r) = none := by
    cases h : d.header.cursors (.repo r) with
    | none => rfl
    | some n => exact False.elim (new ((ok.domain r).mp ⟨n,h⟩))
  exact ⟨none,(newRepository _ _ (by simp [ok.bookedMap,lengths,none])).1⟩

theorem catchUp (ok : Committed e b d start logs ordinal now) :
    fold d.projected (drop logs (lengths b.cursors)) = fold start logs := by
  rw [ok.accurate,ok.bookedMap,vectorCut]

theorem exactCount (ok : Committed e b d start logs ordinal now) (sh : Shard) :
    (take logs (lengths b.cursors) sh).length = lengths b.cursors sh ∧
    lengths b.cursors sh + (drop logs (lengths b.cursors) sh).length = (logs sh).length := by
  rw [ok.bookedMap]
  have bounded := ok.prefixLen sh
  simp [take,drop,Nat.min_eq_left bounded,Nat.add_sub_of_le bounded]

theorem changedCursor (diff : b.cursors sh ≠ d.header.cursors sh) :
    ¬ Committed e b d start logs ordinal now :=
  fun ok => diff (congrFun ok.bookedMap sh)

theorem noAckOnStaging (missing : (ordinal,now,d.header) ∉ e.seals) :
    ¬ Committed e b d start logs ordinal now := fun ok => missing ok.won

#print axioms exactSeal
#print axioms sameDatabase
#print axioms missingRow
#print axioms postCut
#print axioms catchUp
#print axioms exactCount
#print axioms changedCursor
#print axioms noAckOnStaging
end Wvn.VectorBackup
