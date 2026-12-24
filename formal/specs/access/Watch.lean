import SlotSafety
/- §8. The stat cache is indexed by path and Slot lease. Explicit
   milestones walk all tracked paths. A read may use watcher hints.
   Ephemeral capture and a new lease compare all live projected bytes. -/
namespace Wvn.Watch
open Host

structure Stat where
  dev : Nat
  ino : Nat
  mode : Nat
  size : Nat
  mtimeNs : Nat
  ctimeNs : Nat
  nlink : Nat
  deriving DecidableEq

inductive Op where
  | read | checkpoint | submit | ephemeral | reset
  deriving DecidableEq

structure Seen where
  lease : Lease
  hintLease : Lease
  cached : Stat
  current : Stat
  sync : Nat
  overflow : Bool
  event : Bool
  cachedBytes : Nat
  liveBytes : Nat

def dirty (x : Seen) :=
  x.hintLease ≠ x.lease ∨ x.cached ≠ x.current ∨
    (x.sync ≤ x.current.mtimeNs ∨ x.sync ≤ x.current.ctimeNs) ∨
    x.current.nlink ≠ 1 ∨ x.overflow = true

def walk (op : Op) (x : Seen) :=
  op ≠ .read ∨ x.overflow = true ∨ x.event = true ∨ x.hintLease ≠ x.lease

def hashes (op : Op) (x : Seen) :=
  walk op x ∧ (op ≠ .read ∨ dirty x)

instance (op : Op) (x : Seen) : Decidable (walk op x) := by unfold walk; infer_instance

instance (op : Op) (x : Seen) : Decidable (hashes op x) := by
  unfold hashes dirty
  infer_instance

def bytes (op : Op) (x : Seen) :=
  if hashes op x then x.liveBytes else x.cachedBytes

theorem milestones (force : op ≠ .read) (x : Seen) :
    walk op x ∧ hashes op x ∧ bytes op x = x.liveBytes := by
  have visit : walk op x := .inl force
  have scan : hashes op x := ⟨visit,.inl force⟩
  exact ⟨visit,scan,if_pos scan⟩

theorem afterOverflow (x : Seen) (lost : x.overflow = true) (op : Op) :
    hashes op x := by simp [walk,hashes,dirty,lost]

theorem crossLease (x : Seen) (stale : x.hintLease ≠ x.lease) (op : Op) :
    bytes op x = x.liveBytes := by simp [walk,hashes,dirty,stale,bytes]

theorem hintOnly (miss : ¬hashes op x) : op = .read := by
  exact Classical.byContradiction fun changed => miss (milestones changed x).2.1

theorem watched (s : Seen) (same : s.hintLease = s.lease) (quiet : s.event = false)
    (healthy : s.overflow = false) : bytes .read s = s.cachedBytes := by
  simp [walk,hashes,bytes,same,quiet,healthy]

open Classical in
noncomputable def sparse (permit profile excluded : Nat → Prop) (source : Files Nat Nat) :
    Files Nat Nat := fun p => if permit p ∧ profile p ∧ ¬excluded p then source p else none

theorem sparseExact (permit profile excluded : Nat → Prop) (src : Files Nat Nat) :
    sparse permit profile excluded src p = some b ↔
      (permit p ∧ profile p ∧ ¬excluded p) ∧ src p = some b := by
  classical
  by_cases ok : permit p ∧ profile p ∧ ¬excluded p <;> simp [sparse,ok]

theorem sparseReset (permit profile excluded : Nat → Prop) (src old : Files Nat Nat) :
    agrees excluded (Host.reset excluded old (sparse permit profile excluded src))
      (sparse permit profile excluded src) := (exactTree _ _ _).1

#print axioms milestones
#print axioms afterOverflow
#print axioms crossLease
#print axioms hintOnly
#print axioms watched
#print axioms sparseExact
#print axioms sparseReset

end Wvn.Watch
