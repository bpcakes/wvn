import SlotBoundary
/- §4.1. The stat cache is indexed by path and Slot lease. Explicit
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
  walk op x ∧ (op = .reset ∨ op = .ephemeral ∨ dirty x)

instance (op : Op) (x : Seen) : Decidable (walk op x) := by unfold walk; infer_instance

instance (op : Op) (x : Seen) : Decidable (hashes op x) := by
  unfold hashes dirty
  infer_instance

def bytes (op : Op) (x : Seen) :=
  if hashes op x then x.liveBytes else x.cachedBytes

theorem milestones (force : op = .submit ∨ op = .checkpoint) (x : Seen) :
    walk op x ∧ (dirty x → bytes op x = x.liveBytes) := by
  have walked : walk op x := .inl (by rcases force with rfl | rfl <;> decide)
  exact ⟨walked,fun h => if_pos (show hashes op x from ⟨walked,.inr (.inr h)⟩)⟩

theorem racy (x : Seen) (hit : x.sync = x.current.mtimeNs ∨ x.sync = x.current.ctimeNs) :
    bytes .submit x = x.liveBytes ∧ bytes .checkpoint x = x.liveBytes := by
  have h : dirty x := .inr (.inr (.inl (hit.imp Nat.le_of_eq Nat.le_of_eq)))
  exact ⟨(milestones (.inl rfl) x).2 h,(milestones (.inr rfl) x).2 h⟩

theorem overflow (x : Seen) (lost : x.overflow = true) : walk .read x := .inr (.inl lost)

theorem afterOverflow (x : Seen) (lost : x.overflow = true) (op : Op) :
    hashes op x := ⟨.inr (.inl lost),.inr (.inr (.inr (.inr (.inr (.inr lost)))))⟩

theorem hardlink (x : Seen) (shared : x.current.nlink ≠ 1) (visited : walk op x) :
    bytes op x = x.liveBytes :=
  if_pos (show hashes op x from ⟨visited,.inr (.inr (.inr (.inr (.inr (.inl shared)))))⟩)

theorem cleanHint (visited : walk op x) (cached : ¬hashes op x) :
    x.hintLease = x.lease ∧ x.cached = x.current ∧ x.current.mtimeNs < x.sync ∧
    x.current.ctimeNs < x.sync ∧ x.current.nlink = 1 ∧ x.overflow = false := by
  have clean : ¬dirty x := fun hit => cached ⟨visited,.inr (.inr hit)⟩
  simp [dirty] at clean
  exact ⟨clean.1,clean.2.1,clean.2.2.1.1,clean.2.2.1.2,clean.2.2.2⟩

theorem crossLease (x : Seen) (stale : x.hintLease ≠ x.lease) (op : Op) :
    bytes op x = x.liveBytes :=
  if_pos (show hashes op x from ⟨.inr (.inr (.inr stale)),.inr (.inr (.inl stale))⟩)

theorem exact (x : Seen) :
    bytes .ephemeral x = x.liveBytes ∧ bytes .reset x = x.liveBytes :=
  ⟨if_pos (show hashes .ephemeral x from ⟨.inl (by decide),.inr (.inl rfl)⟩),
   if_pos (show hashes .reset x from ⟨.inl (by decide),.inl rfl⟩)⟩

-- The filesystem assumption needed for an unconditional milestone result.
theorem soundHint (x : Seen) (changesVisible : x.cachedBytes ≠ x.liveBytes → dirty x)
    (force : op = .submit ∨ op = .checkpoint) : bytes op x = x.liveBytes := by
  by_cases same : x.cachedBytes = x.liveBytes
  · simp [bytes,same]
  · exact (milestones force x).2 (changesVisible same)

theorem statAloneInsufficient :
    ∃ x : Seen, walk .submit x ∧ bytes .submit x ≠ x.liveBytes ∧ bytes .reset x = x.liveBytes := by
  let stats : Stat := ⟨1,2,3,4,0,0,1⟩
  let lease : Lease := ⟨1,2,3⟩
  let x : Seen := ⟨lease,lease,stats,stats,1,false,false,8,9⟩
  exact ⟨x,(milestones (.inl rfl) x).1,by simp [bytes,hashes,dirty,x,stats],(exact x).2⟩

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
#print axioms racy
#print axioms overflow
#print axioms afterOverflow
#print axioms hardlink
#print axioms cleanHint
#print axioms crossLease
#print axioms exact
#print axioms soundHint
#print axioms statAloneInsufficient
#print axioms sparseExact
#print axioms sparseReset
end Wvn.Watch
