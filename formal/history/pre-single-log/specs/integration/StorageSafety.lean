import Catalog
import Custody
/-
A shared-index product. Every key's effective active/held flags are derived
from the same view and snapshot obligations, never free variables. Off-lock
I/O steps have to match the same physical move relation as catalog writes.
Restore is a deliberate change of history, not crash recovery.
-/
namespace Wvn.Store
open Graph Index
variable {M P : Type}

structure Image (M P : Type) where
  roots : M → Prop
  packs : P → Prop

structure World (M P : Type) where
  idx : View M P
  retained : Image M P → Prop
  protectedKey : P → Prop   -- open readers, handles and provisional backup pins
  bytes : P → Prop
  pending : P → Nat → Prop
  confirmed : P → Nat → Prop
  deleting : P → Prop

def snapshot (s : World M P) : Image M P := ⟨s.idx.roots, s.idx.active⟩

def key (s : World M P) (p : P) : Physical.Cell where
  bytes := s.bytes p
  active := s.idx.active p
  held := s.protectedKey p ∨ ∃ i, s.retained i ∧ i.packs p
  pending := s.pending p
  confirmed := s.confirmed p
  deleting := s.deleting p

def clean (i : Image M P) : View M P where
  active := i.packs
  roots := i.roots
  pins := fun _ => False
  job := none
  target := fun _ => False
  marked := fun _ => False
  rescued := fun _ => False

-- An independently retained pin registry survives restoring older metadata.
-- Operators may instead use a separate Pack store namespace for the restore.
-- Delayed remote deletes must still be fenced. Traffic is quiesced first.
def restore (s : World M P) (i : Image M P) : World M P :=
  { s with idx := clean i, protectedKey := fun _ => False
           pending := fun _ _ => False, confirmed := fun _ _ => False }

def empty : World M P where
  idx := clean ⟨fun _ => False, fun _ => False⟩
  retained := fun _ => False
  protectedKey := fun _ => False
  bytes := fun _ => False
  pending := fun _ _ => False
  confirmed := fun _ _ => False
  deleting := fun _ => False

-- Capture denotes the active-only SQLite cut. Provisional ownership already
-- counts as protection. A prepared image can be discarded if upload or
-- validation fails. Completed images remain here until retention expires.
inductive Step (child : M → M → Prop) (inside : P → M → Prop) :
    World M P → World M P → Prop where
  | normal {x y : World M P}
      (logical : Index.Action child inside x.idx y.idx)
      (physical : ∀ p, Physical.Move (key x p) (key y p))
      (capture : ∀ i, y.retained i → x.retained i ∨ i = snapshot x) :
      Step child inside x y
  | load {x : World M P} {i : Image M P} (stored : x.retained i) :
      Step child inside x (restore x i)

def Complete (child : M → M → Prop) (inside : P → M → Prop) (i : Image M P) :=
  ∀ b, From child i.roots b → Has inside i.packs b

structure Sound (child : M → M → Prop) (inside : P → M → Prop) (s : World M P) : Prop where
  index : Index.Safe child inside s.idx
  physical : ∀ p, Physical.Safe (key s p)
  cuts : ∀ i, s.retained i → Complete child inside i

variable {child : M → M → Prop} {inside : P → M → Prop}
variable {s t : World M P} {i : Image M P}

theorem init : Sound child inside empty := by
  constructor
  · constructor
    · rintro _ ⟨_, h, _⟩
      exact False.elim h
    · exact fun _ h => False.elim h
    · intro _ h
      cases h
  · intro p
    constructor <;> simp [Physical.entitled, key, empty, clean]
  · exact fun _ h => False.elim h

theorem restoreSound (ok : Sound child inside s) (kept : s.retained i) :
    Sound child inside (restore s i) := by
  constructor
  · exact ⟨ok.cuts i kept, fun _ h => False.elim h, by intro _ h; cases h⟩
  · intro p
    apply Physical.preserved (ok.physical p)
    apply Physical.Move.recover (i.packs p) (key (restore s i) p).held
    · exact fun hp => .inr ⟨i, kept, hp⟩
    · rintro (bad | backup)
      · exact False.elim bad
      · exact .inr backup
  · exact ok.cuts

theorem stepSound (ok : Sound child inside s) (h : Step child inside s t) :
    Sound child inside t := by
  cases h with
  | normal action physical capture =>
    refine ⟨Index.preserves ok.index action, fun p =>
      Physical.preserved (ok.physical p) (physical p), ?_⟩
    intro img kept
    rcases capture img kept with old | eq
    · exact ok.cuts img old
    · subst img
      exact ok.index.live
  | load stored => exact restoreSound ok stored

inductive History (child : M → M → Prop) (inside : P → M → Prop) :
    World M P → Prop where
  | start : History child inside empty
  | next {x y} : History child inside x → Step child inside x y → History child inside y

theorem allHistories (h : History child inside s) : Sound child inside s := by
  induction h with
  | start => exact init
  | next _ step ih => exact stepSound ih step

def ReadableAt (inside : P → M → Prop) (s : World M P) (b : M) :=
  ∃ p, s.idx.active p ∧ inside p b ∧ s.bytes p ∧ ¬ s.deleting p

theorem readable (h : History child inside s) {b : M}
    (protect : From child s.idx.roots b ∨ s.idx.pins b) : ReadableAt inside s b := by
  have inv := allHistories h
  obtain ⟨p, active, stores⟩ := protect.elim (inv.index.live b) (inv.index.reuse b)
  have owed : Physical.entitled (key s p) := .inl active
  exact ⟨p, active, stores, (inv.physical p).durable owed, (inv.physical p).excluded owed⟩

theorem manifestDurable (h : History child inside s) (kept : s.retained i)
    {p : P} (listed : i.packs p) : s.bytes p ∧ ¬ s.deleting p := by
  have owes : Physical.entitled (key s p) := .inr (.inl (.inr ⟨i, kept, listed⟩))
  have ok := (allHistories h).physical p
  exact ⟨ok.durable owes, ok.excluded owes⟩

theorem restoresExactly (h : History child inside s) (kept : s.retained i) :
    (restore s i).idx.roots = i.roots ∧ (restore s i).idx.active = i.packs ∧
    (restore s i).idx.job = none ∧ (∀ p owner, ¬ (restore s i).pending p owner) ∧
    (∀ b, From child i.roots b → ReadableAt inside (restore s i) b) ∧
    restore (restore s i) i = restore s i := by
  exact ⟨rfl, rfl, rfl, fun _ _ h => h,
    fun _ hb => readable (.next h (.load kept)) (.inl hb), rfl⟩

-- A manifest and the current set of active Packs need not be equal
-- after a swap. The guarantee follows from retention, not current activity.
theorem olderRestoreKeepsOtherBackup (h : History child inside s)
    {other : Image M P} (old : s.retained i) (otherKept : s.retained other)
    {p : P} (listed : other.packs p) :
    (restore s i).bytes p ∧ ¬ (restore s i).deleting p :=
  manifestDurable (.next h (.load old)) otherKept listed

#print axioms restoreSound
#print axioms init
#print axioms stepSound
#print axioms allHistories
#print axioms readable
#print axioms manifestDurable
#print axioms restoresExactly
#print axioms olderRestoreKeepsOtherBackup
end Wvn.Store
