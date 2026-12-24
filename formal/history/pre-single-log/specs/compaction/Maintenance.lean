import CutCoverage
import Reaper
import JournalFrame
/- sharded MUT-GC-02. Model additive online seeds separately from one
   offline transition. Distinguish the epoch used for allocation
   from the epoch used for the RFC's empty-reader SQL fallback. -/
namespace Wvn.Maintenance
open JournalFrame JournalProjection Physical

structure Pause where
  traffic : Bool
  drained : Bool
  uploads : Nat
  landings : Nat
  quarantine : Bool
  epoch : Nat
  now : Nat
  readers : List Pin

def idle (p : Pause) :=
  !p.traffic && p.drained && decide (p.uploads = 0 ∧ p.landings = 0) && !p.quarantine

def canRetire (p : Pause) (e : Nat) :=
  idle p && decide (p.epoch < maxSQL-1 ∧ e = p.epoch+1 ∧ p.now < maxSQL) &&
    p.readers.all (fun r => decide (r.expires ≤ p.now ∨ e < r.epoch))

theorem exact : canRetire p e = true ↔ idle p = true ∧ p.epoch < maxSQL-1 ∧
    e = p.epoch+1 ∧ p.now < maxSQL ∧ ReapAt (· ∈ p.readers) p.now e := by
  simp only [canRetire,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  simp [ReapAt,Nat.le_iff_lt_or_eq]
  grind

theorem noLive (ok : canRetire p e = true) (reader : r ∈ p.readers) (prior : r.epoch ≤ p.epoch) :
    r.expires ≤ p.now := by
  obtain ⟨_,_,eq,_,clear⟩ := exact.mp ok
  have := clear r reader
  omega

-- At pre-state e the RFC COALESCE fallback e+1 is the very epoch
-- being allocated. At post-state e+1, the inequality is strict.
def emptyGuard (storage retired : Nat) := decide (retired < storage+1)

theorem timing (ok : canRetire p e = true) :
    emptyGuard p.epoch e = false ∧ emptyGuard e e = true ∧ e < maxSQL := by
  obtain ⟨_,cap,rfl,_⟩ := exact.mp ok
  simp [emptyGuard,maxSQL] at *
  omega

theorem lastEpoch : maxSQL-1 < maxSQL ∧ ¬ maxSQL-1 + 1 < maxSQL := by decide

def covered (inside : CutCoverage.Contents) (catalog : Pack → Prop) (required : Nat → Prop) :=
  ∀ item, required item → ∃ k, catalog k ∧ inside k item

def inventory (s : JournalProjection.State) (retired fresh : List Pack) (p : Pack) :=
  (s.packs p ∧ p ∉ retired) ∨ p ∈ fresh

theorem seed (old : covered inside active required) (added : Pack → Prop) :
    covered inside (fun k => active k ∨ added k) required := by
  intro b hit
  obtain ⟨k,old,has⟩ := old b hit
  exact ⟨k,.inl old,has⟩

theorem verify (full : covered inside (inventory s retired fresh) required)
    (disjoint : ∀ k ∈ fresh, k ∉ retired) :
    CutCoverage.guard inside additions s required (.replacePacks retired fresh) := by
  refine ⟨disjoint,?_⟩
  intro item needs all
  obtain ⟨k,old|added,has⟩ := full item needs
  · exact False.elim (old.2 (all k old.1 has))
  · exact ⟨k,added,has⟩

-- Each active, unexpired seal and each restore hold contributes roots.
-- A root need not be visible on a current branch to remain mandatory.
structure Roots where
  permanent : Nat → Prop
  expires : Nat → Nat
  held : Nat → Prop
  members : Nat → Nat → Prop

def needs (r : Roots) (now b : Nat) :=
  r.permanent b ∨ ∃ cut, (now < r.expires cut ∨ r.held cut) ∧ r.members cut b

theorem replay {suffix : List JournalProjection.Entry} {p : Pause} (paused : canRetire p e = true)
    (before : CutCoverage.sufficient inside (needs r p.now) s)
    (full : covered inside (inventory s retired fresh) (needs r p.now))
    (disjoint : ∀ k ∈ fresh, k ∉ retired)
    (later : CutCoverage.Verified inside additions (step s (.replacePacks retired fresh))
      (needs r p.now) suffix) :
    idle p = true ∧ ∀ b, needs r p.now b →
      ∃ k, (project (step s (.replacePacks retired fresh)) suffix).packs k ∧ inside k b := by
  have after : CutCoverage.sufficient inside (needs r p.now) (step s (.replacePacks retired fresh)) :=
    CutCoverage.one before (verify (additions := additions) full disjoint)
  refine ⟨(exact.mp paused).1,?_⟩
  intro b required
  exact CutCoverage.replay after later _ (CutCoverage.retained additions required _)

theorem holdRefuses {cut : Nat} (held : r.held cut) (member : r.members cut b)
    (absent : ∀ k, inventory s retired fresh k → ¬inside k b) :
    ¬covered inside (inventory s retired fresh) (needs r now) := by
  intro full
  obtain ⟨k,hit,present⟩ := full b (.inr ⟨cut,.inr held,member⟩)
  exact absent k hit present

#print axioms exact
#print axioms noLive
#print axioms timing
#print axioms lastEpoch
#print axioms seed
#print axioms verify
#print axioms replay
#print axioms holdRefuses
end Wvn.Maintenance
