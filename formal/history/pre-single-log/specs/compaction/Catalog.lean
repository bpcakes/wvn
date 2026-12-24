import Closure
/- §3.1. Projection at the serialized decisions. All off-lock steps
   stutter here. Active storage and the contents relation are linked to
   the physical transitions in StorageSafety.lean. Pins here are additional
   retained member requirements. Swap and mark are offline maintenance
   only. Online Service.Action permits additions and excludes swaps. -/
namespace Wvn.Index
open Wvn.Graph
variable {M P : Type}

structure View (M P : Type) where
  roots : M → Prop
  active : P → Prop
  pins : M → Prop
  job : Option Nat
  target : P → Prop
  marked : M → Prop
  rescued : M → Prop

def Has (inside : P → M → Prop) (active : P → Prop) (b : M) :=
  ∃ p, active p ∧ inside p b

def outside (v : View M P) (p : P) := v.active p ∧ ¬v.target p

def extend (v : View M P) (packs : P → Prop) (p : P) := v.active p ∨ packs p

def mark (v : View M P) (child : M → M → Prop) (inside : P → M → Prop)
    (id : Nat) (t : P → Prop) : View M P :=
  { v with job := some id, target := t, rescued := fun _ => False
           marked := fun b => (From child v.roots b ∨ v.pins b) ∧ Has inside t b }

def publish (v : View M P) (child : M → M → Prop) (inside : P → M → Prop)
    (base : M → Prop) (r : M) (added : P → Prop) (remaining : M → Prop) : View M P :=
  { v with roots := fun b => v.roots b ∨ b = r
           active := extend v added
           pins := remaining
           rescued := fun b => v.rescued b ∨
             (v.job ≠ none ∧ Visit child base r b ∧
              ¬ Has inside (fun p => extend v added p ∧ ¬v.target p) b) }

def stop (v : View M P) : View M P :=
  { v with job := none, target := fun _ => False
           marked := fun _ => False, rescued := fun _ => False }

def swap (v : View M P) (staged : P → Prop) : View M P :=
  { stop v with active := fun p => extend v staged p ∧ ¬ v.target p }

-- Uploaded is computed from actual staged indexes, not a worker-supplied
-- list of desired members. The final validation always uses current pins.
def Missing (inside : P → M → Prop) (v : View M P) (staged : P → Prop) (b : M) :=
  (v.rescued b ∨ v.pins b) ∧ ¬ Has inside (outside v) b ∧ ¬ Has inside staged b

structure ValidSwap (inside : P → M → Prop) (v : View M P)
    (id : Nat) (staged : P → Prop) : Prop where
  owner : v.job = some id
  distinct : ∀ p, staged p → ¬v.target p
  main : ∀ b, v.marked b → Has inside staged b
  current : ∀ b, ¬ Missing inside v staged b

structure Safe (child : M → M → Prop) (inside : P → M → Prop) (v : View M P) : Prop where
  live : ∀ b, From child v.roots b → Has inside v.active b
  reuse : ∀ b, v.pins b → Has inside v.active b
  plan : ∀ id, v.job = some id → ∀ b, From child v.roots b →
    Has inside (outside v) b ∨ v.marked b ∨ v.rescued b

variable {child : M → M → Prop} {inside : P → M → Prop} {v w : View M P}

theorem markedSafe (s : Safe child inside v) (id : Nat) (t : P → Prop) :
    Safe child inside (mark v child inside id t) := by
  refine ⟨s.live, s.reuse, ?_⟩
  intro _ _ b hb
  obtain ⟨p, hp, stores⟩ := s.live b hb
  by_cases doomed : t p
  · exact .inr (.inl ⟨.inl hb, p, doomed, stores⟩)
  · exact .inl ⟨p, ⟨hp, doomed⟩, stores⟩

theorem publishedSafe (s : Safe child inside v) {base : M → Prop} {r : M}
    {added : P → Prop} {remaining : M → Prop}
    (sub : ∀ b, base b → v.roots b) (dropPins : ∀ b, remaining b → v.pins b)
    (delta : ∀ b, Visit child base r b → Has inside (extend v added) b) :
    Safe child inside (publish v child inside base r added remaining) := by
  have split : ∀ b, From child (publish v child inside base r added remaining).roots b →
      From child v.roots b ∨ Visit child base r b := by
    rintro b ⟨t, old | eq, path⟩
    · exact .inl ⟨t, old, path⟩
    · subst t
      exact partition sub path
  constructor
  · intro b hb
    rcases split b hb with old | new
    · obtain ⟨p, hp, h⟩ := s.live b old
      exact ⟨p, .inl hp, h⟩
    · exact delta b new
  · intro b hb
    obtain ⟨p, hp, h⟩ := s.reuse b (dropPins b hb)
    exact ⟨p, .inl hp, h⟩
  · intro id running b hb
    rcases split b hb with old | new
    · rcases s.plan id running b old with ⟨p, ⟨hp, no⟩, h⟩ | markHit | rescued
      · exact .inl ⟨p, ⟨.inl hp, no⟩, h⟩
      · exact .inr (.inl markHit)
      · exact .inr (.inr (.inl rescued))
    · by_cases survives : Has inside (fun p => extend v added p ∧ ¬v.target p) b
      · exact .inl survives
      · have job : v.job = some id := running
        exact .inr (.inr (.inr ⟨by simp [job], new, survives⟩))

theorem swappedSafe (s : Safe child inside v) {id : Nat} {staged : P → Prop}
    (ok : ValidSwap inside v id staged) : Safe child inside (swap v staged) := by
  have keep : ∀ b, Has inside (outside v) b → Has inside (swap v staged).active b := by
    rintro b ⟨p, ⟨old, survivor⟩, stored⟩
    exact ⟨p, ⟨.inl old, survivor⟩, stored⟩
  have add : ∀ b, Has inside staged b → Has inside (swap v staged).active b := by
    rintro b ⟨p, new, stored⟩
    exact ⟨p, ⟨.inr new, ok.distinct p new⟩, stored⟩
  have rescue : ∀ b, v.rescued b ∨ v.pins b → Has inside (swap v staged).active b := by
    intro b must
    by_cases h : Has inside (outside v) b
    · exact keep b h
    · exact add b (Classical.byContradiction fun none => ok.current b ⟨must, h, none⟩)
  constructor
  · intro b hb
    rcases s.plan id ok.owner b hb with survived | marked | saved
    · exact keep b survived
    · exact add b (ok.main b marked)
    · exact rescue b (.inl saved)
  · exact fun b h => rescue b (.inr h)
  · intro id he
    cases he

inductive Action (child : M → M → Prop) (inside : P → M → Prop) :
    View M P → View M P → Prop where
  | hold (v) : Action child inside v v
  | beginPlan {v : View M P} (id : Nat) (t : P → Prop) (idle : v.job = none)
      (active : ∀ p, t p → v.active p) :
      Action child inside v (mark v child inside id t)
  | seed {v : View M P} (added : P → Prop) (idle : v.job = none) :
      Action child inside v {v with active := extend v added}
  | commit {v : View M P} (base : M → Prop) (r : M) (added : P → Prop) (remaining : M → Prop)
      (sub : ∀ b, base b → v.roots b) (dropPins : ∀ b, remaining b → v.pins b)
      (delta : ∀ b, Visit child base r b → Has inside (extend v added) b) :
      Action child inside v (publish v child inside base r added remaining)
  | abort {v : View M P} (id : Nat) (owner : v.job = some id) : Action child inside v (stop v)
  | finish {v : View M P} (id : Nat) (staged : P → Prop) (ok : ValidSwap inside v id staged) :
      Action child inside v (swap v staged)
  | expire {v : View M P} (subset : M → Prop) (onlyDrop : ∀ r, subset r → v.roots r) :
      Action child inside v { v with roots := subset }

theorem preserves (s : Safe child inside v) (step : Action child inside v w) :
    Safe child inside w := by
  cases step with
  | hold => exact s
  | beginPlan id t _ _ => exact markedSafe s id t
  | commit _ _ _ _ sub drop checked => exact publishedSafe s sub drop checked
  | seed added idle =>
    have keep : ∀ b, Has inside v.active b → Has inside (extend v added) b := by
      rintro b ⟨k,old,hit⟩
      exact ⟨k,.inl old,hit⟩
    refine ⟨fun b h => keep b (s.live b h),fun b h => keep b (s.reuse b h),?_⟩
    intro id h
    change v.job = some id at h
    simp [idle] at h
  | abort => exact ⟨s.live, s.reuse, by intro id he; cases he⟩
  | finish _ _ ok => exact swappedSafe s ok
  | expire subset onlyDrop =>
    have inc : ∀ b, From child subset b → From child v.roots b :=
      fun _ ⟨r, hr, path⟩ => ⟨r, onlyDrop r hr, path⟩
    exact ⟨fun b hb => s.live b (inc b hb), s.reuse,
      fun i hi b hb => s.plan i hi b (inc b hb)⟩

#print axioms markedSafe
#print axioms publishedSafe
#print axioms swappedSafe
#print axioms preserves
end Wvn.Index
