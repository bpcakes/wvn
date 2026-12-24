/-
Offline maintenance stress case in §3.1. A Compaction plan chooses a fixed set of Packs. Only its swap
can remove locations. Member ranges over the entire published closure,
including Trees, Blobs, chunk manifests and physical chunks.
-/
namespace Wvn
variable {Member Pack : Type}

structure Catalog (Member Pack : Type) where
  live : Member → Prop
  loc : Member → Pack → Prop
  rescued : Member → Prop

def Readable (s : Catalog Member Pack) : Prop :=
  ∀ b, s.live b → ∃ p, s.loc b p

def Survives (loc : Member → Pack → Prop) (retire : Pack → Prop) (b : Member) : Prop :=
  ∃ p, loc b p ∧ ¬ retire p

def Marked (initial : Catalog Member Pack) (retire : Pack → Prop) (b : Member) : Prop :=
  initial.live b ∧ ∃ p, initial.loc b p ∧ retire p

def extend (s : Catalog Member Pack) (add : Member → Pack → Prop) (b : Member) (p : Pack) :=
  s.loc b p ∨ add b p

def publish (s : Catalog Member Pack) (retire : Pack → Prop)
    (roots : Member → Prop) (add : Member → Pack → Prop) : Catalog Member Pack where
  live b := s.live b ∨ roots b
  loc := extend s add
  rescued b := s.rescued b ∨ (roots b ∧ ¬ Survives (extend s add) retire b)

-- The final index independently records every publication obligation.
inductive During (initial : Catalog Member Pack) (retire : Pack → Prop) :
    Catalog Member Pack → (Member → Prop) → Prop where
  | start : During initial retire initial (fun _ => False)
  | step {s seen} (prior : During initial retire s seen) (roots : Member → Prop)
      (add : Member → Pack → Prop)
      (closed : ∀ b, roots b → ∃ p, extend s add b p) :
      During initial retire (publish s retire roots add) (fun b => seen b ∨ roots b)

variable {initial s : Catalog Member Pack} {retire : Pack → Prop} {seen : Member → Prop}

theorem abortReadable (safe : Readable initial) (hist : During initial retire s seen) :
    Readable s := by
  induction hist with
  | start => exact safe
  | step prior roots add closed ih =>
    intro b hb
    cases hb with
    | inl old =>
      obtain ⟨p, hp⟩ := ih b old
      exact ⟨p, Or.inl hp⟩
    | inr new => exact closed b new

theorem coverage (safe : Readable initial) (hist : During initial retire s seen) :
    ∀ b, s.live b →
      Survives s.loc retire b ∨ Marked initial retire b ∨ s.rescued b := by
  induction hist with
  | start =>
    intro b hb
    obtain ⟨p, hp⟩ := safe b hb
    by_cases h : retire p
    · exact Or.inr (Or.inl ⟨hb, p, hp, h⟩)
    · exact Or.inl ⟨p, hp, h⟩
  | @step prev _ prior roots add closed ih =>
    intro b hb
    cases hb with
    | inl old =>
      rcases ih b old with ⟨p, hp, kept⟩ | marked | saved
      · exact Or.inl ⟨p, Or.inl hp, kept⟩
      · exact Or.inr (Or.inl marked)
      · exact Or.inr (Or.inr (Or.inl saved))
    | inr new =>
      by_cases h : Survives (extend prev add) retire b
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨new, h⟩))

-- Fresh locations are verified active outputs of copying or rescue.
def swap (s : Catalog Member Pack) (retire : Pack → Prop)
    (fresh : Member → Pack → Prop) : Catalog Member Pack where
  live := s.live
  loc b p := (s.loc b p ∨ fresh b p) ∧ ¬ retire p
  rescued _ := False

-- A later upload can provide a surviving copy of a rescued member.
-- In that case the swap needs no additional companion copy for it.
theorem swapReadable (safe : Readable initial) (hist : During initial retire s seen)
    (fresh : Member → Pack → Prop)
    (copied : ∀ b, Marked initial retire b → Survives fresh retire b)
    (saved : ∀ b, s.rescued b → Survives (extend s fresh) retire b) :
    Readable (swap s retire fresh) := by
  intro b hb
  rcases coverage safe hist b hb with ⟨p, hp, kept⟩ | marked | rescued
  · exact ⟨p, Or.inl hp, kept⟩
  · obtain ⟨p, hp, kept⟩ := copied b marked
    exact ⟨p, Or.inr hp, kept⟩
  · exact saved b rescued

def abort (s : Catalog Member Pack) : Catalog Member Pack :=
  { s with rescued := fun _ => False }

-- A Compaction plan finishes before the next chooses its Packs. Publications
-- between plans can be represented with an empty retirement set.
inductive Plans (initial : Catalog Member Pack) : Catalog Member Pack → (Member → Prop) → Prop where
  | start : Plans initial initial (fun _ => False)
  | aborted {before after retire previous added} (prior : Plans initial before previous)
      (pubs : During before retire after added) :
      Plans initial (abort after) (fun b => previous b ∨ added b)
  | swapped {before after retire previous added} (prior : Plans initial before previous)
      (pubs : During before retire after added) (fresh : Member → Pack → Prop)
      (copied : ∀ b, Marked before retire b → Survives fresh retire b)
      (saved : ∀ b, after.rescued b → Survives (extend after fresh) retire b) :
      Plans initial (swap after retire fresh) (fun b => previous b ∨ added b)

theorem livePreserved (hist : During initial retire s seen) :
    ∀ b, initial.live b ∨ seen b → s.live b := by
  induction hist with
  | start => exact fun _ h => h.elim id False.elim
  | step prior roots add closed ih =>
    intro b hb
    rcases hb with old | priorPub | justPublished
    · exact Or.inl (ih b (Or.inl old))
    · exact Or.inl (ih b (Or.inr priorPub))
    · exact Or.inr justPublished

theorem composeLive {before : Catalog Member Pack} {previous : Member → Prop}
    (kept : ∀ b, initial.live b ∨ previous b → before.live b)
    (pubs : During before retire s seen) :
    ∀ b, initial.live b ∨ previous b ∨ seen b → s.live b := by
  intro b hb
  apply livePreserved pubs
  rcases hb with old | priorPub | added
  · exact Or.inl (kept b (Or.inl old))
  · exact Or.inl (kept b (Or.inr priorPub))
  · exact Or.inr added

theorem plansReadable (safe : Readable initial) (hist : Plans initial s seen) :
    Readable s ∧ ∀ b, initial.live b ∨ seen b → s.live b := by
  induction hist with
  | start => exact ⟨safe, fun _ h => h.elim id False.elim⟩
  | aborted prior pubs ih =>
    have readable := abortReadable ih.1 pubs
    have kept := composeLive ih.2 pubs
    exact ⟨readable, kept⟩
  | swapped prior pubs fresh copied saved ih =>
    have kept := composeLive ih.2 pubs
    exact ⟨swapReadable ih.1 pubs fresh copied saved, kept⟩

#print axioms coverage
#print axioms livePreserved
#print axioms composeLive
#print axioms abortReadable
#print axioms swapReadable
#print axioms plansReadable
end Wvn
