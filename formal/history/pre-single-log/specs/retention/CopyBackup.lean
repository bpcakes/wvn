import StorageSafety
/- §3.1 file-copy path. A partial set of verified bytes is private. Each
   completed copy records both authoritative renewal checks. The bytes
   can be copied in any order, with repeated attempts and arbitrary gaps.
-/
namespace Wvn.Copy
open Store Index Graph
variable {M P B : Type}

structure Progress (P B : Type) where
  copied : P → Option B
  now : Nat
  deadline : Nat

def initial (start expiry : Nat) : Progress P B :=
  ⟨fun _ => none,start,expiry⟩

open Classical in
noncomputable def add (s : Progress P B) (p : P) (data : B) (finished expiry : Nat) :
    Progress P B :=
  ⟨fun k => if k = p then some data else s.copied k, finished, expiry⟩

-- A lapsed pin can never be used to certify a successful copy.
structure Window (s : Progress P B) (before during after renew expire : Nat) : Prop where
  ordered : s.now ≤ before ∧ before ≤ during ∧ during ≤ after
  pre : before < s.deadline
  post : after < renew
  next : after < expire

theorem continuous {s : Progress P B} {b c a r e : Nat} (ok : Window s b c a r e)
    (t : Nat) (inside : s.now ≤ t ∧ t ≤ a) : t < s.deadline ∨ (b ≤ t ∧ t < r) := by
  by_cases early : t ≤ b
  · exact .inl (Nat.lt_of_le_of_lt early ok.pre)
  · exact .inr ⟨Nat.le_of_not_ge early,Nat.lt_of_le_of_lt inside.2 ok.post⟩

-- valid p b abstracts the actual footer and content verification. Its
-- soundness is an explicit premise of the independent-copy theorem.
inductive Copies (image : Image M P) (valid : P → B → Prop) :
    Progress P B → Prop where
  | start (t e : Nat) (ok : t < e) : Copies image valid (initial t e)
  | copy {s : Progress P B} {b c a r e : Nat} (prior : Copies image valid s)
      (p : P) (included : image.packs p) (bytes : B) (verified : valid p bytes)
      (times : Window s b c a r e) :
      Copies image valid (add s p bytes a e)

variable {s : Progress P B} {image : Image M P} {valid : P → B → Prop}

theorem exactCopies (h : Copies image valid s) :
    s.now < s.deadline ∧
    ∀ p b, s.copied p = some b → image.packs p ∧ valid p b := by
  induction h with
  | start _ _ ok => exact ⟨ok,by simp [initial]⟩
  | copy _ p included data verified times ih =>
    refine ⟨times.next,?_⟩
    intro k b hit
    by_cases same : k = p
    · subst k
      have eq : data = b := by simpa [add] using hit
      exact ⟨included,eq ▸ verified⟩
    · exact ih.2 k b (by simpa [add,same] using hit)

def Final (image : Image M P) (s : Progress P B) :=
  ∀ p, image.packs p → ∃ b, s.copied p = some b

theorem standalone {child : M → M → Prop} {inside : P → M → Prop}
    (cut : Complete child inside image) (run : Copies image valid s)
    (done : Final image s) (source : P → B) (sound : ∀ p b, valid p b → b = source p) :
    (∀ p, image.packs p ↔ s.copied p = some (source p)) ∧
    ∀ member, From child image.roots member →
      ∃ p, inside p member ∧ s.copied p = some (source p) := by
  have eq : ∀ p, image.packs p ↔ s.copied p = some (source p) := by
    intro p
    constructor
    · intro listed
      obtain ⟨b,h⟩ := done p listed
      exact h.trans (congrArg some (sound p b ((exactCopies run).2 p b h).2))
    · exact fun h => ((exactCopies run).2 p _ h).1
  refine ⟨eq,?_⟩
  intro member live
  obtain ⟨p,h,stored⟩ := cut member live
  exact ⟨p,stored,(eq p).mp h⟩

theorem rejectPartial (p : P) (wanted : image.packs p) (absent : s.copied p = none) :
    ¬ Final image s := by
  intro done
  obtain ⟨b,copy⟩ := done p wanted
  rw [absent] at copy
  contradiction

#print axioms continuous
#print axioms exactCopies
#print axioms standalone
#print axioms rejectPartial
end Wvn.Copy
