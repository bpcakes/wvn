import JournalProjection
import RetentionSafety
/- ReplacePacks is permitted only during offline maintenance.
   §3.1. The verified initial image is one supported cut. A journal entry
   may add obligations from a Landing, Release, retained settlement
   or scope qualification. Offline replacement must preserve the union of the cut closure and all such obligations at that position.
   Member IDs encode Repository and content identity. The physical custody
   check is independent of the purely logical replay. -/
namespace Wvn.CutCoverage
open JournalProjection Store Graph

abbrev Needs := Nat → Prop
abbrev Contents := Pack → Nat → Prop
-- Reconstruct the expected member graph from authenticated descriptors.
-- A recorded list of physical keys cannot define its own correctness.
abbrev ReceiptNeeds := Nat → Nat → Prop
structure Introduced where
  landing : Commit → Needs
  delivery : ReleaseIdentity.Bundle → Needs
  settlement : JobBinding.Origin → ReceiptNeeds
  qualification : QualifiedLanding.Pair → ReceiptNeeds

def extend (add : Introduced) (need : Needs) : Entry → Needs
  | .commitLanding c => fun b => need b ∨ add.landing c b
  | .publishRelease r _ => fun b => need b ∨ add.delivery r b
  | .settleJob o _ _ => fun b => need b ∨ ∃ id, add.settlement o id b
  | .qualifyScope p _ => fun b => need b ∨ ∃ id, add.qualification p id b
  | _ => need

def sufficient (inside : Contents) (need : Needs) (s : State) :=
  ∀ b, need b → Index.Has inside s.packs b

-- Every physical key is Repository-scoped. The record itself must
-- locate the full dependency closure, even on a different backup cut.
def mapped (inside : Contents) (repo : Nat) (keys : List Pack) (need : Needs) :=
  (∀ k ∈ keys, k.1 = repo) ∧ ∀ b, need b → ∃ k ∈ keys, inside k b

def pinned (inside : Contents) (repo : Nat) (pins : ReceiptPacks) (need : ReceiptNeeds) :=
  (∀ id b, (id,b) ∈ pins.refs ↔ need id b) ∧
  mapped inside repo pins.keys (fun b => ∃ id, need id b)

def guard (inside : Contents) (add : Introduced) (s : State) (need : Needs) : Entry → Prop
  | .commitLanding c =>
      ∀ b, add.landing c b → Index.Has inside s.packs b ∨ ∃ k ∈ c.delta, inside k b
  | .publishRelease r resolved => mapped inside r.repo resolved (add.delivery r)
  | .qualifyScope p pins => pinned inside p.version.repo pins (add.qualification p)
  | .settleJob o n pins => matchesOrigin s o n ∧ pinned inside o.repo pins (add.settlement o)
  | .replacePacks drop fresh =>
      (∀ k ∈ fresh, k ∉ drop) ∧
      ∀ b, need b → (∀ k, s.packs k → inside k b → k ∈ drop) → ∃ k ∈ fresh, inside k b
  | _ => True

inductive Verified (inside : Contents) (add : Introduced) : State → Needs → List Entry → Prop where
  | done {s n} : Verified inside add s n []
  | next {s n e more} (checked : guard inside add s n e)
      (tail : Verified inside add (step s e) (extend add n e) more) :
      Verified inside add s n (e :: more)

variable {s : State} {need : Needs} {inside : Contents} {add : Introduced}
variable {e : Entry} {more : List Entry} {b : Nat}

theorem one (old : sufficient inside need s) (checked : guard inside add s need e) :
    sufficient inside (extend add need e) (step s e) := by
  cases e <;> try exact old
  · intro b required
    rcases required with earlier | fresh
    · obtain ⟨k,pack,hit⟩ := old b earlier
      exact ⟨k,.inl pack,hit⟩
    · rcases checked b fresh with ⟨k,pack,hit⟩ | ⟨k,pack,hit⟩
      · exact ⟨k,.inl pack,hit⟩
      · exact ⟨k,.inr pack,hit⟩
  · exact replaceCovers _ _ _ _ _ old checked.1 (fun b h _ => checked.2 b h)
  · simp only [step,extend]
    split <;> exact old
  · intro b required
    rcases required with earlier | fresh
    · obtain ⟨k,pack,hit⟩ := old b earlier
      exact ⟨k,.inl pack,hit⟩
    · obtain ⟨k,pack,hit⟩ := checked.2.2.2 b fresh
      exact ⟨k,.inr ⟨checked.1,pack⟩,hit⟩
  · intro b required
    rcases required with earlier | fresh
    · obtain ⟨k,pack,hit⟩ := old b earlier
      exact ⟨k,.inl pack,hit⟩
    · obtain ⟨k,pack,hit⟩ := checked.2.2 b fresh
      exact ⟨k,.inr pack,hit⟩
  · intro b required
    rcases required with earlier | fresh
    · obtain ⟨k,pack,hit⟩ := old b earlier
      exact ⟨k,.inl pack,hit⟩
    · obtain ⟨k,pack,hit⟩ := checked.2 b fresh
      exact ⟨k,.inr pack,hit⟩

theorem replay (old : sufficient inside need s) (checked : Verified inside add s need more) :
    sufficient inside (more.foldl (extend add) need) (project s more) := by
  induction checked with
  | done => exact old
  | next ok _ ih => exact ih (one old ok)

theorem retained (add : Introduced) (prior : need b) (more : List Entry) :
    more.foldl (extend add) need b := by
  induction more generalizing need with
  | nil => exact prior
  | cons e tail ih =>
    apply ih (need := extend add need e)
    cases e <;> first | exact prior | exact .inl prior

theorem receiptRetained (present : s.receiptPins repo rid b) (later : List Entry) :
    (project s later).receiptPins repo rid b := by
  induction later generalizing s with
  | nil => exact present
  | cons e more ih =>
    apply ih
    cases e <;> try exact present
    all_goals try exact Or.inl present
    simp only [step]
    split <;> exact present

theorem releaseRetained (present : s.releasePins repo rid b) (later : List Entry) :
    (project s later).releasePins repo rid b := by
  induction later generalizing s with
  | nil => exact present
  | cons e more ih =>
    apply ih
    cases e <;> try exact present
    all_goals try exact Or.inl present
    simp only [step]
    split <;> exact present

variable {pins : ReceiptPacks}

theorem qualificationReplay (old : sufficient inside need s)
    (log : Verified inside add s need (.qualifyScope pair pins :: more))
    (fresh : add.qualification pair rid b) :
    let db := project s (.qualifyScope pair pins :: more)
    db.receiptPins pair.version.repo rid b ∧ Index.Has inside db.packs b := by
  have final := replay old log
  cases log with
  | next checked _ =>
    have pin : (step s (.qualifyScope pair pins)).receiptPins pair.version.repo rid b :=
      .inr ⟨rfl,(checked.1 _ _).mpr fresh⟩
    exact ⟨receiptRetained pin more,final _ (retained add
      (need := extend add need (.qualifyScope pair pins)) (.inr ⟨rid,fresh⟩) more)⟩

theorem settlementReplay (old : sufficient inside need s)
    (log : Verified inside add s need (.settleJob o n pins :: more))
    (fresh : add.settlement o rid b) :
    let db := project s (.settleJob o n pins :: more)
    db.receiptPins o.repo rid b ∧ Index.Has inside db.packs b := by
  have final := replay old log
  cases log with
  | next checked _ =>
    have pin : (step s (.settleJob o n pins)).receiptPins o.repo rid b :=
      .inr ⟨checked.1,rfl,(checked.2.1 _ _).mpr fresh⟩
    exact ⟨receiptRetained pin more,final _ (retained add
      (need := extend add need (.settleJob o n pins)) (.inr ⟨rid,fresh⟩) more)⟩

theorem missingMember (required : need b) (absent : ∀ k ∈ ks, ¬ inside k b) :
    ¬mapped inside repo ks need := by
  intro valid
  obtain ⟨k,member,found⟩ := valid.2 b required
  exact absent k member found

theorem supportedCut {child : Nat → Nat → Prop}
    {world : World Nat Pack} {image : Image Nat Pack}
    (history : History child inside world) (kept : world.retained image)
    (start : s.packs = image.packs)
    (checked : Verified inside add s (From child image.roots) more)
    (custody : ∀ k, (project s more).packs k → world.bytes k ∧ ¬world.deleting k) :
    let installed := restore world ⟨image.roots,(project s more).packs⟩
    ∀ x, From child image.roots x → ReadableAt inside installed x := by
  have before : sufficient inside (From child image.roots) s := by
    unfold sufficient
    rw [start]
    exact (allHistories history).cuts _ kept
  intro installed x original
  obtain ⟨k,pack,hit⟩ := replay before checked x (retained add original more)
  exact ⟨k,pack,hit,custody k pack⟩

-- The old bytes can survive under their backup pin while replay discards
-- the only key naming member 2. The current root set contains only 1.
def p : Pack := (0,1)
def q : Pack := (0,2)
def cut : State := {packs := fun k => k = p}
def both : Needs := fun b => b = 1 ∨ b = 2
def current : Needs := fun b => b = 1
def index : Contents := fun k b => (k = p ∧ both b) ∨ (k = q ∧ b = 1)
def swap := Entry.replacePacks [p] [q]

theorem earlierMember (add : Introduced) :
    sufficient index both cut ∧ guard index add cut current swap ∧
    ¬sufficient index both (step cut swap) ∧ ¬guard index add cut both swap := by
  have before : sufficient index both cut := fun _ h => ⟨p,rfl,.inl ⟨rfl,h⟩⟩
  have after : ¬sufficient index both (step cut swap) := by
    intro ok
    obtain ⟨k,⟨_,outside⟩,hit⟩ := ok 2 (.inr rfl)
    rcases hit with ⟨rfl,_⟩ | ⟨_,falseEq⟩
    · exact outside (.head _)
    · contradiction
  refine ⟨before,⟨?_,fun _ h _ => ⟨q,.head _,.inr ⟨rfl,h⟩⟩⟩,after,fun ok => after (one before ok)⟩
  simp [p,q]

#print axioms one
#print axioms replay
#print axioms retained
#print axioms receiptRetained
#print axioms releaseRetained
#print axioms qualificationReplay
#print axioms settlementReplay
#print axioms missingMember
#print axioms supportedCut
#print axioms earlierMember
end Wvn.CutCoverage
