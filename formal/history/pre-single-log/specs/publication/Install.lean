import Sessions
/- §3.1. Construct the exact per-Pack transitions of one publication and
   one offline maintenance swap. The operation has a globally unique owner ID,
   shared by the staged Packs. Other owners may retain the same keys. -/
namespace Wvn.Install
open Index Store Graph
variable {M P : Type}

def clear (rows : P → Nat → Prop) (added : P → Prop) (owner : Nat) (p : P) : Nat → Prop :=
  fun i => rows p i ∧ (added p → i ≠ owner)

def install (s : World M P) (index : View M P) (added : P → Prop) (owner : Nat) :=
  {s with idx := index, pending := clear s.pending added owner,
          confirmed := clear s.confirmed added owner}

def ready (s : World M P) (added : P → Prop) (owner : Nat) :=
  ∀ p, added p → s.confirmed p owner

variable {s : World M P} {v : View M P} {added : P → Prop} {owner : Nat}
variable {child : M → M → Prop} {inside : P → M → Prop}

theorem isolated (v : View M P) {i : Nat} (other : i ≠ owner) (p : P) :
    ((install s v added owner).pending p i ↔ s.pending p i) ∧
    ((install s v added owner).confirmed p i ↔ s.confirmed p i) := by
  simp [install,clear,other]

theorem moves (verified : ready s added owner)
    (activate : ∀ p, added p → v.active p)
    (survivor : ∀ p, ¬added p → v.active p → s.idx.active p) (p : P) :
    Physical.Move (key s p) (key (install s v added owner) p) := by
  simp only [key,install]
  unfold clear
  by_cases new : added p
  · have step := Physical.Move.activate (c := key s p) owner (verified p new)
    simpa [key,new,activate p new,Physical.release] using step
  · by_cases old : v.active p
    · simpa [key,new,old,survivor p new old] using
        (Physical.Move.hold (key s p))
    · simpa [key,new,old] using (Physical.Move.retire (c := key s p))

theorem swapStep (verified : ready s added owner)
    (valid : ValidSwap inside s.idx owner added) :
    Step child inside s (install s (swap s.idx added) added owner) := by
  refine .normal (.finish _ _ valid) (moves verified ?_ ?_) (fun _ h => .inl h)
  · exact fun p h => ⟨.inr h,valid.distinct p h⟩
  · exact fun _ absent active => active.1.resolve_right absent

def submit (child : M → M → Prop) (inside : P → M → Prop)
    (s : World M P) (r : Session.Row M)
    (root : M) (added : P → Prop) (owner : Nat) :=
  install s (publish s.idx child inside r.base root added s.idx.pins) added owner

variable {l : Session.Ledger M} {r : Session.Row M}
variable {db : Publication.DB} {tree : Nat → M} {x : Publication.Input}

theorem submitStep (before : Joint.Run child inside tree s db)
    (write : (Publication.decide db x).1 ≠ db)
    (actor : Session.Authorized l x.req r)
    (base : ∀ b, r.base b → s.idx.roots b)
    (supplied : ∀ b, Visit child r.base (tree x.req.revision) b →
      Has inside added b ∨ Has inside s.idx.active b)
    (verified : ready s added x.req.session) :
    Joint.Run child inside tree
      (submit child inside s r (tree x.req.revision) added x.req.session)
      (Publication.decide db x).1 := by
  let a := Session.admission actor base added supplied
  refine .write before x write a rfl (moves verified ?_ ?_) rfl
  · exact fun _ h => .inr h
  · exact fun _ absent active => active.resolve_right absent

def seed (s : World M P) (added : P → Prop) (owner : Nat) :=
  install s {s.idx with active := extend s.idx added} added owner

theorem seedStep (verified : ready s added owner) (online : s.idx.job = none) :
    Step child inside s (seed s added owner) := by
  refine .normal (.seed _ online) (moves verified ?_ ?_) (fun _ h => .inl h)
  · exact fun _ h => .inr h
  · exact fun _ absent active => active.resolve_right absent

theorem seedPreserves (s : World M P) (added : P → Prop) (owner : Nat) (p : P)
    (active : s.idx.active p) : (seed s added owner).idx.active p := .inl active

#print axioms isolated
#print axioms moves
#print axioms swapStep
#print axioms submitStep
#print axioms seedStep
#print axioms seedPreserves
end Wvn.Install
