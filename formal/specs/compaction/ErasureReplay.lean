import RedactionClosure
import LogReplay

/- PS-MUT-GC-01 and PS-PROJ-04. The journal fences new uses immediately.
   Physical erasure additionally needs a recoverable purge of every old
   incarnation and copy. Acknowledgment requires terminal provider observations. -/
namespace Wvn.ErasureReplay
open RedactionClosure

inductive Copy where
  | pack (k : Nat)
  | checkpoint (len : Nat)
  | cache (id : Nat)
  deriving DecidableEq, Repr

structure Cleanup where
  required : List Copy
  present : List Copy
  receipts : List Copy

def due (s : Cleanup) (k : Copy) := k ∈ s.required ∧ k ∉ s.receipts

def Outstanding (s : Cleanup) := s.required.filter (fun k => !s.receipts.contains k)

def Sound (s : Cleanup) := ∀ k ∈ s.receipts, k ∉ s.present

def done (s : Cleanup) := (Outstanding s).isEmpty

theorem pendingIff : k ∈ Outstanding s ↔ due s k := by
  simp [Outstanding,due]

theorem retained (good : Sound s) (was : k ∈ s.required) (openCopy : k ∈ s.present) :
    k ∈ Outstanding s :=
  pendingIff.mpr ⟨was,fun r => good k r openCopy⟩

theorem erased (good : Sound s) (ack : done s = true) :
    ∀ k ∈ s.required, k ∉ s.present := by
  intro k req present
  have wait := retained good req present
  rw [List.isEmpty_iff.mp ack] at wait
  contradiction

inductive Event where
  | send (k : Copy)
  | observedGone (k : Copy)
  | restart
  | refill (k : Copy)
  deriving DecidableEq

def step (s : Cleanup) : Event → Option Cleanup
  | .restart => some s
  | .send k =>
    if k ∈ s.required then some {s with present := s.present.filter (· != k)} else none
  | .observedGone k =>
    if k ∈ s.required ∧ k ∉ s.present then some {s with receipts := k::s.receipts} else none
  | .refill k =>
    if k ∈ s.required ∨ k ∈ s.receipts then none else some {s with present := k::s.present}

theorem preservation (ok : step s e = some t) (h : Sound s) :
    Sound t ∧ t.required = s.required := by
  cases e with
  | restart => simp [step] at ok; subst t; exact ⟨h,rfl⟩
  | send k =>
    simp [step] at ok
    obtain ⟨_,rfl⟩ := ok
    exact ⟨fun i p q => h i p (List.mem_filter.mp q).1,rfl⟩
  | observedGone k =>
    simp [step] at ok
    obtain ⟨⟨_,gone⟩,rfl⟩ := ok
    refine ⟨?_,rfl⟩
    intro i mem
    rcases List.mem_cons.mp mem with eq | old
    · exact eq.symm ▸ gone
    · exact h i old
  | refill k =>
    simp [step] at ok
    obtain ⟨⟨_,fresh⟩,rfl⟩ := ok
    refine ⟨?_,rfl⟩
    intro i r p
    rcases List.mem_cons.mp p with same | prior
    · exact fresh (same ▸ r)
    · exact h i r prior

theorem recovery (ok : LogReplay.replay step s events = some t) (h : Sound s) :
    Sound t ∧ t.required = s.required := by
  induction events generalizing s with
  | nil => simp [LogReplay.replay] at ok; subst t; exact ⟨h,rfl⟩
  | cons a xs ih =>
    obtain ⟨m,first,tail⟩ := LogReplay.committedPrefixes step s t (before := [a]) (after := xs) ok
    obtain ⟨valid,eq⟩ := preservation (s := s) (e := a) (t := m) first h
    obtain ⟨last,same⟩ := ih tail valid
    exact ⟨last,same.trans eq⟩

theorem acknowledged (ok : LogReplay.replay step s events = some t) (h : Sound s)
    (ack : done t = true) (listed : k ∈ s.required) : k ∉ t.present := by
  have endState := recovery ok h
  exact erased endState.1 ack k (endState.2.symm ▸ listed)

-- The completeness of the inventory cannot be replaced by observing all
-- deletes on a partial list. A checkpoint can persist after Pack removal.
theorem lostCheckpoint :
    let partialView : Cleanup := ⟨[.pack 1],[.checkpoint 3],[.pack 1]⟩
    done partialView = true ∧ Copy.checkpoint 3 ∈ partialView.present := by decide

inductive Lookup where
  | present
  | contentRedacted
  | missing
  deriving DecidableEq

def lookup (catalog : Catalog) (tomb : Tombstones) (m : Member) : Lookup :=
  if m.id ∈ tomb then .contentRedacted
  else if covered catalog tomb 2 m then .present else .missing

theorem absentIsNotErased {m : Member} (unknown : m.id ∉ tomb) :
    lookup catalog tomb m ≠ .contentRedacted := by
  simp [lookup,unknown]
  split <;> simp

theorem trustedLookup (ok : acceptable rows tomb p = true)
    (m : Row) (hit : m ∈ rows) (before : m.member.id ∉ tomb) :
    lookup (after rows p) (p.targets ++ tomb) m.member =
      if m.member.id ∈ p.targets then .contentRedacted else .present := by
  by_cases gone : m.member.id ∈ p.targets
  · simp [lookup,gone]
  · simp [lookup,gone,before,survivor ok m hit gone before]

theorem retiredReference :
    let restored := after pre replace
    restored.all (fun r => r.key != 1) = true ∧
    lookup restored [2] ⟨1,3⟩ = .present ∧ lookup restored [2] ⟨2,3⟩ = .contentRedacted ∧
    lookup restored [] ⟨2,3⟩ = .missing := by decide

#print axioms pendingIff
#print axioms retained
#print axioms erased
#print axioms preservation
#print axioms recovery
#print axioms acknowledged
#print axioms lostCheckpoint
#print axioms absentIsNotErased
#print axioms trustedLookup
#print axioms retiredReference

end Wvn.ErasureReplay
