import Queue
/- §7.2. Discover dependencies from the approved base in the complete
   unlanded Evolog index. Consume a topological queue exactly once.
   Missing parents, ambiguous ownership, duplicates and cycles fail
   the finite admission check. The index is scoped to one Repository. -/
namespace Wvn.QueueDependencies
open Graph

structure Owner where
  change : Nat
  revision : Nat
  landed : Bool
  deriving DecidableEq

structure Entry where
  change : Nat
  approvedBase : Nat
  parent : Option Nat
  deriving DecidableEq

def owners (logs : List Owner) (base : Nat) :=
  (logs.filter fun o => !o.landed && decide (o.revision = base)).map Owner.change

theorem exactOwner :
    c ∈ owners logs base ↔ ∃ o ∈ logs, o.change = c ∧ o.landed = false ∧ o.revision = base := by
  simp [owners]
  grind

def agrees (logs : List Owner) (x : Entry) :=
  let ids := owners logs x.approvedBase
  match x.parent with
  | none => decide (ids = [])
  | some p => decide (p ∈ ids ∧ ∀ q ∈ ids, q = p)

theorem agree (yes : agrees logs x = true) :
    x.parent = some p ↔ p ∈ owners logs x.approvedBase := by
  unfold agrees at yes
  cases h : x.parent with
  | none => simp [h] at yes; simp [yes]
  | some q =>
    simp [h] at yes
    exact ⟨fun eq => Option.some.inj eq ▸ yes.1,fun mem => congrArg some (yes.2 p mem).symm⟩

def ready (logs : List Owner) (done : List Nat) : List Entry → Bool
  | [] => true
  | x :: xs =>
    agrees logs x && decide (x.change ∉ done) &&
      x.parent.toList.all (fun p => decide (p ∈ done)) &&
      ready logs (x.change::done) xs

def mark (failed : Nat) (blocked : List Nat) (x : Entry) :=
  if x.change = failed ∨ ∃ p ∈ x.parent.toList, p ∈ blocked then x.change :: blocked else blocked

def cascade (logs : List Owner) (xs : List Entry) (failed : Nat) :=
  if ready logs [] xs then some (xs.foldl (mark failed) []) else none

def dependency (logs : List Owner) (xs : List Entry) (c p : Nat) :=
  ∃ x ∈ xs, x.change = c ∧ p ∈ owners logs x.approvedBase

variable {logs : List Owner} {xs : List Entry} {edge : Nat → Nat → Prop} {failed : Nat}

theorem checked (ok : ready logs done xs = true) :
    (xs.map Entry.change).Nodup ∧ (∀ c ∈ xs.map Entry.change, c ∉ done) ∧
    ∀ x ∈ xs, agrees logs x = true := by
  induction xs generalizing done with
  | nil => simp
  | cons h xs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨one,unused⟩,_⟩,rest⟩ := ok
    obtain ⟨unique,prior,all⟩ := ih rest
    refine ⟨List.nodup_cons.mpr ⟨fun m => prior _ m (.head _),unique⟩,?_,?_⟩
    · intro c mem
      rcases List.mem_cons.mp mem with rfl|hit
      · exact unused
      · exact fun known => prior c hit (.tail _ known)
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|hit
      · exact one
      · exact all x hit

theorem uniqueOwner {a b : Entry} (unique : (xs.map Entry.change).Nodup)
    (left : a ∈ xs) (right : b ∈ xs) (eq : a.change = b.change) : a = b := by
  induction xs with
  | nil => simp at left
  | cons h xs ih =>
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with rfl|prior <;> rcases List.mem_cons.mp right with rfl|later
    · rfl
    · exact False.elim (unused (eq.symm ▸ List.mem_map_of_mem later))
    · exact False.elim (unused (eq ▸ List.mem_map_of_mem prior))
    · exact ih tail prior later

theorem parent (ok : ready logs [] xs = true) (mem : x ∈ xs) :
    edge = dependency logs xs → ∀ p, edge x.change p ↔ x.parent = some p := by
  rintro rfl p
  have ⟨unique,_,all⟩ := checked ok
  constructor
  · rintro ⟨other,old,eq,hit⟩
    have same := uniqueOwner unique old mem eq
    subst other
    exact (agree (all x mem)).mpr hit
  · exact fun hit => ⟨x,mem,rfl,(agree (all x mem)).mp hit⟩

theorem path {x z : Nat} (h : Reach edge x z) :
    x = z ∨ ∃ y, edge x y ∧ Reach edge y z := by
  induction h with
  | root => exact .inl rfl
  | edge _ step ih =>
    rcases ih with rfl|⟨y,hit,tail⟩
    · exact .inr ⟨_,step,.root⟩
    · exact .inr ⟨y,hit,.edge tail step⟩

def Correct (edge : Nat → Nat → Prop) (failed : Nat) (done blocked : List Nat) :=
  ∀ c, c ∈ blocked ↔ c ∈ done ∧ Reach edge c failed

theorem advance (exactEdge : ∀ p, edge x.change p ↔ x.parent = some p)
    (earlier : ∀ p ∈ x.parent.toList, p ∈ done)
    (prior : Correct edge failed done blocked) :
    Correct edge failed (x.change::done) (mark failed blocked x) := by
  have extension : (x.change = failed ∨ ∃ p ∈ x.parent.toList, p ∈ blocked) ↔
      Reach edge x.change failed := by
    constructor
    · rintro (eq | ⟨p,hit,linked⟩)
      · rw [eq]; exact .root
      · exact Graph.trans (.edge .root ((exactEdge p).mpr (by simpa using hit)))
          ((prior p).mp linked).2
    · intro h
      rcases path h with stop|⟨p,first,tail⟩
      · exact .inl stop
      · have member : p ∈ x.parent.toList := by simpa using (exactEdge p).mp first
        exact .inr ⟨p,member,(prior p).mpr ⟨earlier _ member,tail⟩⟩
  intro c
  unfold mark
  split
  · rename_i yes
    have := extension.mp yes
    simp only [List.mem_cons,prior c]
    grind
  · rename_i no
    have := mt extension.mpr no
    simp only [List.mem_cons,prior c]
    grind

theorem loop (ok : ready logs done xs = true)
    (edges : ∀ x ∈ xs, ∀ p, edge x.change p ↔ x.parent = some p)
    (prior : Correct edge failed done blocked) :
    Correct edge failed (done ++ xs.map Entry.change) (xs.foldl (mark failed) blocked) := by
  induction xs generalizing done blocked with
  | nil => simpa
  | cons h xs ih =>
    simp only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    have run := ih ok.2 (fun x mem => edges x (.tail _ mem))
      (advance (edges h (.head _)) ok.1.2 prior)
    intro c
    simpa [List.mem_append,or_left_comm,or_assoc,or_comm] using run c

theorem distinctLoop (ok : ready logs done xs = true) (distinct : blocked.Nodup)
    (earlier : ∀ i ∈ blocked, i ∈ done) : (xs.foldl (mark failed) blocked).Nodup := by
  induction xs generalizing done blocked with
  | nil => exact distinct
  | cons h xs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.foldl_cons,mark]
    split
    · have unused := fun mem => ok.1.1.2 (earlier h.change mem)
      apply ih ok.2 (List.nodup_cons.mpr ⟨unused,distinct⟩)
      intro i hit
      rcases List.mem_cons.mp hit with rfl|prior
      · exact .head _
      · exact .tail _ (earlier _ prior)
    · exact ih ok.2 distinct fun i old => .tail _ (earlier i old)

theorem distinct (done : cascade logs xs failed = some blocked) : blocked.Nodup := by
  unfold cascade at done
  split at done
  · rename_i ok
    cases done
    exact distinctLoop ok (by simp) (by simp)
  · contradiction

theorem exact (done : cascade logs xs failed = some blocked) :
    ∀ id, id ∈ blocked ↔ id ∈ xs.map Entry.change ∧ Reach (dependency logs xs) id failed := by
  unfold cascade at done
  split at done
  · rename_i ok
    cases done
    have h := loop (edge := dependency logs xs) (failed := failed) (blocked := []) ok
      (fun x mem => parent ok mem rfl) (by simp [Correct])
    simpa [Correct] using h
  · contradiction

theorem derived {unlanded : Nat → Prop} {log : Nat → Evolog.Log Nat} (ok : ready logs [] xs = true) (mem : x ∈ xs)
    (index : ∀ c r, c ∈ owners logs r ↔ unlanded c ∧ (log c : Evolog.Log Nat).known r)
    (candidate : Window.Candidate) (same : candidate.parentChange = x.parent)
    (base : candidate.facts.base candidate.approval = x.approvedBase) :
    candidate.parentChange = some p ↔
      unlanded p ∧ (log p : Evolog.Log Nat).known (candidate.facts.base candidate.approval) := by
  rw [same,base,agree ((checked ok).2.2 x mem),index]

#print axioms exactOwner
#print axioms agree
#print axioms checked
#print axioms uniqueOwner
#print axioms parent
#print axioms path
#print axioms advance
#print axioms loop
#print axioms distinctLoop
#print axioms distinct
#print axioms exact
#print axioms derived
end Wvn.QueueDependencies
