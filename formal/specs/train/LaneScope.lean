import ScopeMaterial
/- PS-MUT-QUE-01. A lane can introduce a previously absent matching
   path. Test each actual write against the other lane's rule language.
   This specializes ScopeStability to selected membership lists. -/
namespace Wvn.LaneScope
open ScopeListing (Path)
open ScopeColumns (includePath)

structure Check where
  strict : Bool
  narrow : Bool
  qualified : Bool
  rules : List String

def selects (c : Check) (p : Path) := includePath (!c.narrow) c.rules p

def eligible (c : Check) (a b : List Path) :=
  c.strict && c.qualified && c.narrow &&
    !(a.any (selects c) && b.any (selects c))

def policy : Path → Bool
  | [".wvn",name] => name.startsWith "policy."
  | _ => false
def independent (maxLanes : Nat) (cs : List Check) (a b : List Path) :=
  decide (2 ≤ maxLanes ∧ maxLanes ≤ 16 ∧ a.any policy = false ∧ b.any policy = false) &&
    a.all (fun p => decide (p ∉ b)) && cs.all (fun c => eligible c a b)

theorem oneLane (ok : independent k cs a b = true) (m : c ∈ cs) :
    c.strict = true ∧ c.qualified = true ∧ c.narrow = true ∧
    ¬ ((∃ p ∈ a, selects c p) ∧ (∃ p ∈ b, selects c p)) := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 c m
  simp [eligible,and_assoc] at yes
  exact ⟨yes.1,yes.2.1,yes.2.2.1,by
    rintro ⟨⟨p,hp,x⟩,⟨q,hq,y⟩⟩
    cases yes.2.2.2 with
    | inl l => simp [l p hp] at x
    | inr r => simp [r q hq] at y⟩

theorem symmetric (ok : independent k cs a b = true) :
    independent k cs b a = true := by
  simp only [independent,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at *
  obtain ⟨⟨⟨lo,hi,x,y⟩,disjoint⟩,all⟩ := ok
  refine ⟨⟨⟨lo,hi,y,x⟩,fun p n m => disjoint p m n⟩,fun c h => ?_⟩
  simpa only [eligible,Bool.and_comm] using all c h

theorem policySolo (ok : independent k cs a b = true) (m : p ∈ a ∨ p ∈ b) :
    policy p = false := by
  simp only [independent,Bool.and_eq_true,decide_eq_true_eq] at ok
  have guard : (a ++ b).any policy = false := by
    rw [List.any_append,ok.1.1.2.2.1,ok.1.1.2.2.2]
    rfl
  rw [← Bool.not_eq_true]
  intro x
  have bad : (a ++ b).any policy = true :=
    List.any_eq_true.mpr ⟨p,List.mem_append.mpr m,x⟩
  simp [guard] at bad

abbrev Tree (α : Type) := Path → Option α

def tracked (a b : Tree α) (writes : List Path) := ∀ p, a p ≠ b p → p ∈ writes

def project (c : Check) (t : Tree α) : Tree α := fun p => if selects c p then t p else none

def lists (c : Check) (t : Tree α) (dir : Path) (name : String) : Prop :=
  ∃ rest value, project c t (dir ++ name :: rest) = some value

theorem stable (ok : independent k cs a b = true) (m : c ∈ cs)
    (selected : ∃ p ∈ a, selects c p) (complete : tracked before after b) :
    project c before = project c after := by
  funext p
  unfold project
  split
  · rename_i h
    exact Classical.byContradiction fun diff =>
      (oneLane ok m).2.2.2 ⟨selected,p,complete _ diff,h⟩
  · rfl

theorem listing (ok : independent k cs a b = true) (m : c ∈ cs)
    (selected : ∃ p ∈ a, selects c p) (complete : tracked before after b) :
    lists c before dir name ↔ lists c after dir name := by
  unfold lists
  rw [stable ok m selected complete]

def rust : Check := ⟨true,true,true,["**/*.rs"]⟩
def visible (paths : List Path) (c : Check) := paths.filter (selects c)

theorem creation (left : selects c p = true) (right : selects c q = true) (diff : q ≠ p) :
    visible [p] c = [p] ∧ q ∉ visible [p] c ∧ visible [p,q] c = [p,q] ∧
    independent 2 [c] [p] [q] = false := by
  simp [visible,independent,eligible,left,right,diff]

theorem unrelated (strict : c.strict = true) (narrow : c.narrow = true) (live : c.qualified = true)
    (miss : selects c q = false) (diff : p ≠ q) (x : policy p = false) (y : policy q = false) :
    independent 2 [c] [p] [q] = true := by
  simp [independent,eligible,strict,narrow,live,miss,diff,x,y]

#print axioms oneLane
#print axioms symmetric
#print axioms policySolo
#print axioms stable
#print axioms listing
#print axioms creation
#print axioms unrelated

end Wvn.LaneScope
