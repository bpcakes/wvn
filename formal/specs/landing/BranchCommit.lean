import WindowChecks
import LogOrder

/- PS-WIRE-LOG-05, PS-MUT-LAND-01. The append-time verifier operates on
   resolved data. The fold reads a validated CommitLanding and performs
   one overlay. Parsing or rerunning a check is never part of replay. -/
namespace Wvn.BranchCommit
open LogBounds
abbrev Branch := Nat × Nat
abbrev Tips := Branch → Option Nat

structure Item where
  revision : Nat
  prior : Option Nat
  tree : Nat
  tip : Bool

structure Window where
  target : Branch
  expected : Option Nat
  items : List Item
  revision : Nat
  tree : Nat

def chain (prev : Option Nat) (rev tree : Nat) : List Item → Bool
  | [] => false
  | [x] => decide (x.prior = prev ∧ x.revision = rev ∧ x.tree = tree ∧ x.tip = true)
  | x::y::xs => decide (x.prior = prev ∧ x.tip = false) && chain (some x.revision) rev tree (y::xs)

theorem finalItem (ok : chain prev rev tree xs = true) :
    ∃ x ∈ xs, x.revision = rev ∧ x.tree = tree ∧ x.tip = true := by
  induction prev, xs using chain.induct with
  | case1 => contradiction
  | case2 =>
    simp only [chain,decide_eq_true_eq] at ok
    exact ⟨_,.head _,ok.2⟩
  | case3 _ a b xs ih =>
    rw [chain] at ok
    obtain ⟨x,m,h⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    exact ⟨x,.tail _ m,h⟩

def good (tips : Tips) (w : Window) :=
  decide (tips w.target = w.expected ∧ 0 < w.items.length ∧ w.items.length ≤ 64) &&
  chain w.expected w.revision w.tree w.items

def valid (tips : Tips) (ws : List Window) :=
  decide (0 < ws.length ∧ ws.length ≤ 16 ∧ (ws.map Window.target).Nodup) &&
  ws.all (good tips)

def overlay (tips : Tips) : List Window → Tips
  | [] => tips
  | w::ws => fun b => if w.target = b then some w.revision else overlay tips ws b

def commit (tips : Tips) (ws : List Window) : Option Tips :=
  if valid tips ws then some (overlay tips ws) else none

theorem winning : commit tips ws = some t ↔
    (0 < ws.length ∧ ws.length ≤ 16 ∧ (ws.map Window.target).Nodup) ∧
    (∀ w ∈ ws, good tips w = true) ∧ t = overlay tips ws := by
  have gate : valid tips ws = true ↔
      (0 < ws.length ∧ ws.length ≤ 16 ∧ (ws.map Window.target).Nodup) ∧
      (∀ w ∈ ws, good tips w = true) := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  rw [← and_assoc,← gate]
  unfold commit
  split
  · rename_i h
    rw [Option.some.injEq,iff_true_intro h,true_and,eq_comm]
  · rename_i h
    simp [h]

theorem member (m : w ∈ ws) (nd : (ws.map Window.target).Nodup) :
    overlay tips ws w.target = some w.revision := by
  induction ws with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | m
    · simp [overlay]
    · have diff : x.target ≠ w.target := by
        intro same
        exact fresh (List.mem_map.mpr ⟨w,m,same.symm⟩)
      simp [overlay,diff,ih m rest]

theorem outside (miss : b ∉ ws.map Window.target) : overlay tips ws b = tips b := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map,List.mem_cons,not_or] at miss
    simp [overlay,Ne.symm miss.1,ih miss.2]

theorem indivisible (ok : commit tips ws = some t) (m : w ∈ ws) :
    tips w.target = w.expected ∧ t w.target = some w.revision ∧
    ∀ b, b ∉ ws.map Window.target → t b = tips b := by
  obtain ⟨⟨_,_,nd⟩,checks,rfl⟩ := winning.mp ok
  have h := checks w m
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,member m nd,fun _ miss => outside miss⟩

theorem noPartial (m : w ∈ ws) (stale : tips w.target ≠ w.expected) :
    commit tips ws = none := by
  cases h : commit tips ws with
  | none => rfl
  | some t => exact False.elim (stale (indivisible h m).1)

theorem parserFree (accepted : valid tips ws = true) :
    commit tips ws = some (overlay tips ws) := by simp [commit,accepted]

#print axioms finalItem
#print axioms winning
#print axioms member
#print axioms outside
#print axioms indivisible
#print axioms noPartial
#print axioms parserFree

end Wvn.BranchCommit
