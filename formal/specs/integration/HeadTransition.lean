import PublicationHeads

/- PS-WIRE-CHK-04 and PS-MUT-PUB-01. The append-time compare set
   and the causal Evolog predecessors are different coordinates. The
   branch base does not select a predecessor within this Change. -/
namespace Wvn.HeadTransition
open PublicationHeads LogReplay

structure Request where
  expected : List Nat
  base : Option Nat
  parents : List Nat
  reconcile : Bool
  deriving DecidableEq

def make (r : Request) (next : Nat) : Offer :=
  ⟨r.expected,r.parents,next,r.reconcile⟩

def good (v : View) := v.heads.length ≤ 16 ∧ v.heads.Nodup ∧ v.evolog.Nodup ∧
    ∀ x ∈ v.heads, x ∈ v.evolog

theorem coherent (h : good s) (ok : step s x = some t) : good t := by
  obtain ⟨_,unique,entries,heads⟩ := h
  obtain ⟨_,fresh,_,bound⟩ := cas ok
  obtain ⟨_,post,index⟩ := commit ok
  refine ⟨bound,?_,by rw [index,List.nodup_cons]; exact ⟨fresh,entries⟩,?_⟩
  · rw [post,compute,List.nodup_cons]
    exact ⟨fun hit => fresh (heads _ (List.mem_filter.mp hit).1),unique.filter _⟩
  · intro i hit
    rw [index,List.mem_cons]
    exact (survival ok).mp hit |>.imp_right fun old => heads i old.1

theorem previous (h : good s) (ok : step s x = some t) (p : i ∈ x.parents) :
    i ∈ t.evolog ∧ i ≠ x.revision := by
  have guard := (commit ok).1
  simp only [admit,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at guard
  have seen := guard.1.2 i p
  refine ⟨(commit ok).2.2.symm ▸ List.mem_cons_of_mem _ seen,?_⟩
  have next := coherent h ok
  intro eq
  have new := next.2.2.1
  rw [(commit ok).2.2,List.nodup_cons] at new
  exact new.1 (eq ▸ seen)

theorem reachable (ok : replay step initial xs = some t) : good t := by
  have inv : ∀ s, good s → replay step s xs = some t → good t := by
    clear ok
    induction xs with
    | nil => intro s g same; cases same; exact g
    | cons x xs ih =>
      intro s g ok
      obtain ⟨mid,a,b⟩ := committedPrefixes _ s t (before := [x]) (after := xs) ok
      exact ih mid (coherent g (show step s x = some mid from a)) b
  exact inv initial (by simp [good,initial]) ok

-- Snapshot what was edited on first admission. Later CAS refreshes
-- only the expected heads, preserving the original predecessors.
def retryAgainst (seen : List Nat) (latest : View) (n : Nat) : Offer :=
  ⟨latest.heads,seen,n,false⟩

theorem concurrent (ok : step s (retryAgainst seen s n) = some t)
    (now : k ∈ s.heads) (missed : k ∉ seen) : k ∈ t.heads :=
  (survival ok).mpr (Or.inr ⟨now,missed⟩)

def before : View := ⟨[7],[7,2]⟩
def request : Request := ⟨[7],some 4,[7],false⟩

theorem causal (r : Request) : (make r rev).parents = r.parents := rfl
theorem differentParents :
    step before (make request 8) = some ⟨[8],[8,7,2]⟩ ∧
    step before (make {request with parents := [2]} 8) = some ⟨[8,7],[8,7,2]⟩ ∧
    step before (make {request with expected := [2]} 8) = none := by decide

theorem reconcileBoth :
    replay step before [retryAgainst [2] before 8,⟨[8,7],[8,7],9,true⟩] =
      some ⟨[9],[9,8,7,2]⟩ := by decide

#print axioms coherent
#print axioms previous
#print axioms reachable
#print axioms concurrent
#print axioms causal
#print axioms differentParents
#print axioms reconcileBoth

end Wvn.HeadTransition
