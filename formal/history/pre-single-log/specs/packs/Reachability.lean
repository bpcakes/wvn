import Closure
/- Exact directed coverage on finite graphs. Membership soundness
   follows by construction. Saturation is checked independently, so
   cycles or insufficient fuel cannot silently drop obligations. -/
namespace Wvn.Reachability

variable {α : Type} [DecidableEq α]

def targets (edges : List (α × α)) (xs : List α) :=
  (edges.filter fun e => decide (e.1 ∈ xs)).map Prod.snd

def distinct : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem (x : α) (xs : List α) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun z => z.elim (fun a => a.symm ▸ h) id⟩
    · simp [ih]

def advance (edges : List (α × α)) (xs : List α) :=
  distinct (xs ++ targets edges xs)

def run (edges : List (α × α)) : Nat → List α → List α
  | 0,roots => roots
  | k+1,roots => advance edges (run edges k roots)

def edge (edges : List (α × α)) (a b : α) := (a,b) ∈ edges

def reachable (edges : List (α × α)) (roots : List α) :=
  Graph.From (edge edges) (fun x => x ∈ roots)

variable {es : List (α × α)} {a b xs ys live roots : List α} {x : α}

theorem one : x ∈ advance es xs ↔ x ∈ xs ∨ ∃ a ∈ xs, edge es a x := by
  simp [advance,mem,targets,edge,and_comm]

theorem sound (h : x ∈ run es k roots) : reachable es roots x := by
  induction k generalizing x with
  | zero => exact ⟨x,h,.root⟩
  | succ k ih =>
    rcases one.mp h with old | ⟨a,prior,link⟩
    · exact ih old
    · exact Graph.closed (ih prior) link

def containsAll (small large : List α) := small.all (fun x => decide (x ∈ large))

theorem included : containsAll a b = true ↔ ∀ x ∈ a, x ∈ b := by
  simp [containsAll]

def complete (es : List (α × α)) (roots live : List α) :=
  containsAll roots live && containsAll (targets es live) live

theorem allPaths (closed : complete es roots live = true) (h : reachable es roots x) :
    x ∈ live := by
  simp only [complete,Bool.and_eq_true,included] at closed
  obtain ⟨r,root,path⟩ := h
  induction path with
  | root => exact closed.1 r root
  | @edge a b _ link ih =>
    exact closed.2 b (List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨link,decide_eq_true ih⟩,rfl⟩)

def verify (es : List (α × α)) (roots live : List α) :=
  decide live.Nodup && complete es roots live && containsAll live (run es live.length roots)

theorem exact (ok : verify es roots live = true) :
    live.Nodup ∧ ∀ x, x ∈ live ↔ reachable es roots x := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,included] at ok
  exact ⟨ok.1.1,fun x => ⟨fun h => sound (ok.2 x h),allPaths ok.1.2⟩⟩

theorem unique (a : verify es roots xs = true) (b : verify es roots ys = true) :
    ∀ x, x ∈ xs ↔ x ∈ ys := fun x => ((exact a).2 x).trans ((exact b).2 x).symm

theorem keep (hit : x ∈ run es k roots) : x ∈ run es (k+1) roots := one.mpr (.inl hit)

theorem started (h : x ∈ roots) : x ∈ run es k roots := by
  induction k with
  | zero => exact h
  | succ k ih => exact keep ih

def missing (live present : List α) := live.filter (fun x => decide (x ∉ present))

theorem declines {before after : List α} (grows : ∀ x ∈ before, x ∈ after) (xs : List α) :
    (missing xs after).length ≤ (missing xs before).length ∧
    ((missing xs before).length ≤ (missing xs after).length → ∀ x ∈ xs, x ∈ after → x ∈ before) := by
  induction xs with
  | nil => simp [missing]
  | cons x xs ih =>
    by_cases b : x ∈ before
    · simp [missing,b,grows x b] at ih ⊢
      exact ih
    · by_cases a : x ∈ after
      · simp [missing,b,a] at ih ⊢
        omega
      · simp [missing,b,a] at ih ⊢
        exact ih

theorem saturate (all : ∀ x ∈ live, reachable es roots x) (allBack : ∀ x, reachable es roots x → x ∈ live) :
    (∀ x ∈ live, x ∈ run es k roots) ∨ (missing live (run es k roots)).length + k ≤ live.length := by
  induction k with
  | zero =>
    right
    simp [missing]
    exact List.length_filter_le _ _
  | succ k ih =>
    rcases ih with full | count
    · exact .inl fun x hit => keep (full x hit)
    by_cases h : (missing live (run es k roots)).length ≤ (missing live (run es (k+1) roots)).length
    · left
      have frozen := (declines (fun _ m => keep (k:=k) (es:=es) (roots:=roots) m) live).2 h
      intro x hit
      obtain ⟨r,initial,path⟩ := all x hit
      induction path with
      | root => exact started initial
      | @edge a b prev link ih =>
        exact one.mpr (.inr ⟨a, frozen a (by exact allBack a ⟨r,initial,prev⟩) (ih (allBack a ⟨r,initial,prev⟩)),link⟩)
    · right
      omega

theorem iffExact :
    verify es roots live = true ↔ live.Nodup ∧ ∀ x, x ∈ live ↔ reachable es roots x := by
  refine ⟨exact,?_⟩
  rintro ⟨uniqueKeys,h⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,included,complete]
  refine ⟨⟨uniqueKeys,fun x start => (h x).mpr ⟨x,start,.root⟩,?_⟩,?_⟩
  · intro x step
    obtain ⟨⟨parent,child⟩,edgeH,same⟩ := List.mem_map.mp step
    have facts := List.mem_filter.mp edgeH
    cases same
    exact (h child).mpr (Graph.closed ((h parent).mp (of_decide_eq_true facts.2)) facts.1)
  · have result := saturate (k := live.length) (fun x => (h x).mp) (fun x => (h x).mpr)
    rcases result with done | count
    · exact done
    have empty : missing live (run es live.length roots) = [] :=
      List.length_eq_zero_iff.mp (by omega)
    intro x hit
    apply Classical.byContradiction
    intro no
    have wrong : x ∈ missing live (run es live.length roots) := List.mem_filter.mpr ⟨hit,decide_eq_true no⟩
    rw [empty] at wrong
    contradiction

#print axioms mem
#print axioms one
#print axioms sound
#print axioms included
#print axioms allPaths
#print axioms exact
#print axioms unique
#print axioms keep
#print axioms started
#print axioms declines
#print axioms saturate
#print axioms iffExact
end Wvn.Reachability
