/-
§3.1 and §3.2. A node may be a Tree, a conflict side, a Blob, a
ChunkManifest, a physical chunk or an immutable compression dictionary.
The decoder must expose *all* dependencies via child, including dictionaries.
No finiteness, acyclicity, injectivity of path names or fixed fanout is used
for this safety result. Termination of a decoder is a separate obligation.
-/
namespace Wvn.Graph
variable {M : Type}

inductive Reach (child : M → M → Prop) (r : M) : M → Prop where
  | root : Reach child r r
  | edge {a b : M} : Reach child r a → child a b → Reach child r b

variable {child : M → M → Prop} {r a b : M}

theorem trans (h : Reach child r a) (k : Reach child a b) : Reach child r b := by
  induction k with
  | root => exact h
  | edge _ e ih => exact .edge ih e

def From (child : M → M → Prop) (roots : M → Prop) (b : M) :=
  ∃ r, roots r ∧ Reach child r b

theorem closed {roots : M → Prop} (h : From child roots a) (e : child a b) :
    From child roots b := by
  obtain ⟨r, hr, path⟩ := h
  exact ⟨r, hr, .edge path e⟩

-- A walk stops at a member reachable from the immutable base. Base can
-- also be empty on the first publication. Each traversed edge is explicit.
inductive Visit (child : M → M → Prop) (base : M → Prop) (r : M) : M → Prop where
  | root (novel : ¬ From child base r) : Visit child base r r
  | edge {a b : M} (old : Visit child base r a) (e : child a b)
      (novel : ¬ From child base b) : Visit child base r b

theorem pruned {base : M → Prop} :
    Visit child base r b ↔ Reach child r b ∧ ¬ From child base b := by
  constructor
  · intro h
    induction h with
    | root h => exact ⟨.root, h⟩
    | edge _ e h ih => exact ⟨.edge ih.1 e, h⟩
  · rintro ⟨path, novel⟩
    induction path with
    | root => exact .root novel
    | edge _ e ih => exact .edge (ih (fun h => novel (closed h e))) e novel

theorem partition {base roots : M → Prop} (sub : ∀ x, base x → roots x)
    (path : Reach child r b) : From child roots b ∨ Visit child base r b := by
  by_cases hb : From child base b
  · obtain ⟨t, ht, p⟩ := hb
    exact .inl ⟨t, sub t ht, p⟩
  · exact .inr (pruned.mpr ⟨path, hb⟩)

-- One successful have_check. The persisted set is the complete closure
-- of reuse candidates minus base coverage. Adjacent pins can span Packs.
def pins (child : M → M → Prop) (base reuse : M → Prop) (x : M) :=
  From child reuse x ∧ ¬ From child base x

theorem omission {base reuse : M → Prop} (requested : reuse a)
    (dep : Reach child a b) : From child base b ∨ pins child base reuse b := by
  by_cases h : From child base b
  · exact .inl h
  · exact .inr ⟨⟨a, requested, dep⟩, h⟩

-- Reachability of physical bytes through intermediate references.
theorem chunk {tree blob manifest chunk : M}
    (path : Reach child tree blob) (m : child blob manifest) (c : child manifest chunk) :
    Reach child tree chunk := .edge (.edge path m) c

#print axioms trans
#print axioms closed
#print axioms pruned
#print axioms partition
#print axioms omission
#print axioms chunk

end Wvn.Graph
