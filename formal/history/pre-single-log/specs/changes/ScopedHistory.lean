import MergeBases
import DerivedWire
import MergeSearch
/- sharded MUT-DER-01. Read scope is tested on each hop, including intermediate
   renames. A path at a visible destination does not authorize an intervening
   confidential source. A lagging index is usable only with a complete delta. -/
namespace Wvn.ScopedHistory
open DerivedData Graph

def follow (i : Index) (read : Location → Prop) (x y : Location) :=
  Fastlog i x y ∧ read x ∧ read y

variable {read : Location → Prop} {c : Bonsai.CopyInfo} {i : Index}
variable {x y : Location} {source : Location → Prop}

theorem visible (start : read x) (h : Reach (follow i read) x y) :
    Reach (Fastlog i) x y ∧ read y := by
  induction h with
  | root => exact ⟨.root,start⟩
  | edge _ move ih => exact ⟨.edge ih.1 move.1,move.2.2⟩

theorem stops (denied : ¬ read y) (start : read x) : ¬Reach (follow i read) x y :=
  fun h => denied (visible start h).2

theorem blocked (hidden : ¬ read (c.fromRev,c.fromPath)) (carries : i.copy x = some c)
    (tail : Reach (follow i read) x y) : y = x := by
  rcases MergeBases.first tail with rfl | ⟨next,h,_⟩
  · rfl
  · exact False.elim (hidden ((follows carries).mp h.1 ▸ h.2.2))

theorem copied (yes : i.copy x = some c) :
    follow i read x y ↔ read x ∧ read (c.fromRev,c.fromPath) ∧ y = (c.fromRev,c.fromPath) := by
  rw [follow,follows yes]
  constructor
  · rintro ⟨rfl,a,b⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨rfl,a,b⟩

theorem attributionVisible (ok : Ordered i) (start : read x)
    (forward : Reach (follow i read) x y) (origin : source y) :
    Blame i x source read (attribution i y) ∧ ¬Fastlog i y x := by
  obtain ⟨path,auth⟩ := visible start forward
  exact ⟨⟨y,path,origin,auth,rfl⟩,noCycle ok path⟩

open MergeSearch

-- Regression control. A table containing only Rust use paths and
-- ES/TS specifiers omits admissible constructs from both documents.
def permitted (category : Construct) :=
  category = .importSpecifier ∨ category = .rustUse

noncomputable def truncated (site : Site) (base : Snapshot) (l r : Nat → Option Nat) (a b : Nat → Prop) :=
  if site.category = .importSpecifier ∨ site.category = .rustUse then
    merge site base l r a b else none

variable {site : Site} {base out : Snapshot} {l r : Nat → Option Nat} {a b : Nat → Prop}

theorem common (pass : truncated site base l r a b = some out) :
    permitted site.category ∧ eligible site ∧ out.ordered = base.ordered ∧
    out = edit (edit base r b) l a := by
  unfold truncated at pass
  split at pass
  · rename_i h
    obtain ⟨eligible,stable,commute,_⟩ := orderSafe pass
    exact ⟨h,eligible,stable,commute⟩
  · contradiction

def object : Site := ⟨.json,True,True,True,True,True,True⟩

theorem allowedDifference (base : Snapshot) (left right : Nat → Option Nat) :
    (merge object base left right (· = 1) (· = 2)).isSome = true ∧
    truncated object base left right (· = 1) (· = 2) = none := by
  simp [merge,truncated,object,eligible]

#print axioms visible
#print axioms stops
#print axioms blocked
#print axioms copied
#print axioms attributionVisible
#print axioms common
#print axioms allowedDifference
end Wvn.ScopedHistory
