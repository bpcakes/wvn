import LockBinding
/- §7.1. Bind every Tier 2 list to four actual graph values. File
   confinement and the unmodified manifest tuples come from the diff
   and manifest reader. No caller-supplied list of approved edges, base
   requirements or pinned external packages enters the decision. -/
namespace Wvn.LockFacts
open LockBinding

structure View where
  format : Nat
  packages : List Item
  edges : List Item
  required : List Item

def View.items (v : View) := v.packages ++ v.edges

structure Assigned where
  raw : ByteArray
  keys : List String
  roots : List String

def read (cut : Assigned) : Option View := do
  let g ← parse cut.raw
  guard (eligible g cut.keys cut.roots)
  let table := cut.keys.zip g.packages
  let edges ← g.arrows.mapM (dependency table)
  let required ← g.live.mapM (find table)
  let liveEdges ← (g.arrows.filter fun e => decide (e.src ∈ g.live)).mapM (dependency table)
  return ⟨g.format,g.packages.map Item.pkg,edges,required.map Item.pkg ++ liveEdges⟩

theorem reach (ok : read cut = some v) :
    ∃ g, parse cut.raw = some g ∧
    (∀ x, x ∈ g.live ↔ Reachability.reachable (links g) cut.roots x) ∧
    g.arrows.mapM (dependency (cut.keys.zip g.packages)) = some v.edges ∧
    v.packages = g.packages.map Item.pkg := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨g,decoded,good,e,edges,_,_,_,_,rfl⟩ := ok
  exact ⟨g,decoded,(LockBinding.exact good).2.2,edges,rfl⟩

def rank : List Item → Item → Nat
  | [],_ => 0
  | x::xs,y => if x = y then 0 else rank xs y + 1

theorem injective (present : x ∈ xs) (equal : rank xs x = rank xs y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [rank,rank] at equal
    split at equal <;> split at equal <;> simp_all
    exact ih (present.resolve_left (by exact Ne.symm ‹a ≠ x›))

theorem atRank {xs : List Item} (h : x ∈ domain) : rank domain x ∈ xs.map (rank domain) ↔ x ∈ xs := by
  constructor
  · intro inMap
    obtain ⟨y,e,eq⟩ := List.mem_map.mp inMap
    exact (injective h eq.symm).symm ▸ e
  · exact fun present => List.mem_map_of_mem present

def isLocal : Item → Bool
  | .pkg (.workspace ..) => true
  | _ => false

def isPinned : Item → Bool
  | .pkg (.external _ _ uri pin) => pinned uri pin
  | _ => false

structure Context where
  base : View
  approved : View
  prior : View
  result : View
  manifests : List Item
  changed : List Nat
  declared : List Nat
  oldRegular : List Nat
  newRegular : List Nat

def allItems (q : Context) :=
  q.base.items ++ q.approved.items ++ q.prior.items ++ q.result.items

def project (q : Context) : ApprovalDecision.LockGraph :=
  let ids := List.map (rank (allItems q))
  ⟨q.changed,q.declared,q.oldRegular,q.newRegular,ids (q.result.packages.filter isLocal),
   ids q.manifests,ids (q.result.packages.filter isPinned),ids q.result.edges,
   ids q.base.items,ids q.approved.items,ids q.prior.items,ids q.base.required,ids q.result.items⟩

def accepted (q : Context) :=
  decide (q.base.format = q.approved.format ∧ q.base.format = q.prior.format ∧
    q.base.format = q.result.format) && ApprovalDecision.tierTwo (project q)

theorem tier (ok : accepted q = true) :
    Approval.TierTwo (ApprovalDecision.facts (project q)) :=
  ApprovalDecision.locksIff.mp (Bool.and_eq_true _ _ |>.mp ok).2

theorem additions (ok : accepted q = true) (new : x ∈ q.approved.items) (old : x ∉ q.prior.items) :
    x ∈ q.result.items := by
  have hit : x ∈ allItems q := by simp [allItems,new]
  exact (atRank hit).mp ((tier ok).additions _ ((atRank hit).mpr new) (fun h => old ((atRank hit).mp h)))

theorem removals (ok : accepted q = true) (was : x ∈ q.prior.items)
    (removed : x ∉ q.approved.items) (back : x ∈ q.result.items) : x ∈ q.base.required := by
  have hit : x ∈ allItems q := by simp [allItems,back]
  apply Classical.byContradiction
  intro absent
  exact (tier ok).removals _ ((atRank hit).mpr was) (fun h => removed ((atRank hit).mp h))
    (fun h => absent ((atRank hit).mp h)) ((atRank hit).mpr back)

theorem union (ok : accepted q = true) (result : x ∈ q.result.items)
    (outside : isLocal x = false) : x ∈ q.base.items ∨ x ∈ q.approved.items := by
  have hit : x ∈ allItems q := by simp [allItems,result]
  have no : x ∉ q.result.packages.filter isLocal := by simp [outside]
  have valid := (tier ok).origin _ ⟨(atRank hit).mpr result,fun h => no ((atRank hit).mp h)⟩
  exact valid.2.imp (atRank hit).mp (atRank hit).mp

theorem manifest (ok : accepted q = true) (result : x ∈ q.result.packages)
    (localNode : isLocal x = true) : x ∈ q.manifests := by
  have inside : x ∈ q.result.items := List.mem_append_left _ result
  have hit : x ∈ allItems q := by simp [allItems,inside]
  have isPackage : x ∈ q.result.packages.filter isLocal := List.mem_filter.mpr ⟨result,localNode⟩
  exact (atRank hit).mp ((tier ok).packages _ ⟨(atRank hit).mpr inside,(atRank hit).mpr isPackage⟩)

#print axioms reach
#print axioms injective
#print axioms atRank
#print axioms tier
#print axioms additions
#print axioms removals
#print axioms union
#print axioms manifest
end Wvn.LockFacts
