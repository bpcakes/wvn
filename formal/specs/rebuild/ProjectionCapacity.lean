import ProjectionProduct
import InventorySubset
import BundleSeal

/- PS-PROJ-08, PS-WIRE-REL-01. The M8 coordinate has one entry for
   each filter. Total enumeration does not ensure the existence of
   a serializable successful export. Distinguish the wire constraint
   from the remaining attestation, Pack and signature checks.

   plans are the actual greedy widths of the proposed post-state.
   Each width is one encoded metadata row. The positions in each
   column are preserved by materialization. -/
namespace Wvn.ProjectionCapacity
open ProjectionProduct (Filter filters bundle Verify BundleInput)
open MetaBudget (Costs fits page)
open InventoryPlan (accepted allScopes)
open BundleStream (Block verifyMeta)

abbrev Measured := Block Nat Nat Nat

def render (item : Costs × Nat) : Measured :=
  let (x,i) := item
  ⟨i,x.packs,x.erased,x.refs,page i x⟩

def pages (xs : List Costs) := xs.zipIdx.map render

theorem member (ok : accepted xs = true) (h : xs[i]? = some x) :
    fits i x := by
  obtain ⟨_,_,n,scan⟩ := InventoryPlan.limits ok
  have item : (x,i) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
  obtain ⟨before,after,eq⟩ := List.append_of_mem item
  rw [eq] at scan
  obtain ⟨_,_,_,last⟩ := InventoryPlan.atPage scan
  exact (InventoryPlan.measured last).1

-- No row can move, change multiplicity, be omitted or be duplicated.
theorem columns (xs : List Costs) :
    (pages xs).flatMap Block.packs = xs.flatMap Costs.packs ∧
    (pages xs).flatMap Block.erased = xs.flatMap Costs.erased ∧
    (pages xs).flatMap Block.retired = xs.flatMap Costs.refs := by
  have eq (f : Costs → List Nat) :
      xs.zipIdx.flatMap (fun x => f x.1) = xs.flatMap f := by
    simpa only [List.flatMap_map,List.zipIdx_map_fst] using
      (List.flatMap_map Prod.fst f xs.zipIdx).symm.trans
        (congrArg (List.flatMap f) (List.zipIdx_map_fst 0 xs))
  simp only [pages,List.flatMap_map]
  exact ⟨eq Costs.packs,eq Costs.erased,eq Costs.refs⟩

theorem encodable (ok : accepted xs = true) :
    verifyMeta (xs.flatMap Costs.packs).length (xs.flatMap Costs.erased).length
      (xs.flatMap Costs.refs).length (pages xs) = true := by
  obtain ⟨pos,lim,_⟩ := InventoryPlan.limits ok
  obtain ⟨p,e,r⟩ := columns xs
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    have l : (pages xs).length = xs.length := by simp [pages]
    exact ⟨l.symm ▸ pos,l.symm ▸ lim,congrArg _ p,congrArg _ e,congrArg _ r⟩
  · apply List.all_eq_true.mpr
    rintro ⟨b,i⟩ h
    have row : (pages xs)[i]? = some b := List.mem_zipIdx_iff_getElem?.mp h
    simp only [pages,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at row
    cases hit : xs[i]? with
    | none => simp [hit] at row
    | some x =>
      obtain ⟨⟨a,c,d⟩,size⟩ := member ok hit
      simp only [hit,Option.map_some,Option.some.injEq] at row
      subst b
      exact decide_eq_true ⟨rfl,a,c,d,size⟩

def fitsManifest (xs : List Costs) :=
  verifyMeta (xs.flatMap Costs.packs).length (xs.flatMap Costs.erased).length
    (xs.flatMap Costs.refs).length (pages xs)

variable {α σ γ : Type} (repos : γ → List String) (plan : BundleInput α σ γ → Filter → List Costs)

def evaluate : Verify α σ γ Bool := fun _ s k => fitsManifest (plan s k)

theorem each {s : BundleInput α σ γ} (genesis : s.log.head? = some a)
    (ok : allScopes (repos s.view) (plan s) = true) :
    ∀ k ∈ filters repos s.view,
      (k,true) ∈ (bundle repos (evaluate plan) s).getD [] ∧
      (k,false) ∉ (bundle repos (evaluate plan) s).getD [] := by
  intro k hit
  obtain ⟨full,rest⟩ := InventoryPlan.required.mp ok
  have accept : accepted (plan s k) = true := by
    cases k with
    | none => exact full
    | some r => exact rest r (by simpa [ProjectionProduct.filters] using hit)
  have fine : evaluate plan a s k = true := encodable accept
  rw [ProjectionProduct.exactlyOneResult repos _ genesis,
    ProjectionProduct.exactlyOneResult repos _ genesis]
  simp [hit,fine]

-- A single lost row at the width limit rules out any valid signed seal,
-- including one with a different signature, page partition or page count
-- after this first cut. The remaining count is fixed by the fold.
theorem noSeal {m : BundleInventory.Inventory} {p : BundleInventory.Page}
    (loss : p.erased.length ≤ 65535) (total : m.erased = 4294967296) :
    BundleSeal.check h v endCut raw blocks ≠ some (m,p::ps) := by
  intro ok
  have bound := (BundleSeal.totals ok).2.1
  have hit := (BundleInventory.verified (BundleSeal.committed ok).2).2.2.1
  rw [total] at hit
  have len : ps.length ≤ 65535 := by
    simp only [List.length_cons] at bound
    omega
  rw [InventorySubset.rejected len loss] at hit
  contradiction

theorem displacement (limit : fitsManifest (x::xs) = true)
    (count : ((x::xs).flatMap Costs.erased).length = 4294967296) :
    x.erased.length = 65536 := by
  unfold fitsManifest at limit
  have length := (BundleStream.counts limit).2.1
  have valid : (render (x,0),0) ∈ (pages (x::xs)).zipIdx := by
    simp [pages,List.zipIdx_cons]
  have upper := (BundleStream.contiguous limit valid).2.2.1
  unfold pages at limit length
  simp only [List.zipIdx_cons,List.map_cons,count] at limit length
  apply Classical.byContradiction
  intro fail
  have small : (render (x,0)).erased.length ≤ 65535 := by
    change x.erased.length ≤ 65536 at upper
    change x.erased.length ≤ 65535
    omega
  have rest : (List.map render (xs.zipIdx (0+1))).length ≤ 65535 := by
    simp only [List.length_cons] at length
    omega
  rw [InventorySubset.rejected rest small] at limit
  contradiction

-- Derive the lost row directly from the measured first Pack column.
-- In particular, even an empty retired column does not restore space.
theorem cut {x : Costs} (budget : MetaBudget.fits 0 x)
    (packs : x.packs.length = 65536) (width : InventorySubset.restricted ≤ x.packs.sum)
    (reds : 47*x.erased.length ≤ x.erased.sum) : x.erased.length ≤ 65535 := by
  have fit : InventorySubset.first InventorySubset.restricted x.erased.length ≤ 16777216 := by
    have size := budget.2
    rw [InventorySubset.measured,packs] at size
    have header := PageAdmission.monotoneHeader (t:=4) (Nat.zero_le x.refs.length)
    unfold InventorySubset.first InventorySubset.size at *
    omega
  have upper : x.erased.length ≤ 65536 := budget.1.2.1
  have := InventorySubset.repacked upper fit (Nat.le_refl _)
  omega

theorem failedCoordinate {s : BundleInput α σ γ} (genesis : s.log.head? = some a)
    (live : r ∈ repos s.view) (split : plan s (some r) = x::xs)
    (count : ((x::xs).flatMap Costs.erased).length = 4294967296)
    (displaced : x.erased.length ≤ 65535) :
    (some r,false) ∈ (bundle repos (evaluate plan) s).getD [] ∧
    allScopes (repos s.view) (plan s) = false := by
  have hit : some r ∈ filters repos s.view := by simp [ProjectionProduct.filters,live]
  have failure : (some r,false) ∈ (bundle repos (evaluate plan) s).getD [] := by
    apply (ProjectionProduct.exactlyOneResult repos _ genesis).mpr
    refine ⟨hit,Eq.symm ?_⟩
    simp only [evaluate,split]
    exact Bool.eq_false_iff.mpr (fun ok => by have := displacement ok count; omega)
  exact ⟨failure,Bool.eq_false_iff.mpr (fun ok =>
    (each repos plan genesis ok _ hit).2 failure)⟩

#print axioms member
#print axioms columns
#print axioms encodable
#print axioms each
#print axioms noSeal
#print axioms displacement
#print axioms cut
#print axioms failedCoordinate

end Wvn.ProjectionCapacity
