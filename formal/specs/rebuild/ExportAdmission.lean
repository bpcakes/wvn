import AuthorizedView

/- PS-CORE-03, PS-WIRE-JF-01, PS-WIRE-REL-01, PS-PROJ-08.
   Admission derives both frame and inventory bounds on the same
   signed prefix. This coordinate answers the serialization question.
   A complete export also needs identity, release and queue replay. -/
namespace Wvn.ExportAdmission
open AuthorizedView (State Frame step safe)
open SequenceWire (Digest)
open ProjectionProduct (Filter BundleInput bundle)
open InventoryCut (Cut schedule scopes selected shape admitted)
open LogReplay (replay)
open ProjectionBudget (cap fixed size)

def cut (s : State) := InventoryFold.materialize s.view.inventory s.view.plans

def coordinate (fs : List Frame) (s : State) :=
  bundle Cut.repos (ProjectionCapacity.evaluate
    (fun z : BundleInput Frame Unit Cut => shape z.view)) ⟨fs,(),cut s⟩

def ready (c : Cut) (f : Filter) :=
  let rows := selected c.view f
  let ps := schedule c f
  InventoryCut.collect ps = rows ∧
  BundleStream.verifyMeta rows.packs.length rows.redactions.length rows.retired.length ps = true ∧
  InventoryPlan.accepted (shape c f) = true

theorem prepared (ok : admitted c = true) (m : f ∈ scopes c) : ready c f := by
  obtain ⟨eq,parsed,xs,read,test⟩ := InventoryCut.one ok m
  exact ⟨eq.symm,parsed,by simpa [shape,read] using test⟩

theorem domain (ok : step a s f = some t) :
    some r ∈ scopes (cut t) ↔ ∃ seed, (r,seed) ∈ t.book.seeds := by
  simpa [scopes,ProjectionProduct.filters,cut,InventoryFold.sorted] using AuthorizedView.rosterAt ok r

theorem checked (ok : step a s f = some t) :
    f.raw.size ≤ cap ∧ ∃ (v : CheckedFrame.Verified) (header : List ByteArray) (cells : List ProjectionBudget.Cell),
      CheckedFrame.read f.hash ⟨v.fields.root.alg,f.raw,t.book.seeds⟩ = some v ∧
      AdmissionView.header v = some header ∧ v.data.entries.mapM AdmissionView.measure = some cells ∧
      (∀ q, size (fixed header cells.length) v.fields.root.bytes.size cells q ≤ cap) ∧
      InventoryFold.propose s.view.inventory v.fields.ordinal v.data.entries f.plans =
        some t.view.inventory ∧ admitted (cut t) = true := by
  obtain ⟨v,read,_,_,_,advance⟩ := AuthorizedView.oneFrame ok
  have bytes := LogSchemas.frameLimit (CheckedFrame.checked read).1
  obtain ⟨gate,plans,inv,_⟩ := AdmissionView.checked advance
  obtain ⟨header,cells,data,items,bound⟩ := AdmissionView.measured gate
  refine ⟨bytes,v,header,cells,read,data,items,bound,inv,?_⟩
  unfold cut
  rw [← plans]
  exact (InventoryFold.commit inv).2

-- The quantified filter includes all-foreign and any Repository that
-- will be created after the observed frame.
theorem allFrames (ok : replay (step a) {} fs = some t) (m : f ∈ fs) :
    f.raw.size ≤ cap ∧ ∃ (v : CheckedFrame.Verified) (header : List ByteArray) (cells : List ProjectionBudget.Cell),
      LogSchemas.parts f.raw = some v.data ∧
      AdmissionView.header v = some header ∧ v.data.entries.mapM AdmissionView.measure = some cells ∧
      ∀ q (rows : List ByteArray), rows.map ByteArray.size = cells.map (ProjectionBudget.cost v.fields.root.bytes.size q) →
        (ProjectionBudget.emit header rows).size ≤ cap := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,one,_⟩ := AuthorizedView.samePrefix ok
  obtain ⟨disk,v,h,xs,read,header,rows,fit,_⟩ := checked one
  exact ⟨disk,v,h,xs,(CheckedFrame.checked read).1,header,rows,
    fun _ _ shape' => ProjectionBudget.exported h _ shape' (ProjectionBudget.complete.mpr fit)⟩

theorem empty (s : State) : coordinate [] s = none := rfl

theorem reachable (ok : replay (step a) {} fs = some t) (live : fs ≠ []) :
    admitted (cut t) = true := by
  obtain ⟨inv,n⟩ := AuthorizedView.reachable AuthorizedView.initial ok
  apply inv.1.2.2.2.2
  rw [n]
  have pos := List.length_pos_iff.mpr live
  omega

theorem exact (ok : replay (step a) {} fs = some t) (live : fs ≠ []) :
    ∀ q ∈ scopes (cut t), ready (cut t) q ∧ (q,true) ∈ (coordinate fs t).getD [] ∧
      (q,false) ∉ (coordinate fs t).getD [] := by
  let input : BundleInput Frame Unit Cut := ⟨fs,(),cut t⟩
  have admit := reachable ok live
  obtain ⟨first,tail,rfl⟩ := List.exists_cons_of_ne_nil live
  intro q m
  exact ⟨prepared admit m,ProjectionCapacity.each Cut.repos
    (fun z : BundleInput Frame Unit Cut => shape z.view) (s:=input) rfl
    (InventoryCut.allFilters admit) q m⟩

theorem throughout (ok : replay (step a) {} (xs ++ ys) = some t) (live : xs ≠ []) :
    ∃ s, replay (step a) {} xs = some s ∧
      ∀ q ∈ scopes (cut s), ready (cut s) q ∧ (q,true) ∈ (coordinate xs s).getD [] ∧
        (q,false) ∉ (coordinate xs s).getD [] := by
  obtain ⟨s,p,_⟩ := LogReplay.committedPrefixes _ _ _ ok
  exact ⟨s,p,exact p live⟩

theorem reopen (bound : LogReplay.Valid (step a) {} fs cp)
    (ok : LogReplay.restore (step a) cp fs = some t) (live : fs ≠ []) :
    (∀ q ∈ scopes (cut t), ready (cut t) q ∧ (q,true) ∈ (coordinate fs t).getD [] ∧
      (q,false) ∉ (coordinate fs t).getD []) ∧ ∀ f ∈ fs, f.raw.size ≤ cap := by
  rw [LogReplay.checkpoint bound] at ok
  exact ⟨exact ok live,fun _ m => (allFrames ok m).1⟩

#print axioms prepared
#print axioms domain
#print axioms checked
#print axioms allFrames
#print axioms empty
#print axioms reachable
#print axioms exact
#print axioms throughout
#print axioms reopen

end Wvn.ExportAdmission
