import IndexedCheck

/- PS-MUT-REL-01. Catalog symbols are local to the Repository. Reuse
   of a previously cataloged member still requires a self-contained
   pin set. The publication resolves the recorded BuildRelease result. -/
namespace Wvn.ReleaseEvidence
open RedactionClosure

structure Bundle where
  revision : Nat
  tree : Nat
  build : Nat
  env : Nat
  artifacts : List Member
  checks : List Nat
  pins : List Nat
  deriving DecidableEq

structure Source where
  landed : List (Nat × Nat)
  builds : List Nat
  catalog : Catalog
  erased : Tombstones

def selected (s : Source) (b : Bundle) :=
  s.catalog.filter (fun row => b.pins.contains row.key)

def publish (s : Source) (b : Bundle) (pass : IndexedCheck.Evidence) :=
  decide ((b.revision,b.tree) ∈ s.landed ∧ b.build ∈ s.builds ∧ b.build = pass.receipt ∧
    b.tree = pass.row.root ∧ b.env = pass.row.env ∧ pass.row.verified = true ∧
    0 < b.pins.length ∧ b.pins.length ≤ 512 ∧ b.pins.Nodup ∧ b.checks.length ≤ 128) &&
  b.pins.all (fun k => s.catalog.any (fun row => row.key == k)) &&
  b.artifacts.all (fun m => pass.artifacts.any fun a => decide (a = m)) &&
  IndexedCheck.authenticated [] (selected s b) s.erased pass

theorem anchored (ok : publish s b pass = true) :
    (b.revision,b.tree) ∈ s.landed ∧ b.build = pass.receipt ∧ b.tree = pass.row.root ∧
    b.env = pass.row.env := by
  simp only [publish,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h,_,id,t,env,_⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨h,id,t,env⟩

theorem selfContained (ok : publish s b pass = true) (mem : m ∈ b.artifacts) :
    covered (selected s b) s.erased 2 m = true := by
  simp only [publish,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have required : m ∈ IndexedCheck.roots pass := by
    obtain ⟨e,hit,eq⟩ := List.any_eq_true.mp (ok.1.2 _ mem)
    exact List.mem_append_right _ ((of_decide_eq_true eq : e = m) ▸ hit)
  have covers := (Bool.and_eq_true_iff.mp ok.2).2
  exact List.all_eq_true.mp covers m required

theorem physical (ok : publish s b pass = true) (mem : m ∈ b.artifacts) :
    m.id ∉ s.erased ∧ ∃ x ∈ s.catalog, x.key ∈ b.pins ∧ x.member = m := by
  obtain ⟨alive,row,member,identity⟩ := authenticated (selfContained ok mem)
  simp [selected] at member
  exact ⟨alive,row,member.1,member.2,identity⟩

#print axioms anchored
#print axioms selfContained
#print axioms physical

end Wvn.ReleaseEvidence
