import DependencyWalk
import PinnedArtifacts
/- §§3.1, 3.2 and 9.1. Use the authenticated selection to relate
   logical closure to the record's own physical keys at any cut. -/
namespace Wvn.PhysicalClosure
open PinnedArtifacts PackCatalog JournalProjection

def need (index : DependencyWalk.Index) (roots : List Nat) (m : Nat) :=
  ∃ root ∈ roots, Graph.Reach (DependencyWalk.edge index) root m

def locations (repo : Nat) (pins : List Nat) : List Pack :=
  pins.map fun p => (repo,p)

structure Verified (c : Catalog) (index : DependencyWalk.Index) (repo : Nat)
    (active : Pack → Prop) (roots pins : List Nat) : Prop where
  keys : ∀ p ∈ pins, active (repo,p) ∧ usable c (repo,p)
  rows : ∀ m r, index.lookup m = some r → r.repo = repo → r.verified = true →
    listed c.digest c.bytes (c.metadata (repo,r.pack)).key m
  checks : ∀ root ∈ roots, DependencyWalk.check index repo root pins = true

variable {c : Catalog} {index : DependencyWalk.Index} {roots pins : List Nat}

theorem selfContained (ok : Verified c index repo active roots pins) :
    beforeJournal c active repo (locations repo pins) (need index roots) := by
  refine ⟨?_,?_,?_⟩
  · intro p hit
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
    exact ok.keys i mem
  · intro p hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    rfl
  · rintro m ⟨root,found,path⟩
    obtain ⟨r,row,same,verified,hit⟩ := DependencyWalk.pinned (ok.checks root found) path
    exact ⟨(repo,r.pack),List.mem_map_of_mem hit,rfl,(ok.keys _ hit).2,
      ok.rows m r row same verified⟩

theorem physical (ok : Verified c index repo active roots pins) (required : need index roots m) :
    ∃ p ∈ locations repo pins, active p ∧ p.1 = repo ∧ usable c p ∧
      ∃ body i record, Located c.digest c.bytes (c.metadata p).key m body i record := by
  obtain ⟨p,hit,live,same,valid,listed⟩ := activeMember (selfContained ok) required
  exact ⟨p,hit,live,same,valid,locate listed⟩

theorem exactMembers (ok : Verified c index repo active roots pins) :
    need index roots m ↔ ∃ root ∈ roots, m ∈ DependencyWalk.walk index root := by
  constructor
  · rintro ⟨root,found,path⟩
    exact ⟨root,found,(DependencyWalk.closed (ok.checks root found)).mpr path⟩
  · rintro ⟨root,found,hit⟩
    exact ⟨root,found,DependencyWalk.reach hit⟩

#print axioms selfContained
#print axioms physical
#print axioms exactMembers
end Wvn.PhysicalClosure
