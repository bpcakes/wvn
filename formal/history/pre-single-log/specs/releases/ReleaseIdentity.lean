import Sponsor
/- §9.1. The decoded immutable Release is shared by the journal and
   the verification ledger. Artifacts are named, ordered map entries.
   The complete signed payload includes provenance and version metadata. -/
namespace Wvn.ReleaseIdentity

inductive ArtifactDescriptor where
  | internalBlob (blob artifactKind metadata : Nat)
  | externalDigestUri (uri digest artifactKind metadata : Nat)
  deriving DecidableEq

structure Bundle where
  repo : Nat
  id : Nat
  revision : Nat
  tree : Nat
  buildReceipt : Nat
  envFingerprint : Nat
  versionMeta : Nat
  provenance : Capabilities.Provenance
  artifacts : List (Nat × ArtifactDescriptor)
  deriving DecidableEq

def Unique (b : Bundle) := (b.artifacts.map Prod.fst).Nodup

theorem singleName (ok : Unique b) (one : (name,x) ∈ b.artifacts)
    (two : (name,y) ∈ b.artifacts) : x = y := by
  have unique : ∀ xs : List (Nat × ArtifactDescriptor), (xs.map Prod.fst).Nodup →
      (name,x) ∈ xs → (name,y) ∈ xs → x = y := by
    intro xs
    induction xs with
    | nil => simp
    | cons h t ih =>
      intro distinct first second
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp first with eq | left
      · subst h
        rcases List.mem_cons.mp second with eq | right
        · exact (Prod.mk.inj eq).2.symm
        · exact False.elim (absent (List.mem_map.mpr ⟨_,right,rfl⟩))
      · rcases List.mem_cons.mp second with eq | right
        · subst h
          exact False.elim (absent (List.mem_map.mpr ⟨_,left,rfl⟩))
        · exact ih tail left right
  exact unique _ ok one two

def Internal (b : Bundle) (root : Nat) :=
  ∃ name kind metadata, (name,ArtifactDescriptor.internalBlob root kind metadata) ∈ b.artifacts

theorem separate (ok : Unique b)
    (internal : (name,ArtifactDescriptor.internalBlob root kind metadata) ∈ b.artifacts)
    (external : (name,ArtifactDescriptor.externalDigestUri uri digest k m) ∈ b.artifacts) : False := by
  have := singleName ok internal external
  contradiction

#print axioms singleName
#print axioms separate
end Wvn.ReleaseIdentity
