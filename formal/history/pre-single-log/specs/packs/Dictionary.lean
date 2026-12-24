import PackCatalog
/- A verified physical representation must disclose its dictionary edge.
   A referenced dictionary is identified by its immutable BlobId in the
   same Repository, with up to 64 KiB of raw dictionary bytes. This information
   cannot be inferred from compressed and uncompressed lengths alone. -/
namespace Wvn.Dictionary
open PackCatalog PackFormat PackBytes PhysicalKey Store Graph

inductive Encoding where
  | raw
  | compressed (dictionary : Option Nat)
  deriving DecidableEq

def uses (codec : Key → Nat → Encoding) (k : Key) (m d : Nat) :=
  codec k m = .compressed (some d)

structure Complete (codec : Key → Nat → Encoding) (edges : Nat → Nat → Nat → Prop)
    (d : Digest) (objects : Objects) : Prop where
  recorded : ∀ k m id, listed d objects k m → uses codec k m id → edges k.repo m id
  raw : ∀ k m id, listed d objects k m → uses codec k m id →
    ∀ p body i r, p.repo = k.repo → Located d objects p id body i r →
      codec p id = .raw ∧ p.kind = .data ∧ r.kind = 5 ∧ r.packed = r.plain+3 ∧ r.plain ≤ 65536

variable {codec : Key → Nat → Encoding} {edges : Nat → Nat → Nat → Prop}
variable {d : Digest} {objects : Objects} {k p : Key} {m id : Nat}

theorem depthZero (ok : Complete codec edges d objects)
    (frame : listed d objects k m) (required : uses codec k m id)
    (localPack : p.repo = k.repo) (dictionary : listed d objects p id) :
    codec p id = .raw ∧ ∀ next, ¬uses codec p id next := by
  obtain ⟨body,i,r,row⟩ := locate dictionary
  have raw := (ok.raw _ _ _ frame required _ _ _ _ localPack row).1
  exact ⟨raw,by simp [uses,raw]⟩

theorem acyclic (ok : Complete codec edges d objects) (frame : listed d objects k m) :
    ¬uses codec k m m := by
  intro self
  exact (depthZero ok frame self rfl frame).2 m self

theorem fromPublished (ok : Complete codec edges d objects)
    {s : World Member Key} (history : History (child edges) (inside (listed d objects)) s)
    {root obj : Member} (current : s.idx.roots root) (path : Reach (child edges) root obj)
    (frame : listed d objects k obj.id) (localPack : k.repo = obj.repo)
    (required : uses codec k obj.id id) :
    ∃ p body i r, p.repo = k.repo ∧ s.idx.active p ∧ s.bytes p ∧ ¬ s.deleting p ∧
      Located d objects p id body i r ∧ codec p id = .raw ∧ p.kind = .data ∧
      r.kind = 5 ∧ r.plain ≤ 65536 ∧ (Range.get (objects p) r.offset r.packed).length = r.plain+3 := by
  have link := ok.recorded _ _ _ frame required
  rw [localPack] at link
  have dep : Reach (child edges) root ⟨obj.repo,id⟩ := .edge path ⟨rfl,link⟩
  obtain ⟨p,body,i,r,repo,active,data,openKey,row⟩ := published history current dep
  have same := repo.trans ((repoPreserved path).symm.trans localPack.symm)
  obtain ⟨raw,kind,tag,size,plain⟩ := ok.raw _ _ _ frame required _ _ _ _ same row
  exact ⟨p,body,i,r,same,active,data,openKey,row,raw,kind,tag,plain,row.complete.trans size⟩

-- The raw dictionary requirement is a semantic guard. Size equality by
-- itself does not distinguish an encoded value with the same byte count.
theorem lengthAlone (classify : Nat → Nat → Encoding) :
    classify 65536 65536 ≠ .raw ∨ classify 65536 65536 ≠ .compressed (some 0) := by
  cases h : classify 65536 65536 <;> simp

#print axioms depthZero
#print axioms acyclic
#print axioms fromPublished
#print axioms lengthAlone
end Wvn.Dictionary
