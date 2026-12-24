import AuthenticatedFile
import RedactionAuthority

/- PS-CORE-05. An authenticated directory stores the physical
   key, widx_digest, digest and role of each checked member. It contains no payloads.
   The signer attests to the exact directory before retiring a key.
   Prior and own keys come from the historical slot, never from a
   later search of the surviving catalog. -/
namespace Wvn.ArchiveDirectory
open SequenceWire (Digest)
open CatalogFrame (Pack)
open PackLookup (Cut Codec member)
open EntryMerkle (Hash)
open CatalogAudit (verify key)
open AuthenticatedFile (indexed)

abbrev Label := Digest × Nat

structure Listing where
  repo : String
  address : String
  wid : Digest
  entries : List Label
  deriving DecidableEq

def extract (p : Pack) : Listing :=
  ⟨p.repo,p.key,p.wid,p.entries.map fun e => (key p e,e.row.kind)⟩

def capture (ps : Cut) := ps.map extract

def has (xs : List Listing) (a : Label) := ∃ x ∈ xs, a ∈ x.entries

def contains (xs : List Listing) (a : Label) :=
  xs.any fun x => decide (a ∈ x.entries)

theorem exactMember : contains xs a = true ↔ has xs a := by
  simp [contains,has]

theorem recorded :
    (d,k) ∈ (extract p).entries ↔
      ∃ e ∈ p.entries, p.footer.alg = d.alg ∧ e.id = CatalogFrame.octets d.bytes ∧ e.row.kind = k := by
  simp only [extract,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨e,mem,rfl,rfl⟩
    exact ⟨e,mem,rfl,(CatalogAudit.exactId).symm,rfl⟩
  · rintro ⟨e,mem,alg,hit,rfl⟩
    exact ⟨e,mem,AuthenticatedFile.decodedId alg hit,rfl⟩

theorem observed : has (capture ps) (d,k) ↔ indexed ps d k := by
  constructor
  · rintro ⟨x,h,id⟩
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact ⟨p,m,recorded.mp id⟩
  · rintro ⟨p,m,occ⟩
    exact ⟨extract p,List.mem_map.mpr ⟨p,m,rfl⟩,recorded.mpr occ⟩

variable {hash : Hash} {codec : Codec}

theorem resolves (ok : verify hash codec repo sources = some ps) :
    contains (capture ps) (d,k) = true ↔ (member hash codec ps d k).isSome = true := by
  rw [exactMember,observed,AuthenticatedFile.iffIndexed ok]

structure Slot where
  repo : String
  prior : List String
  own : List String

def allowed (s : Slot) (x : Listing) :=
  decide (x.repo = s.repo ∧ (x.address ∈ s.prior ∨ x.address ∈ s.own))

def admits (s : Slot) (sealedRows : List Listing) (a : Label) :=
  contains (sealedRows.filter (allowed s)) a

theorem witness :
    admits s rows a = true ↔ ∃ x ∈ rows, x.repo = s.repo ∧
      (x.address ∈ s.prior ∨ x.address ∈ s.own) ∧ a ∈ x.entries := by
  simp [admits,exactMember,has,allowed,and_assoc]

theorem noSibling (missing : ∀ x ∈ rows, a ∈ x.entries → x.repo = s.repo →
    x.address ∉ s.prior ∧ x.address ∉ s.own) : admits s rows a = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨x,hit,repo,good,m⟩ := witness.mp valid
  obtain ⟨a,b⟩ := missing x hit m repo
  exact good.elim a b

def authentic (s : Slot) (rows : List Listing) (ps : Cut) :=
  ∀ x, x ∈ rows.filter (allowed s) ↔ x ∈ capture ps

theorem sameRead (ok : verify hash codec repo inputs = some prior)
    (sealedAtCut : authentic s rows prior) :
    admits s rows (d,k) = true ↔ (member hash codec prior d k).isSome = true := by
  rw [← resolves ok,admits,exactMember,exactMember]
  constructor
  · rintro ⟨x,hit,mem⟩
    exact ⟨x,(sealedAtCut x).mp hit,mem⟩
  · rintro ⟨x,hit,mem⟩
    exact ⟨x,(sealedAtCut x).mpr hit,mem⟩

def fresh (s : Slot) (xs : List Listing) := ∀ x ∈ xs, allowed s x = false

theorem extended (atCut : authentic s rows ps) (new : fresh s extra) :
    authentic s (rows ++ extra) ps := by
  intro x
  rw [List.filter_append,List.mem_append,atCut]
  have no : x ∉ extra.filter (allowed s) := by
    intro hit
    obtain ⟨m,h⟩ := List.mem_filter.mp hit
    rw [new x m] at h
    contradiction
  simp [no]
def atSlot (repo : String) (prior own : Cut) : Slot :=
  ⟨repo,prior.map Pack.key,own.map Pack.key⟩

theorem issued (owners : ∀ p ∈ prior ++ own, p.repo = repo) :
    authentic (atSlot repo prior own) (capture (prior ++ own)) (prior ++ own) := by
  intro x
  rw [List.mem_filter]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp h
  subst x
  apply decide_eq_true
  refine ⟨owners p mem,?_⟩
  rcases List.mem_append.mp mem with left|right
  · exact Or.inl (List.mem_map.mpr ⟨_,left,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,right,rfl⟩)

theorem disjoint (sep : ∀ p ∈ extra, p.key ∉ prior.map Pack.key ∧ p.key ∉ own.map Pack.key) :
    fresh (atSlot repo prior own) (capture extra) := by
  intro x mem
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
  exact decide_eq_false fun h => h.2.elim (sep p pm).1 (sep p pm).2

theorem originalRead (ok : verify hash codec repo inputs = some (prior ++ own))
    (owners : ∀ p ∈ prior ++ own, p.repo = repo)
    (sep : ∀ p ∈ extra, p.key ∉ prior.map Pack.key ∧ p.key ∉ own.map Pack.key) :
    admits (atSlot repo prior own) (capture (prior ++ own) ++ capture extra) (d,k) = true ↔
      (member hash codec (prior ++ own) d k).isSome = true := by
  exact sameRead ok (extended (issued owners) (disjoint sep))

#print axioms exactMember
#print axioms recorded
#print axioms observed
#print axioms resolves
#print axioms witness
#print axioms noSibling
#print axioms sameRead
#print axioms extended
#print axioms issued
#print axioms disjoint
#print axioms originalRead

end Wvn.ArchiveDirectory
