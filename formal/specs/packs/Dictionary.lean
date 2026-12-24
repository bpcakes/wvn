import AuthenticatedFile
/- PS-WIRE-PACK-01..03. The final physical dependency of a compressed
   member is a raw kind 5 record. Only a ChunkManifest can first walk
   to a kind 4 Chunk. Both selections are scoped to one admitted cut. -/
namespace Wvn.Dictionary
open PackLookup (Codec Cut buf member expand)
open EntryMerkle (Hash)
open SequenceWire (Digest)
open AuthenticatedFile (indexed)

variable {h : Hash} {c : Codec} {ps : Cut}

def Raw (h : Hash) (ps : Cut) (repo : String) (alg : Nat) (id : List UInt8)
    (bytes : ByteArray) : Prop :=
  bytes.size ≤ 65536 ∧ h alg bytes = some (buf id) ∧
  ∃ p ∈ ps, ∃ e env, p.repo = repo ∧ p.footer.alg = alg ∧
    CatalogFrame.read p ⟨alg,buf id⟩ 5 = some (e,env) ∧
    e.row.kind = 5 ∧ env.flags = 0 ∧ env.dictionary = none ∧ bytes = buf env.data

theorem terminal (loaded : PackLookup.catalog h repo src = some ps)
    (ok : PackLookup.dictionary h ps ⟨alg,buf ref⟩ = some bs) :
    Raw h ps repo alg ref bs ∧ indexed ps ⟨alg,buf ref⟩ 5 := by
  obtain ⟨size,digest,p,pm,e,u,read,raw,empty,bytes⟩ := PackLookup.levelZero ok
  obtain ⟨_,_,inspection⟩ := PackLookup.loaded loaded pm
  obtain ⟨a,m,key,k,_⟩ := CatalogFrame.slice read
  exact ⟨⟨size,digest,p,pm,e,u,(CatalogFrame.bound inspection).1,a,read,k,raw,empty,bytes⟩,
    p,pm,e,m,a,key,k⟩

theorem supplied (loaded : PackLookup.catalog h repo src = some ps)
    (ok : expand h c ps alg env plain = some data) (uses : env.flags = 3) :
    ∃ id bytes, env.dictionary = some id ∧ Raw h ps repo alg id bytes ∧
      indexed ps ⟨alg,buf id⟩ 5 ∧
      c (some bytes) (buf env.data) plain = some (env.data.length,data) := by
  obtain ⟨id,b,name,read,_,_,decode⟩ := PackLookup.usedDictionary ok uses
  obtain ⟨raw,hit⟩ := terminal loaded read
  exact ⟨id,b,name,raw,hit,decode⟩

theorem everyCopy (live : CatalogAudit.verify h c repo src = some ps)
    (pack : p ∈ ps) (entry : e ∈ p.entries)
    (frame : CoreEnvelope.parse p.footer e.row (CatalogFrame.bytesAt p e) = some env)
    (uses : env.flags = 3) :
    ∃ id bytes, env.dictionary = some id ∧ Raw h ps repo p.footer.alg id bytes ∧
      indexed ps ⟨p.footer.alg,buf id⟩ 5 := by
  obtain ⟨_,_,_,_,u,_,_,parsed,ok,_⟩ := CatalogAudit.allMembers live pack entry
  cases Option.some.inj (parsed.symm.trans frame)
  obtain ⟨id,bs,name,raw,hit,_⟩ := supplied (CatalogAudit.checked live).1 ok uses
  exact ⟨id,bs,name,raw,hit⟩

theorem missing (loaded : PackLookup.catalog h repo src = some ps)
    (uses : env.flags = 3) (dict : env.dictionary = some ref)
    (absent : ¬ indexed ps ⟨alg,buf ref⟩ 5) : expand h c ps alg env n = none := by
  cases ok : expand h c ps alg env n with
  | none => rfl
  | some _ =>
    obtain ⟨id,_,name,_,hit,_⟩ := supplied loaded ok uses
    cases Option.some.inj (name.symm.trans dict)
    exact False.elim (absent hit)

-- This relation covers the physical dependencies of the file reader.
-- Tree, ScopeManifest and RevisionHeader graph traversal is separate.
inductive Step : Nat → Nat → Prop
  | chunk : Step 2 4
  | dict (nonDict : kind ≠ 5) : Step kind 5

def fuel (role : Nat) := if role = 2 then 2 else if role = 5 then 0 else 1

theorem decreases (s : Step a b) : fuel b < fuel a := by
  cases s <;> simp [fuel] <;> split <;> omega

inductive Walk : Nat → Nat → Nat → Prop
  | stop : Walk role 0 role
  | more : Step a b → Walk b n z → Walk a (n+1) z

theorem twoHops (w : Walk a n b) : n + fuel b ≤ fuel a ∧ n ≤ 2 := by
  have max : ∀ i, fuel i ≤ 2 := by intro i; unfold fuel; split <;> first | decide | split <;> decide
  induction w with
  | stop => simp
  | @more next last count final s _ ih =>
    have smaller := decreases s
    have := max next
    omega

#print axioms terminal
#print axioms supplied
#print axioms everyCopy
#print axioms missing
#print axioms decreases
#print axioms twoHops

end Wvn.Dictionary
