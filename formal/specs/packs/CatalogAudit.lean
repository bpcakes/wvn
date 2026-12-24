import PackLookup

/- PS-CORE-05, PS-WIRE-PACK-01..03. Validate all representations,
   including copies that a first-match lookup would not select. These
   checks bind bytes to IDs. Signatures and membership in the historical
   cut are checked at the next layer. -/
namespace Wvn.CatalogAudit
open EntryMerkle (Hash)
open CatalogFrame (Pack Source octets)
open CoreDirectory (Entry)
open PackLookup (Codec Cut)
open SequenceWire (Digest)

def key (p : Pack) (e : Entry) : Digest :=
  ⟨p.footer.alg,⟨(e.id.map UInt8.ofFin).toArray⟩⟩

theorem exactId : octets (key p e).bytes = e.id := by
  simp [octets,key,Function.comp_def]

def record (hash : Hash) (codec : Codec) (ps : Cut) (p : Pack) (e : Entry) :
    Option ByteArray := do
  let env ← CoreEnvelope.parse p.footer e.row (CatalogFrame.bytesAt p e)
  let data ← PackLookup.expand hash codec ps p.footer.alg env e.row.plain
  guard (data.size = e.row.plain ∧
    MemberInput.identify hash p.footer.alg e.row.kind data = some (key p e))
  return data

def verify (hash : Hash) (codec : Codec) (repo : String) (inputs : List Source) : Option Cut := do
  let ps ← PackLookup.catalog hash repo inputs
  guard ((ps.map Pack.key).Nodup ∧ (ps.map Pack.incarnation).Nodup)
  guard (ps.all fun p => p.entries.all fun e => (record hash codec ps p e).isSome)
  return ps

variable {hash : Hash} {codec : Codec} {ps : Cut} {inputs : List Source}

theorem checked (ok : verify hash codec repo inputs = some ps) :
    PackLookup.catalog hash repo inputs = some ps ∧
    (ps.map Pack.key).Nodup ∧ (ps.map Pack.incarnation).Nodup ∧
    ∀ p ∈ ps, ∀ e ∈ p.entries, ∃ data, record hash codec ps p e = some data := by
  simp [verify,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,cuts,⟨keys,ids⟩,good,rfl⟩ := ok
  refine ⟨cuts,keys,ids,?_⟩
  intro p h e m
  exact Option.ne_none_iff_exists'.mp (good p h e m)

theorem allMembers (ok : verify hash codec repo inputs = some ps)
    (pm : p ∈ ps) (em : e ∈ p.entries) :
    p.repo = repo ∧ p.raw.size ≤ 155452480 ∧
    e.row.offset + e.row.compressed ≤ p.footer.offset ∧
    e.row.plain ≤ CorePack.cap e.row.kind ∧
    ∃ env data msg, CoreEnvelope.parse p.footer e.row (CatalogFrame.bytesAt p e) = some env ∧
      PackLookup.expand hash codec ps p.footer.alg env e.row.plain = some data ∧
      data.size = e.row.plain ∧ MemberInput.preimage hash e.row.kind data = some msg ∧
      hash p.footer.alg msg = some (key p e).bytes := by
  obtain ⟨catalog,_,_,proof⟩ := checked ok
  obtain ⟨_,_,src⟩ := PackLookup.loaded catalog pm
  obtain ⟨data,hit⟩ := proof p pm e em
  simp [record,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨env,parse,expand,length,id⟩ := hit
  obtain ⟨_,_,msg,input,auth⟩ := MemberInput.exactInput id
  obtain ⟨localRepo,_,size,_⟩ := CatalogFrame.bound src
  have limits := (CoreEnvelope.decodedBounds parse).1
  exact ⟨localRepo,size,(CorePack.rowRead limits).2.1,(CorePack.allocation limits).1,
         env,data,msg,parse,expand,length,input,auth⟩

theorem dictionary (ok : record hash codec ps p e = some data)
    (parsed : CoreEnvelope.parse p.footer e.row (CatalogFrame.bytesAt p e) = some env)
    (mode : env.flags = 3) :
    ∃ ident bytes, env.dictionary = some ident ∧ bytes.size ≤ 65536 ∧
      hash p.footer.alg bytes = some (PackLookup.buf ident) ∧
      codec (some bytes) (PackLookup.buf env.data) e.row.plain = some (env.data.length,data) := by
  simp [record,parsed,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨id,b,name,_,size,check,call⟩ := PackLookup.usedDictionary ok.1 mode
  exact ⟨id,b,name,size,check,call⟩

#print axioms exactId
#print axioms checked
#print axioms allMembers
#print axioms dictionary

end Wvn.CatalogAudit
