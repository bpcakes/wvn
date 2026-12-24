import CatalogAudit
import FileRead
import ChunkBudget

/- PS-WIRE-PACK-01..03. After complete catalog admission, lookup succeeds
   exactly for the indexed algorithm, bytes and role. This includes duplicate
   copies in different incarnations. Successful reads use the same cut for
   every chunk. Provider persistence and allocation are separate duties. -/
namespace Wvn.AuthenticatedFile
open CatalogFrame (Source octets)
open CatalogAudit (key verify)
open PackLookup (member Cut Codec)
open EntryMerkle (Hash)
open SequenceWire (Digest)

variable {hash : Hash} {codec : Codec} {sources : List Source} {ps : Cut}

def indexed (ps : Cut) (target : Digest) (k : Nat) :=
  ∃ p ∈ ps, ∃ e ∈ p.entries, p.footer.alg = target.alg ∧
    e.id = octets target.bytes ∧ e.row.kind = k

theorem decodedId (alg : p.footer.alg = d.alg) (hit : e.id = octets d.bytes) :
    key p e = d := by
  cases d
  simp [key,hit,octets,alg,Function.comp_def]

theorem present (h : verify hash codec repo sources = some ps)
    (id : indexed ps d k) : ∃ bs, member hash codec ps d k = some bs := by
  obtain ⟨_,_,_,every⟩ := CatalogAudit.checked h
  obtain ⟨p,pm,e,em,alg,same,kind⟩ := id
  have found : (CoreDirectory.lookup p.footer p.entries d.alg (octets d.bytes) k).isSome := by
    simpa [CoreDirectory.lookup,alg,List.find?_isSome] using
      (show ∃ a ∈ p.entries, a.id = octets d.bytes ∧ a.row.kind = k from ⟨e,em,same,kind⟩)
  obtain ⟨a,lookup⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨_,m,_⟩ := CoreDirectory.role lookup
  obtain ⟨_,_,_,_,env,_,_,parse,_⟩ := CatalogAudit.allMembers h pm m
  have existsAt : PackLookup.locate ps d k ≠ none := by
    intro no
    have := List.findSome?_eq_none_iff.mp no p pm
    simp [CatalogFrame.read,lookup,parse] at this
  obtain ⟨⟨entry,envelope⟩,atKey⟩ := Option.ne_none_iff_exists'.mp existsAt
  obtain ⟨q,qm,read⟩ := PackLookup.located atKey
  obtain ⟨alg,mem,id,role,_,_,parsed⟩ := CatalogFrame.slice read
  obtain ⟨data,valid⟩ := every q qm entry mem
  simp [CatalogAudit.record,parsed,guard,Option.bind_eq_some_iff] at valid
  rw [decodedId alg id,role,alg] at valid
  exact ⟨data,by simp [member,guard,atKey,valid.1,valid.2.1,valid.2.2]⟩

theorem iffIndexed (h : verify hash codec repo sources = some ps) :
    (member hash codec ps d k).isSome = true ↔ indexed ps d k := by
  constructor
  · intro ok
    obtain ⟨bs,read⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨p,pm,_,alg,e,em,id,kind,_⟩ :=
      PackLookup.physical (CatalogAudit.checked h).1 read
    exact ⟨p,pm,e,em,alg,id,kind⟩
  · intro hit
    exact Option.isSome_iff_exists.mpr (present h hit)

def fetch (hash : Hash) (codec : Codec) (g : FastCDC.Gear) (repo : String)
    (sources : List Source) (blob rep : Digest) (size : Nat) : Option ByteArray := do
  let ps ← verify hash codec repo sources
  FileRead.read hash codec g ps blob rep size

theorem authority (h : fetch hash codec g repo sources blob rep n = some data) :
    data.size = n ∧ n ≤ 68719476736 ∧ hash blob.alg data = some blob.bytes ∧
    ∃ ps, verify hash codec repo sources = some ps ∧
      ((n ≤ 262144 ∧ blob = rep ∧ indexed ps blob 3) ∨
      (262144 < n ∧ indexed ps rep 2 ∧ FileRead.assembled hash codec g ps blob rep n data ∧
       ∃ bounded, ChunkBudget.bounded g FastCDC.initial data.data.toList = some bounded ∧
        ChunkBudget.needed bounded ≤ 16384)) := by
  obtain ⟨ps,ok,read⟩ := Option.bind_eq_some_iff.mp h
  by_cases small : n ≤ 262144
  · obtain ⟨eq,len,hit,auth⟩ := FileRead.whole read small
    exact ⟨len,by omega,auth,ps,ok,.inl ⟨small,eq,(iffIndexed ok).mp (by simp [hit])⟩⟩
  obtain ⟨assembly,len,limit,auth⟩ := FileRead.joined read (by omega)
  refine ⟨len,limit,auth,ps,ok,.inr ⟨by omega,?_,assembly,?_⟩⟩
  · obtain ⟨raw,m,hit,_⟩ := assembly
    exact (iffIndexed ok).mp (by simp [hit])
  · simp [FileRead.read,small,guard,Option.bind_eq_some_iff] at read
    obtain ⟨raw,_,m,_,_,xs,joined,rfl⟩ := read
    obtain ⟨b,good,_⟩ := ChunkBudget.allFiles joined
    exact ⟨b,by simpa [PackLookup.buf] using good,(ChunkBudget.limit good).2⟩

theorem pieceRole (h : verify hash codec repo sources = some ps)
    (f : FileRead.assembled hash codec g ps blob rep n data)
    (look : member hash codec ps rep 2 = some raw) (parsed : CoreManifest.parse raw = some m)
    (x : CoreManifest.Piece) (used : x ∈ m.pieces) : indexed ps x.key 4 := by
  obtain ⟨_,_,hit,check,_,_,_,each⟩ := f
  cases Option.some.inj (hit.symm.trans look)
  cases Option.some.inj (check.symm.trans parsed)
  obtain ⟨_,read,_⟩ := each x used
  exact (iffIndexed h).mp (by simp [read])

#print axioms decodedId
#print axioms present
#print axioms iffIndexed
#print axioms authority
#print axioms pieceRole

end Wvn.AuthenticatedFile
