import CatalogFrame
import RecordEquality
/- PS-WIRE-PACK-01..03. One Repository cut is checked before lookup.
   Dictionaries are read only as authenticated raw kind 5. Dictionary
   identifiers use the enclosing Pack algorithm. The codec observation is
   for one frame with the exact dictionary and output limit. -/
namespace Wvn.PackLookup
open CatalogFrame (Pack Source)
open CoreDirectory (Entry)
open CoreEnvelope (Envelope)
open EntryMerkle (Hash)
open SequenceWire (Digest)
abbrev Cut := List Pack
abbrev Codec := Option ByteArray → ByteArray → Nat → Option (Nat × ByteArray)

def buf (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
def catalog (hash : Hash) (repo : String) (inputs : List Source) := inputs.mapM (CatalogFrame.inspect hash repo)
def metadata (p : Pack) :=
  CatalogFrame.canonical p.repo p.key (buf (p.footer.checksum.map UInt8.ofFin)) p.wid p.footer p.raw.size

def matchesMeta (p : Pack) (m : WireCbor.Data) :=
  RecordEquality.same 32 (metadata p) m

def locate (ps : Cut) (target : Digest) (kind : Nat) :=
  ps.findSome? fun p => CatalogFrame.read p target kind

def dictionary (hash : Hash) (ps : Cut) (target : Digest) : Option ByteArray := do
  let (_,env) ← locate ps target 5
  let data := buf env.data
  guard (MemberInput.identify hash target.alg 5 data = some target)
  return data

def fetch (hash : Hash) (ps : Cut) (alg : Nat) : Option (List UInt8) → Option (Option ByteArray)
  | none => some none
  | some idBytes => (dictionary hash ps ⟨alg,buf idBytes⟩).map some

def decompress (decode : Codec) (dict : Option ByteArray) (payload : List UInt8) (n : Nat) := do
  guard (CoreEnvelope.zipped n payload)
  let (consumed,bytes) ← decode dict (buf payload) n
  guard (consumed = payload.length ∧ bytes.size = n)
  return bytes

def expand (hash : Hash) (decode : Codec) (ps : Cut) (alg : Nat)
    (env : Envelope) (n : Nat) : Option ByteArray := do
  if env.flags = 0 then return buf env.data
  let dict ← fetch hash ps alg env.dictionary
  guard (env.flags = (if dict.isSome then 3 else 1))
  -- The shrinkage test includes the dictionary ID in stored size.
  guard (64 < n ∧ env.data.length + (env.dictionary.getD []).length < n)
  decompress decode dict env.data n

def member (hash : Hash) (decode : Codec) (ps : Cut) (target : Digest)
    (kind : Nat) : Option ByteArray := do
  let (e,env) ← locate ps target kind
  let bytes ← expand hash decode ps target.alg env e.row.plain
  guard (bytes.size = e.row.plain ∧ MemberInput.identify hash target.alg kind bytes = some target)
  return bytes

variable {hash : Hash} {ps : Cut} {inputs : List Source} {decode : Codec}

theorem loaded (ok : catalog hash repo inputs = some ps) (m : p ∈ ps) :
    ∃ src ∈ inputs, CatalogFrame.inspect hash repo src = some p := by
  induction inputs generalizing ps with
  | nil => simp [catalog] at ok; simp [ok] at m
  | cons a xs ih =>
    simp [catalog,List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,qs,more,rfl⟩ := ok
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨s,mem,read⟩ := ih more m
      exact ⟨s,List.mem_cons_of_mem _ mem,read⟩

theorem located (hit : locate ps d k = some (e,env)) :
    ∃ p ∈ ps, CatalogFrame.read p d k = some (e,env) := by
  obtain ⟨l,p,r,eq,read,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨p,eq ▸ List.mem_append_right l List.mem_cons_self,read⟩

theorem levelZero (ok : dictionary hash ps d = some bytes) :
    bytes.size ≤ 65536 ∧ hash d.alg bytes = some d.bytes ∧
    ∃ p ∈ ps, ∃ e env, CatalogFrame.read p d 5 = some (e,env) ∧
      env.flags = 0 ∧ env.dictionary = none ∧ bytes = buf env.data := by
  simp [dictionary,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,env,hit,checked,rfl⟩ := ok
  obtain ⟨p,mem,read⟩ := located hit
  obtain ⟨_,_,_,kind,_,_,parse⟩ := CatalogFrame.slice read
  obtain ⟨flags,none,len,bound⟩ := CoreEnvelope.rawDictionary parse kind
  exact ⟨by simpa [buf,ByteArray.size,len] using bound,MemberInput.dataRaw checked (.inr (.inr rfl)),
    p,mem,e,env,read,flags,none,rfl⟩

theorem singleFrame (ok : decompress decode dict payload n = some bytes) :
    CoreEnvelope.zipped n payload = true ∧ decode dict (buf payload) n = some (payload.length,bytes) ∧
      bytes.size = n := by
  simp [decompress,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨shape,consumed,read,eq,len⟩ := ok
  exact ⟨shape,eq ▸ read,len⟩

theorem dictBinding (ok : fetch hash ps alg ident = some (some bytes)) :
    ∃ xs, ident = some xs ∧ dictionary hash ps ⟨alg,buf xs⟩ = some bytes := by
  cases ident <;> simp [fetch] at *
  exact ok

theorem readMember (ok : member hash decode ps target k = some bytes) :
    MemberInput.identify hash target.alg k bytes = some target ∧
    ∃ e env, locate ps target k = some (e,env) ∧ bytes.size = e.row.plain ∧
      expand hash decode ps target.alg env e.row.plain = some bytes := by
  simp [member,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,env,hit,expanded,size,identity⟩ := ok
  exact ⟨identity,e,env,hit,size,expanded⟩

theorem physical (loadedCut : catalog hash repo inputs = some ps)
    (ok : member hash decode ps target k = some bytes) :
    ∃ p ∈ ps, p.repo = repo ∧ p.footer.alg = target.alg ∧
      ∃ e ∈ p.entries, e.id = CatalogFrame.octets target.bytes ∧ e.row.kind = k ∧
        bytes.size = e.row.plain ∧ e.row.offset + e.row.compressed ≤ p.footer.offset := by
  obtain ⟨_,e,env,hit,size,_⟩ := readMember ok
  obtain ⟨p,mem,read⟩ := located hit
  obtain ⟨src,_,verified⟩ := loaded loadedCut mem
  obtain ⟨alg,m,eq,kind,le,_⟩ := CatalogFrame.slice read
  exact ⟨p,mem,(CatalogFrame.bound verified).1,alg,e,m,eq,kind,size,le⟩

theorem compressed (ok : expand hash decode ps alg env n = some data) (mode : env.flags ≠ 0) :
    64 < n ∧ env.data.length + (env.dictionary.getD []).length < n ∧
    ∃ dict, fetch hash ps alg env.dictionary = some dict ∧
      env.flags = (if dict.isSome then 3 else 1) ∧ CoreEnvelope.zipped n env.data = true ∧
      decode dict (buf env.data) n = some (env.data.length,data) ∧ data.size = n := by
  simp [expand,mode,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨dict,used,flag,⟨size,lt⟩,decoded⟩ := ok
  exact ⟨size,lt,dict,used,flag,singleFrame decoded⟩

theorem usedDictionary (ok : expand hash decode ps alg env n = some data) (mode : env.flags = 3) :
    ∃ ident bytes, env.dictionary = some ident ∧
      dictionary hash ps ⟨alg,buf ident⟩ = some bytes ∧
      bytes.size ≤ 65536 ∧ hash alg bytes = some (buf ident) ∧
      decode (some bytes) (buf env.data) n = some (env.data.length,data) := by
  obtain ⟨_,_,dict,binding,flag,_,decode,_⟩ := compressed ok (by omega)
  cases dict with
  | none => simp [mode] at flag
  | some bytes =>
    obtain ⟨ident,h,read⟩ := dictBinding binding
    obtain ⟨sz,verified,_⟩ := levelZero read
    exact ⟨ident,bytes,h,read,sz,verified,decode⟩

#print axioms loaded
#print axioms located
#print axioms levelZero
#print axioms singleFrame
#print axioms dictBinding
#print axioms readMember
#print axioms physical
#print axioms compressed
#print axioms usedDictionary

end Wvn.PackLookup
