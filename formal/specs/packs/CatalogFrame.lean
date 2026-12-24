import CoreReader
import MemberInput
import PackWire
/- PS-WIRE-PACK-02. Catalog admission binds the physical key, the ten
   fields, the fixed BLAKE3 checksum and the independent member algorithm.
   The wire format fixes pack_digest = [1, checksum].
   Only PackWire's path parser and lowercase formatter are reused. -/
namespace Wvn.CatalogFrame
open WireCbor (Data)
open CoreDirectory (Entry)
open CorePack (Footer)
open EntryMerkle (Hash)
open PackBytes (Bytes)

def octets (raw : ByteArray) : Bytes := raw.data.toList.map UInt8.toFin

structure Source where
  metadata : Data
  raw : ByteArray

structure Pack where
  repo : String
  key : String
  incarnation : String
  raw : ByteArray
  footer : Footer
  entries : List Entry
  wid : SequenceWire.Digest

def suffix (raw : ByteArray) : ByteArray :=
  ⟨(raw.data.toList.take (raw.size-64)).toArray⟩

def table (raw : ByteArray) (f : Footer) : ByteArray :=
  ⟨((suffix raw).data.toList.drop f.offset).toArray⟩

def canonical (repo key : String) (sum : ByteArray) (wid : SequenceWire.Digest) (f : Footer) (n : Nat) : Data :=
  .array [.text key,.text repo,.array [.nat 1,.bytes sum],wid.wire,.nat f.category,.nat f.alg,
    .nat n,.nat f.count,.nat f.offset,.nat f.index]

def location (repo : String) (m : Data) (checksum : ByteArray) (wid : SequenceWire.Digest) (f : Footer) (n : Nat) :
    Option (String × String) := do
  let .array (.text k :: _) := m | none
  let (hex,inc) ← PackWire.parts k repo f.category
  guard (hex = PackWire.hex checksum ∧ RecordCbor.fixed inc = true)
  guard (SignedRecords.packMeta m ∧ EntryLinks.eqBytes m (canonical repo k checksum wid f n))
  return (k,inc)

def inspect (hash : Hash) (repo : String) (src : Source) : Option Pack := do
  let sum ← hash 1 (suffix src.raw)
  let (f,entries) ← CoreReader.inspect (fun _ => octets sum) (octets sum) (octets src.raw)
  let wid ← MemberInput.identify hash f.alg 16 (table src.raw f)
  let (k,inc) ← location repo src.metadata sum wid f src.raw.size
  return ⟨repo,k,inc,src.raw,f,entries,wid⟩

variable {hash : Hash}

theorem size (bs : ByteArray) : (octets bs).length = bs.size := by
  simp [octets,ByteArray.size]

theorem located (ok : location repo metadata checksum wid f n = some (k,inc)) :
    k = PackWire.key repo f.category (PackWire.hex checksum) inc ∧ RecordCbor.fixed inc = true ∧
    SignedRecords.packMeta metadata = true ∧ EntryLinks.eqBytes metadata (canonical repo k checksum wid f n) = true := by
  unfold location at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨a,b,h,⟨eq,high⟩,⟨shape,same⟩,rfl,rfl⟩ := ok
    obtain ⟨bound,_,_⟩ := PackWire.binds h
    exact ⟨eq ▸ bound,high,shape,same⟩
  · contradiction

theorem inspected (ok : inspect hash repo x = some p) :
    repo = p.repo ∧ p.raw = x.raw ∧
    ∃ sum, hash 1 (suffix p.raw) = some sum ∧
      CoreReader.inspect (fun _ => octets sum) (octets sum) (octets p.raw) = some (p.footer,p.entries) ∧
      MemberInput.identify hash p.footer.alg 16 (table p.raw p.footer) = some p.wid ∧
      location repo x.metadata sum p.wid p.footer p.raw.size = some (p.key,p.incarnation) := by
  simp [inspect,Option.bind_eq_some_iff] at ok
  obtain ⟨sum,observed,foot,entries,read,wid,known,k,inc,loc,rfl⟩ := ok
  exact ⟨rfl,rfl,sum,observed,read,known,loc⟩

theorem directoryBound (ok : inspect hash repo x = some p) :
    CoreDirectory.validate p.footer p.entries (octets (table p.raw p.footer)) = true ∧
    MemberInput.identify hash p.footer.alg 16 (table p.raw p.footer) = some p.wid ∧
    hash p.footer.alg (MemberInput.message "wvn-widx-v1" (table p.raw p.footer)) = some p.wid.bytes := by
  obtain ⟨_,_,_,_,read,wid,_⟩ := inspected ok
  have columns := (CoreReader.integrity read).2.2.2
  rw [size] at columns
  refine ⟨?_,wid,MemberInput.retiredInput wid⟩
  simpa [table,suffix,octets,List.map_drop,List.map_take] using columns

theorem bound (ok : inspect hash repo x = some p) :
    p.repo = repo ∧ CorePack.valid p.footer p.raw.size = true ∧
      p.raw.size ≤ 155452480 ∧
    ∃ sum, hash 1 (suffix p.raw) = some sum ∧ sum.size = 32 ∧
      p.footer.checksum = octets sum ∧
      p.key = PackWire.key repo p.footer.category (PackWire.hex sum) p.incarnation ∧
      RecordCbor.fixed p.incarnation = true := by
  obtain ⟨owner,_,sum,actual,read,_,whereAt⟩ := inspected ok
  obtain ⟨same,_,valid,_⟩ := CoreReader.integrity read
  rw [size] at valid
  have limit := CorePack.total valid
  have len : p.footer.checksum.length = 32 := by
    have := of_decide_eq_true valid
    omega
  rw [same,size] at len
  have yes := located whereAt
  exact ⟨owner.symm,valid,limit.2.2.2,sum,actual,len,same,yes.1,yes.2.1⟩

def bytesAt (p : Pack) (e : Entry) :=
  (p.raw.extract e.row.offset (e.row.offset + e.row.compressed)).data.toList

def read (p : Pack) (key : SequenceWire.Digest) (kind : Nat) :
    Option (Entry × CoreEnvelope.Envelope) := do
  let e ← CoreDirectory.lookup p.footer p.entries key.alg (octets key.bytes) kind
  let env ← CoreEnvelope.parse p.footer e.row (bytesAt p e)
  return (e,env)

theorem slice (ok : read p key kind = some (e,env)) :
    p.footer.alg = key.alg ∧ e ∈ p.entries ∧ e.id = octets key.bytes ∧ e.row.kind = kind ∧
    e.row.offset + e.row.compressed ≤ p.footer.offset ∧
    (bytesAt p e).length = e.row.compressed ∧
    CoreEnvelope.parse p.footer e.row (bytesAt p e) = some env := by
  simp [read,Option.bind_eq_some_iff] at ok
  obtain ⟨hit,shape⟩ := ok
  obtain ⟨alg,m,eq,k⟩ := CoreDirectory.role hit
  obtain ⟨row,len⟩ := CoreEnvelope.decodedBounds shape
  exact ⟨alg,m,eq,k,(CorePack.rowRead row).2.1,len,shape⟩

theorem noAlias (ok : inspect hash repo x = some p)
    (a : read p key k = some e) (b : read p key j = some e') : k = j := by
  obtain ⟨_,_,_,_,raw,_⟩ := inspected ok
  have table := (CoreReader.integrity raw).2.2.2
  simp [read,Option.bind_eq_some_iff] at a b
  obtain ⟨_,one,_⟩ := a
  obtain ⟨_,two,_⟩ := b
  exact (CoreDirectory.conflict one two table).2

#print axioms size
#print axioms located
#print axioms inspected
#print axioms directoryBound
#print axioms bound
#print axioms slice
#print axioms noAlias

end Wvn.CatalogFrame
