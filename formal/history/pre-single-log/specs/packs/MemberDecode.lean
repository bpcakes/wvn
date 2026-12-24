import PackedView
/- A selected physical entry and its verified plaintext. Inflate models
   the codec result, including exact bytes consumed, dictionary bytes
   and frame count. A functional decoder proof is still required. -/
namespace Wvn.MemberDecode
open WireCbor PackBytes PackedView RawInventory

abbrev Inflate := Option ByteArray → ByteArray → Option PayloadWire.Decoded

structure View where
  entries : List Entry
  digest : Hash
  inflate : Inflate
  literal : Bool

def dictionary (v : View) (key : ByteArray) : Option ByteArray := do
  let e ← PackedView.find v.entries 5 key
  let raw := bytesOf e.frame.contents
  guard (e.frame.codec = .raw ∧ e.frame.contents.length = e.row.plain ∧
    e.row.plain ≤ 65536 ∧ v.digest raw = key)
  return raw

theorem leaf (ok : dictionary v key = some raw) :
    ∃ e ∈ v.entries, e.row.kind = 5 ∧ e.id = key ∧ e.frame.codec = .raw ∧
      e.frame.contents.length = e.row.plain ∧ e.row.plain ≤ 65536 ∧
      v.digest raw = key ∧ raw = bytesOf e.frame.contents := by
  simp [dictionary,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,hit,⟨plain,len,cap,hash⟩,rfl⟩ := ok
  have f := found hit
  exact ⟨e,f.1,f.2.1,f.2.2,plain,len,cap,hash,rfl⟩

def expand (v : View) (e : Entry) (dict : Option ByteArray) : Option ByteArray := do
  let b := e.frame.contents
  let h ← ZstdHeader.parse (b.map (fun x => x.val.toUInt8))
  guard (ZstdHeader.beforeDecode e.row h = true ∧ (v.literal = true → h.flag = 1))
  let z ← v.inflate dict (bytesOf b)
  guard (h.window = z.window ∧ PayloadWire.decodedOK e.row e.frame z = true)
  return bytesOf z.plain

theorem bounded (ok : expand v e dict = some raw) :
    ∃ z, v.inflate dict (bytesOf e.frame.contents) = some z ∧ raw = bytesOf z.plain ∧
      z.window ≤ 8388608 ∧ z.plain.length = e.row.plain ∧ z.contentSize = e.row.plain ∧
      z.frames = 1 ∧ z.consumed = e.frame.contents.length ∧
      e.row.plain ≤ PackFormat.limit e.row.kind ∧
      (v.literal = true → 256 ≤ e.row.plain ∧ e.row.plain ≤ 65791) := by
  simp [expand,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨h,parse,⟨cap,flag⟩,z,dec,⟨_,accept⟩,rfl⟩ := ok
  obtain ⟨w,n,c,f,l⟩ := PayloadWire.zstdBound accept
  have guardOk := of_decide_eq_true cap
  exact ⟨z,dec,rfl,w,n,c,f,l,by omega,fun yes => ZstdHeader.literal parse cap (flag yes)⟩

def decode (v : View) (e : Entry) : Option ByteArray :=
  match e.frame.codec with
  | .raw => some (bytesOf e.frame.contents)
  | .independent => expand v e none
  | .dictionary key => do expand v e (some (← dictionary v (bytesOf key)))

def identify (kind : Nat) (raw : ByteArray) :=
  if kind = 1 then preimage .tree raw else
  if kind = 2 then preimage .chunkManifest raw else
  if kind = 6 then preimage .revision raw else raw

def get (v : View) (kind : Nat) (key : ByteArray) : Option ByteArray := do
  let e ← PackedView.find v.entries kind key
  let plain ← decode v e
  guard (plain.size = e.row.plain ∧ v.digest (identify kind plain) = key)
  return plain

theorem bound (ok : get v kind key = some raw) :
    ∃ e ∈ v.entries, e.row.kind = kind ∧ e.id = key ∧ decode v e = some raw ∧
      raw.size = e.row.plain ∧ v.digest (identify kind raw) = key := by
  simp [get,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,hit,read,len,hash⟩ := ok
  have f := found hit
  exact ⟨e,f.1,f.2.1,f.2.2,read,len,hash⟩

theorem companion (ok : decode v e = some raw) (uses : e.frame.codec = .dictionary key) :
    ∃ dict, dictionary v (bytesOf key) = some dict ∧ expand v e (some dict) = some raw := by
  simpa [decode,uses,Option.bind_eq_some_iff] using ok

def inventory (d : Hash) (repo : String) (store : List Pack) (pins : List Data)
    (inflate : Inflate) (literal : Bool) : Option View := do
  return ⟨← build d repo store pins,d,inflate,literal⟩

theorem origin (ok : inventory d repo store pins inflate literal = some v)
    (mem : e ∈ v.entries) : ∃ pin ∈ pins, ∃ p b, At d repo store pin e p b := by
  simp [inventory,Option.bind_eq_some_iff] at ok
  obtain ⟨entries,yes,rfl⟩ := ok
  exact listed yes mem

theorem provenance (ok : inventory d repo store pins inflate literal = some v)
    (read : get v kind key = some raw) :
    d (identify kind raw) = key ∧
    ∃ pin ∈ pins, ∃ p b e, At d repo store pin e p b ∧ e.id = key ∧ e.row.kind = kind ∧
      raw.size = e.row.plain ∧ decode v e = some raw ∧
      (∀ k, e.frame.codec = .dictionary k →
        ∃ dep ∈ pins, ∃ q c y plain, At d repo store dep y q c ∧
           y.row.kind = 5 ∧ y.frame.codec = .raw ∧ y.id = bytesOf k ∧
           d plain = y.id ∧ expand v e (some plain) = some raw) := by
  obtain ⟨e,mem,kindEq,idEq,decoded,size,h⟩ := bound read
  obtain ⟨pin,present,p,b,root⟩ := origin ok mem
  have agree : v.digest = d := by
    simp [inventory,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  refine ⟨agree ▸ h,pin,present,p,b,e,root,idEq,kindEq,size,decoded,?_⟩
  intro k uses
  obtain ⟨dict,valid,okBody⟩ := companion decoded uses
  obtain ⟨y,hit,t,idY,r,_,_,proof,_⟩ := leaf valid
  obtain ⟨dep,listed,q,c,inside⟩ := origin ok hit
  exact ⟨dep,listed,q,c,y,dict,inside,t,r,idY,by rw [←agree,proof,idY],okBody⟩

#print axioms leaf
#print axioms bounded
#print axioms bound
#print axioms companion
#print axioms origin
#print axioms provenance
end Wvn.MemberDecode
