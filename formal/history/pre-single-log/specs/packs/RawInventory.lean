import PayloadWire
import ReceiptWire
/- sharded WIRE-VEC-02/03. An executable, fully enumerated cut for raw Packs
   containing whole files, Trees and RevisionHeaders. Never infer absence
   from this check for compressed data, a ChunkManifest or an unknown Pack.
   Digest results are supplied by the primitive interface. -/
namespace Wvn.RawInventory
open WireCbor PackBytes PackFormat

def octets (raw : ByteArray) : Bytes := raw.toList.map UInt8.toFin
def bytesOf (bs : Bytes) : ByteArray := (bs.map (fun x => x.val.toUInt8)).toByteArray

structure Pack where
  key : String
  raw : ByteArray
  digest : Block 32

structure Member where
  id : ByteArray
  kind : Nat
  raw : ByteArray

def data (p : Body) (pair : PackDirectory.Id × IndexBounds.Record) : Option Member := do
  let r := pair.2
  guard (r.kind = 1 ∨ r.kind = 3 ∧ r.plain ≤ 262144 ∨ r.kind = 6)
  let frame ← PayloadWire.headerBytes r (Range.get p.data r.offset r.packed)
  guard (frame.codec = .raw)
  return ⟨bytesOf pair.1.val,r.kind,bytesOf frame.contents⟩

def physicalPack (p : Pack) (record : Data) : Option Body := do
  let .array [.text key,_,.bytes digest,.nat k,.nat len,.nat count,.nat start,.nat width] := record | none
  guard (PackWire.metadata record = true ∧ key = p.key ∧ digest = bytesOf p.digest.val)
  let b ← PayloadWire.read (fun _ => p.digest) (octets p.raw)
  guard (b.footer.count.val = count ∧ (byteKind b.footer.kind).val = k ∧
    b.footer.offset.val = start ∧ b.footer.indexLen.val = width ∧ p.raw.size = len)
  return b

theorem decoded (ok : physicalPack p d = some b) :
    PackWire.metadata d = true ∧
    PayloadWire.read (fun _ => p.digest) (octets p.raw) = some b ∧
    ∃ repo, d = .array [.text p.key,.text repo,.bytes (bytesOf p.digest.val),.nat (byteKind b.footer.kind).val,
        .nat p.raw.size,.nat b.footer.count.val,.nat b.footer.offset.val,.nat b.footer.indexLen.val] := by
  unfold physicalPack at ok
  split at ok
  · rename_i key r digest k len count start width
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨metadata,rfl,rfl⟩,read,rfl,rfl,rfl,rfl,rfl⟩ := ok
    cases r <;> try contradiction
    exact ⟨metadata,read,_,rfl⟩
  · contradiction

def archive (p : Pack) (record : Data) : Option (List Member) := do
  let b ← physicalPack p record
  (b.ids.zip b.rows).mapM (data b)

theorem physical (ok : archive p d = some xs) :
    PackWire.metadata d = true ∧
    ∃ b, Valid (fun _ => p.digest) b ∧ PackFormat.bytes b = octets p.raw ∧
      (b.ids.zip b.rows).mapM (data b) = some xs := by
  obtain ⟨b,seen,all⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨okMeta,read,_⟩ := decoded seen
  exact ⟨okMeta,b,(PayloadWire.exactInput.mp read).1,(PayloadWire.exactInput.mp read).2.1,all⟩

abbrev Hash := ByteArray → ByteArray

def input (m : Member) :=
  if m.kind = 1 then preimage .tree m.raw else
  if m.kind = 6 then preimage .revision m.raw else m.raw

def authenticated (d : Hash) (p : Pack) (record : Data) : Option (List Member) := do
  guard (d (p.raw.extract 0 (p.raw.size-64)) = bytesOf p.digest.val)
  let xs ← archive p record
  guard (xs.all fun m => decide (d (input m) = m.id))
  return xs

theorem committed (ok : authenticated d p record = some xs) :
    d (p.raw.extract 0 (p.raw.size-64)) = bytesOf p.digest.val ∧
    archive p record = some xs ∧ ∀ m ∈ xs, d (input m) = m.id := by
  simp [authenticated,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  exact ok

def one (d : Hash) (store : List Pack) (record : Data) : Option (List Member) := do
  let .array (.text k::_) := record | none
  let p ← store.find? (fun p => p.key == k)
  authenticated d p record

def inventory (d : Hash) (store : List Pack) : Data → Option (List Member)
  | .array ps => return (← ps.mapM (one d store)).flatten
  | _ => none

theorem enumerated (ok : inventory d store (.array ps) = some xs) :
    ∃ rows, ps.mapM (one d store) = some rows ∧ rows.flatten = xs := by
  simpa [inventory,Option.bind_eq_some_iff] using ok

def tree (id : ByteArray) (m : Member) := decide (m.kind = 1 ∧ m.id = id)
def revision (id : ByteArray) (m : Member) := decide (m.kind = 6 ∧ m.id = id)
def file (id : ByteArray) (m : Member) := decide (m.kind = 3 ∧ m.id = id)

def signedBlob (digest : ByteArray → ByteArray) (domain : Domain) (id : ByteArray) (m : Member) :=
  decide (m.kind = 3) && (ProtocolCbor.read m.raw).any fun x => match x with
    | .array [.bytes doc,.bytes sig] => decide (sig.size = 64 ∧ digest (preimage domain doc) = id)
    | _ => false

theorem signedRequired {id : ByteArray} (has : signedBlob d what id m = true) :
    m.kind = 3 ∧ ∃ doc sig, ProtocolCbor.Canonical m.raw (.array [.bytes doc,.bytes sig]) ∧
      sig.size = 64 ∧ d (preimage what doc) = id := by
  simp only [signedBlob,Bool.and_eq_true,decide_eq_true_eq] at has
  refine ⟨has.1,?_⟩
  have found := has.2
  cases h : ProtocolCbor.read m.raw with
  | none => simp [h] at found
  | some x =>
    simp only [h,Option.any_some] at found
    split at found
    · exact ⟨_,_,ProtocolCbor.exact.mp h,of_decide_eq_true found⟩
    · contradiction

theorem noneSigned {id : ByteArray} {xs : List Member} (absent : ∀ m ∈ xs, m.kind = 3 → ProtocolCbor.read m.raw = none) :
    xs.any (signedBlob d what id) = false := by
  rw [List.any_eq_false]
  intro m hit yes
  obtain ⟨three,_,_,proof,_⟩ := signedRequired yes
  rw [←ProtocolCbor.exact,absent m hit three] at proof
  contradiction

def evidence (store : List Pack) (digest : ByteArray → ByteArray) : Data → Option (List Bool)
  | .array [.nat 10,.array [_,_,_,_,_,.bytes t,.bytes a,.bytes b,.bytes n,.bytes neg,_,pins,_,_,_,_]] => do
    let xs ← inventory digest store pins
    return [xs.any (tree t), xs.any (tree neg), xs.any (signedBlob digest .receipt a),
      xs.any (signedBlob digest .receipt b), xs.any (signedBlob digest .settlement n)]
  | .array [.nat 9,.array [_,_,.array [.bytes r,.array ids,pins]]] => do
    let xs ← inventory digest store pins
    return [xs.any (signedBlob digest .receipt r),ids.all (fun v =>
      match v with | .bytes id => xs.any (file id) | _ => false)]
  | .array [.nat 12,.array [_,_,.bytes v,.bytes t,.bytes r,_,_,_,_,_,pins,_,_,_,_]] => do
    let xs ← inventory digest store pins
    return [xs.any (revision v),xs.any (tree t),xs.any (signedBlob digest .receipt r)]
  | _ => none

#print axioms decoded
#print axioms physical
#print axioms committed
#print axioms enumerated
#print axioms signedRequired
#print axioms noneSigned
end Wvn.RawInventory
