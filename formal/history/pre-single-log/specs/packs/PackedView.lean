import RawInventory
import ZstdHeader
/- sharded WIRE-PACK-01..03. Open only the selected CatalogedPackMeta
   list. A digest may have multiple physical copies and may be the ID
   of both a WholeBlob and a dictionary or chunk of identical bytes.
   Use the kind as part of the member selector. -/
namespace Wvn.PackedView
open WireCbor PackBytes PackFormat RawInventory

structure Entry where
  pack : String
  id : ByteArray
  row : IndexBounds.Record
  frame : PayloadWire.Envelope

def readOne (p : Pack) (b : Body) (pair : PackDirectory.Id × IndexBounds.Record) : Option Entry := do
  let row := pair.2
  let frame ← PayloadWire.headerBytes row (Range.get b.data row.offset row.packed)
  return ⟨p.key,bytesOf pair.1.val,row,frame⟩

def expand (d : Hash) (repo : String) (store : List Pack) (pin : Data) : Option (List Entry) := do
  let .array (.text k::.text r::_) := pin | none
  guard (r = repo)
  let p ← store.find? fun p => p.key == k
  guard (d (p.raw.extract 0 (p.raw.size-64)) = bytesOf p.digest.val)
  let body ← physicalPack p pin
  (body.ids.zip body.rows).mapM (readOne p body)

def build (d : Hash) (repo : String) (store : List Pack) (pins : List Data) : Option (List Entry) := do
  guard ((store.map Pack.key).Nodup)
  return (← pins.mapM (expand d repo store)).flatten

theorem mapped {xs : List α} {ys : List β} {f : α → Option β} (ok : xs.mapM f = some ys)
    (hit : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; simp at hit
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,rest,t,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨a,.head _,h⟩
    · obtain ⟨x,yes,q⟩ := ih t later
      exact ⟨x,List.mem_cons_of_mem _ yes,q⟩

structure At (d : Hash) (repo : String) (store : List Pack) (pin : Data)
    (e : Entry) (p : Pack) (b : Body) : Prop where
  inside : p ∈ store
  listed : ∃ tail, pin = .array (.text e.pack :: .text repo :: tail)
  path : e.pack = p.key
  digest : d (p.raw.extract 0 (p.raw.size-64)) = bytesOf p.digest.val
  binding : physicalPack p pin = some b
  member : ∃ id, (id,e.row) ∈ b.ids.zip b.rows ∧ e.id = bytesOf id.val
  frame : PayloadWire.headerBytes e.row (Range.get b.data e.row.offset e.row.packed) = some e.frame

theorem atPack (ok : expand d repo store pin = some entries) (mem : e ∈ entries) :
    ∃ p b, At d repo store pin e p b := by
  unfold expand at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,p,chosen,auth,b,read,all⟩ := ok
    obtain ⟨pair,hit,yes⟩ := mapped all mem
    have same := List.find?_some chosen
    simp at same
    simp [readOne,Option.bind_eq_some_iff] at yes
    obtain ⟨frame,h,rfl⟩ := yes
    exact ⟨p,b,List.mem_of_find?_eq_some chosen,by simp [same],rfl,auth,read,⟨_,hit,rfl⟩,h⟩
  · contradiction

theorem listed (ok : build d repo store pins = some entries) (mem : e ∈ entries) :
    ∃ pin ∈ pins, ∃ p b, At d repo store pin e p b := by
  simp [build,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rows,all,rfl⟩ := ok
  obtain ⟨xs,hit,seen⟩ := List.mem_flatten.mp mem
  obtain ⟨pin,present,valid⟩ := mapped all hit
  exact ⟨pin,present,atPack valid seen⟩

theorem rowRead (inside : At d repo store pin e p b) :
    PackWire.metadata pin = true ∧ Valid (fun _ => p.digest) b ∧ PackFormat.bytes b = octets p.raw ∧
    e.row ∈ b.rows ∧ e.row.plain ≤ PackFormat.limit e.row.kind ∧
    PayloadWire.headerBytes e.row (Range.get (octets p.raw) e.row.offset e.row.packed) = some e.frame := by
  obtain ⟨binding,read,_⟩ := decoded inside.binding
  obtain ⟨valid,eq,_⟩ := PayloadWire.exactInput.mp read
  obtain ⟨id,hit,_⟩ := inside.member
  have row := List.of_mem_zip hit
  obtain ⟨_,_,same,_,_⟩ := safeFrame valid row.2
  refine ⟨binding,valid,eq,row.2,(valid.tags _ row.2).2.2,?_⟩
  rw [← eq,same]
  exact inside.frame

def find (entries : List Entry) (kind : Nat) (key : ByteArray) :=
  entries.find? fun e => decide (e.row.kind = kind ∧ e.id = key)

theorem found (ok : find entries kind key = some e) :
    e ∈ entries ∧ e.row.kind = kind ∧ e.id = key := by
  have hit := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok,of_decide_eq_true hit⟩

theorem differentRoles {id : ByteArray} (a : find entries k id = some x) (b : find entries j id = some y)
    (ne : k ≠ j) : x ≠ y := by
  intro eq
  cases eq
  exact ne ((found a).2.1.symm.trans (found b).2.1)

#print axioms mapped
#print axioms atPack
#print axioms listed
#print axioms rowRead
#print axioms found
#print axioms differentRoles
end Wvn.PackedView
