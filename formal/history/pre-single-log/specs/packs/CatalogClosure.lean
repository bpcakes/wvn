import MemberDecode
import FastCDC
/- sharded WIRE-PACK-03. Resolve every ordered ChunkManifest occurrence
   using only the selected CatalogedPackMeta list. The lookup is by
   kind and digest. Different roles may legitimately share raw bytes. -/
namespace Wvn.CatalogClosure
open WireCbor MemberDecode

structure File where
  blob : ByteArray
  reprId : ByteArray
  chunked : Bool
  size : Nat

def chunk (v : View) (key : ByteArray) :=
  (get v 4 key).map ByteArray.toList

def rawDigest (v : View) : ChunkWire.Hash := fun xs => v.digest xs.toByteArray

def file (v : View) (gear : FastCDC.Gear) (f : File) : Option ByteArray := do
  guard (TreeWire.file f.blob f.reprId f.chunked f.size = true)
  let result ← if f.chunked then do
    let body ← get v 2 f.reprId
    guard (TreeWire.linked v.digest f.blob f.reprId body f.size = true)
    let stream ← FastCDC.read (chunk v) (rawDigest v) gear body
    pure stream.toByteArray
  else get v 3 f.reprId
  guard (result.size = f.size ∧ v.digest result = f.blob)
  return result

theorem content (ok : file v gear f = some raw) :
    TreeWire.file f.blob f.reprId f.chunked f.size = true ∧
    raw.size = f.size ∧ v.digest raw = f.blob := by
  cases c : f.chunked <;> simp [file,c,guard,Option.bind_eq_some_iff] at ok ⊢
  · exact ⟨ok.1,ok.2.2⟩
  · obtain ⟨checked,_,_,_,x,_,facts,rfl⟩ := ok
    exact ⟨checked,facts⟩

theorem small (ok : file v gear f = some raw) (size : f.size ≤ 262144) :
    f.chunked = false ∧ f.reprId = f.blob ∧ get v 3 f.blob = some raw := by
  obtain ⟨plain,same⟩ := TreeWire.whole (content ok).1 size
  simp [file,plain,guard,Option.bind_eq_some_iff] at ok
  exact ⟨plain,same,same ▸ ok.2.1⟩

theorem mapped {xs : List α} {ys : List β} {f : α → Option β} (ok : xs.mapM f = some ys)
    (hit : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hit
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,rest,t,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨b,.head _,h⟩
    · obtain ⟨y,yes,q⟩ := ih t later
      exact ⟨y,List.mem_cons_of_mem _ yes,q⟩

theorem gathered {m : ChunkWire.Manifest} (ok :
    ChunkWire.assemble (chunk v) (rawDigest v) cuts m = some bytes) (hit : p ∈ m.chunks) :
    ∃ b, get v 4 p.id = some b ∧ b.toList.length = p.size ∧ v.digest b = p.id := by
  simp [ChunkWire.assemble,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,parts,each,_⟩ := ok
  obtain ⟨y,_,good⟩ := mapped each hit
  simp [ChunkWire.resolve,chunk,Option.bind_eq_some_iff,guard] at good
  obtain ⟨⟨b,read,rfl⟩,len,_⟩ := good
  obtain ⟨_,_,_,_,_,_,hash⟩ := bound read
  exact ⟨b,read,len,hash⟩

theorem large (ok : file v gear f = some raw) (size : 262145 ≤ f.size) :
    f.chunked = true ∧
    ∃ body m, get v 2 f.reprId = some body ∧ ChunkWire.parse body = some m ∧
      m.whole = f.blob ∧ m.size = f.size ∧ m.size ≤ 68719476736 ∧
      (∀ p ∈ m.chunks, ∃ b, get v 4 p.id = some b ∧ b.toList.length = p.size ∧ v.digest b = p.id) ∧
      ∃ stream, raw = List.toByteArray stream ∧
        FastCDC.cuts gear stream = m.chunks.map ChunkWire.Piece.size ∧
        ∃ ps : List (List UInt8), stream = ps.flatten ∧ ps.map List.length = m.chunks.map ChunkWire.Piece.size ∧
          ps.map (rawDigest v) = m.chunks.map ChunkWire.Piece.id := by
  have chunks := TreeWire.manifest (content ok).1 size
  simp [file,chunks,FastCDC.read,TreeWire.linked,Option.any_eq_true,
    guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,body,read,⟨m,parse,_,blob,length⟩,stream,⟨other,parsed,assembled⟩,_,rfl⟩ := ok
  have same := Option.some.inj (parsed.symm.trans parse)
  subst other
  have complete := ChunkWire.complete assembled
  exact ⟨chunks,body,m,read,parse,blob,length,ChunkWire.capped (ChunkWire.accepts.mp parse).2,
    fun _ hit => gathered assembled hit,stream,rfl,complete.2.2⟩

-- Only a ChunkManifest can add a chunk edge. Any member may have a
-- raw dictionary dependency. A dictionary never has a further edge.
def Pins (d : RawInventory.Hash) (repo : String) (store : List RawInventory.Pack)
    (ps : List Data) (k : Nat) (key : ByteArray) : Prop :=
  ∃ pin ∈ ps, ∃ p b e, PackedView.At d repo store pin e p b ∧ e.id = key ∧ e.row.kind = k ∧
    ∀ x, e.frame.codec = .dictionary x →
      ∃ dep ∈ ps, ∃ q c y, PackedView.At d repo store dep y q c ∧
        y.row.kind = 5 ∧ y.frame.codec = .raw ∧ y.id = RawInventory.bytesOf x

theorem member (loaded : inventory d repo store pins inflate literal = some v)
    (ok : get v kind key = some raw) : Pins d repo store pins kind key := by
  obtain ⟨_,pin,present,p,b,e,atKey,eq,t,_,_,child⟩ := provenance loaded ok
  refine ⟨pin,present,p,b,e,atKey,eq,t,?_⟩
  intro k uses
  obtain ⟨dep,listed,q,c,y,_,atDict,kindY,plain,keyY,_⟩ := child k uses
  exact ⟨dep,listed,q,c,y,atDict,kindY,plain,keyY⟩

theorem custody (loaded : inventory d repo store pins inflate literal = some v)
    (ok : file v gear f = some raw) :
    d raw = f.blob ∧ raw.size = f.size ∧
    ((f.chunked = false ∧ f.reprId = f.blob ∧ Pins d repo store pins 3 f.blob) ∨
     (f.chunked = true ∧ Pins d repo store pins 2 f.reprId ∧
       ∃ body m, get v 2 f.reprId = some body ∧ ChunkWire.parse body = some m ∧
         ∀ p ∈ m.chunks, Pins d repo store pins 4 p.id)) := by
  have agree : v.digest = d := by
    simp [inventory,Option.bind_eq_some_iff] at loaded
    obtain ⟨_,_,rfl⟩ := loaded
    rfl
  obtain ⟨_,size,digest⟩ := content ok
  refine ⟨agree ▸ digest,size,?_⟩
  by_cases h : f.size ≤ 262144
  · obtain ⟨plain,same,read⟩ := small ok h
    exact .inl ⟨plain,same,member loaded read⟩
  · obtain ⟨yes,body,m,read,parsed,_,_,_,all,_⟩ := large ok (by omega)
    refine .inr ⟨yes,member loaded read,body,m,read,parsed,?_⟩
    intro p hit
    obtain ⟨_,good,_⟩ := all p hit
    exact member loaded good

#print axioms content
#print axioms small
#print axioms mapped
#print axioms gathered
#print axioms large
#print axioms member
#print axioms custody
end Wvn.CatalogClosure
