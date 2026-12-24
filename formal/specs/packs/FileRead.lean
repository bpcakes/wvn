import PackLookup
/- PS-WIRE-PACK-03. Finite dependency graph from a representation to
   its chunks and their raw dictionaries. A whole file has no chunk edge.
   A manifest can itself use a raw dictionary. No unrestricted recursion. -/
namespace Wvn.FileRead
open PackLookup (member Cut Codec buf)
open CoreManifest (Piece Manifest)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)

def piece (hash : Hash) (decode : Codec) (ps : Cut) (target : Digest) :=
  (member hash decode ps target 4).map (fun bs => bs.data.toList)

def check (hash : Hash) (key : Digest) (xs : List UInt8) :=
  decide (evaluate hash key.alg (buf xs) = some key)

def read (hash : Hash) (decode : Codec) (gear : FastCDC.Gear) (ps : Cut)
    (blob rep : Digest) (size : Nat) : Option ByteArray := do
  if size ≤ 262144 then
    guard (blob = rep)
    let bytes ← member hash decode ps blob 3
    guard (bytes.size = size)
    return bytes
  let raw ← member hash decode ps rep 2
  let manifest ← CoreManifest.parse raw
  guard (manifest.whole = blob ∧ manifest.total = size)
  let content ← CoreManifest.assemble (piece hash decode ps) (check hash) gear manifest
  return buf content

variable {hash : Hash} {decode : Codec} {gear : FastCDC.Gear} {ps : Cut}

theorem whole (ok : read hash decode gear ps blob rep size = some bytes)
    (small : size ≤ 262144) :
    blob = rep ∧ bytes.size = size ∧ member hash decode ps blob 3 = some bytes ∧
      hash blob.alg bytes = some blob.bytes := by
  simp [read,small,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨eq,hit,len⟩ := ok
  exact ⟨eq,len,hit,MemberInput.dataRaw (PackLookup.readMember hit).1 (.inl rfl)⟩

theorem included {xs : List Piece} (ok : xs.mapM f = some chunks) (h : x ∈ xs) :
    ∃ ys ∈ chunks, f x = some ys := by
  induction xs generalizing chunks with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨value,head,suffix,tail,rfl⟩ := ok
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨value,List.mem_cons_self,head⟩
    · obtain ⟨y,mem,read⟩ := ih tail m
      exact ⟨y,List.mem_cons_of_mem _ mem,read⟩

def assembled (hash : Hash) (decode : Codec) (gear : FastCDC.Gear) (ps : Cut)
    (blob rep : Digest) (size : Nat) (bytes : ByteArray) :=
  ∃ raw manifest,
    member hash decode ps rep 2 = some raw ∧
    CoreManifest.parse raw = some manifest ∧ manifest.whole = blob ∧ manifest.total = size ∧
    CoreCuts.cuts gear bytes.data.toList = manifest.pieces.map Piece.size ∧
    ∀ x ∈ manifest.pieces, ∃ chunk, member hash decode ps x.key 4 = some chunk ∧
      chunk.size = x.size ∧ hash x.key.alg chunk = some x.key.bytes

theorem joined (ok : read hash decode gear ps blob rep size = some bytes)
    (large : 262144 < size) :
    assembled hash decode gear ps blob rep size bytes ∧ bytes.size = size ∧ size ≤ 68719476736 ∧
      hash blob.alg bytes = some blob.bytes := by
  simp [read,Nat.not_le_of_lt large,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,hit,m,parsed,⟨whole,total⟩,xs,res,rfl⟩ := ok
  obtain ⟨_,auth,cuts,len,limit,chunks,all,_⟩ := CoreManifest.authenticated res
  have observed := (EntryMerkle.observed (of_decide_eq_true auth)).2.1
  refine ⟨⟨raw,m,hit,parsed,whole,total,by simpa [buf] using cuts,?_⟩,
    by simp [buf,ByteArray.size,len,total],by omega,by simpa [whole] using observed⟩
  intro x mem
  obtain ⟨_,_,part⟩ := included all mem
  obtain ⟨get,size,_⟩ := CoreManifest.everyPart part
  simp only [piece,Option.map_eq_some_iff] at get
  obtain ⟨chunk,lookup,rfl⟩ := get
  exact ⟨chunk,lookup,by simpa [ByteArray.size] using size,
    MemberInput.dataRaw (PackLookup.readMember lookup).1 (.inr (.inl rfl))⟩

theorem missingChunk (ok : read hash decode gear ps blob rep size = some bytes)
    (large : 262144 < size) (hit : member hash decode ps rep 2 = some raw)
    (parsed : CoreManifest.parse raw = some m) (needed : x ∈ m.pieces) :
    member hash decode ps x.key 4 ≠ none := by
  obtain ⟨_,_,look,parse,_,_,_,each⟩ := (joined ok large).1
  cases Option.some.inj (look.symm.trans hit)
  cases Option.some.inj (parse.symm.trans parsed)
  obtain ⟨_,yes,_⟩ := each x needed
  simp [yes]

theorem overLimit (large : 68719476736 < size) :
    read hash decode gear ps blob rep size = none := by
  cases h : read hash decode gear ps blob rep size with
  | none => rfl
  | some _ => have := (joined h (by omega)).2.2.1; omega

#print axioms whole
#print axioms included
#print axioms joined
#print axioms missingChunk
#print axioms overLimit

end Wvn.FileRead
