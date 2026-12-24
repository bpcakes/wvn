import SealPages
/- sharded WIRE-CTL-09. Start with a parsed manifest, independently observed
   digests and the pinned SQLite backup result. This proof connects the
   canonical SealBackup and uncompressed page bodies to those values.
   JSON field encodings and zstd decoding are separate obligations. -/
namespace Wvn.BackupBundle
open WireCbor SealPages

structure Binding where
  id : String
  compressedDb : ByteArray
  vector : ByteArray
  pageDigests : List Digest
  total : Nat
  created : Nat
  retain : Nat
  deriving DecidableEq

structure Seal where
  binding : Binding
  manifest : ByteArray
  sealed : Nat

structure Manifest where
  binding : Binding
  rawDb : ByteArray
  rawPages : List Digest
  tips : ByteArray

structure Image where
  control : Nat
  repos : List CutVector.Member
  keys : List String
  tips : ByteArray

structure Observed where
  manifest : ByteArray
  compressedDb : ByteArray
  rawDb : ByteArray
  pages : List Page
  rawPages : List Digest
  readback : Image

def valid (s : Seal) (m : Manifest) (o : Observed) (booked : Image) :=
  decide (s.binding = m.binding ∧ o.manifest = s.manifest ∧
    o.compressedDb = m.binding.compressedDb ∧ o.rawDb = m.rawDb ∧
    o.rawPages = m.rawPages ∧ o.rawPages.length = o.pages.length ∧
    s.binding.created ≤ s.sealed ∧ s.sealed < s.binding.retain) &&
  decide (m.tips = o.readback.tips ∧ m.tips = booked.tips ∧ o.readback.keys = booked.keys) &&
  (CutVector.atCut booked.control booked.repos s.binding.vector).2 &&
  (CutVector.atCut o.readback.control o.readback.repos s.binding.vector).2 &&
  accept o.pages s.binding.pageDigests s.binding.total booked.keys

theorem anchored (h : valid s m o booked = true) :
    s.binding = m.binding ∧ o.manifest = s.manifest ∧
    o.compressedDb = m.binding.compressedDb ∧ o.rawDb = m.rawDb ∧
    o.rawPages = m.rawPages ∧ o.rawPages.length = o.pages.length ∧
    s.binding.created ≤ s.sealed ∧ s.sealed < s.binding.retain ∧
    m.tips = o.readback.tips ∧ m.tips = booked.tips ∧ o.readback.keys = booked.keys ∧
    (CutVector.atCut booked.control booked.repos s.binding.vector).2 = true ∧
    (CutVector.atCut o.readback.control o.readback.repos s.binding.vector).2 = true ∧
    accept o.pages s.binding.pageDigests s.binding.total booked.keys = true := by
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem vectorCut (h : valid s m o booked = true) :
    (CutVector.wanted booked.control booked.repos).Perm
      (CutVector.wanted o.readback.control o.readback.repos) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b,_⟩ := anchored h
  obtain ⟨x,y,hx,_,mapX,permX⟩ := CutVector.payload a
  obtain ⟨z,w,hz,_,mapZ,permZ⟩ := CutVector.payload b
  have eq := Option.some.inj ((ProtocolCbor.exact.mpr hx).symm.trans (ProtocolCbor.exact.mpr hz))
  cases eq
  cases Option.some.inj (mapX.symm.trans mapZ)
  exact permX.symm.trans permZ

theorem sameCursor (h : valid s m o booked = true) (name : Option String) (n : Nat) :
    (name,n) ∈ CutVector.wanted booked.control booked.repos ↔
    (name,n) ∈ CutVector.wanted o.readback.control o.readback.repos :=
  (vectorCut h).mem_iff

theorem exactPages (h : valid s m o booked = true) :
    o.pages.map Page.actual = m.binding.pageDigests ∧
    unpack o.pages = o.readback.keys ∧ o.readback.keys.Nodup ∧
    m.binding.total = o.readback.keys.length ∧ m.binding.total ≤ 67108864 := by
  obtain ⟨eq,_,_,_,_,_,_,_,_,_,keys,_,_,pages⟩ := anchored h
  obtain ⟨_,_,digests,_,_,size,allKeys⟩ := SealPages.exact pages
  rw [← eq,keys]
  exact ⟨digests,allKeys,noDuplicates pages,size.symm.trans (congrArg List.length allKeys),(capacity pages).2⟩

theorem rawAt (h : valid s m o booked = true) (index : Nat) (digest : Digest) :
    o.rawPages[index]? = some digest ↔ m.rawPages[index]? = some digest := by
  rw [(anchored h).2.2.2.2.1]

def hash : Data → Option ByteArray
  | .bytes bs => if bs.size = 32 then some bs else none
  | _ => none

def digest (x : Data) : Option Digest := return (← hash x).toList

def readSeal : Data → Option Seal
  | .array [.nat 9,p@(.array [.text id,d,h,cut,.array pages,.nat total,.nat born,.nat expires,.nat atMs])] => do
    guard (FrameWire.control 0 atMs 9 p)
    return ⟨⟨id,← hash d,← encodeAt 16 cut,← pages.mapM digest,total,born,expires⟩,← hash h,atMs⟩
  | _ => none

-- Test transport for the normalized JSON values. This is not a second
-- wire layout for the manifest.
def readManifest : Data → Option Manifest
  | .array [.text id,d,raw,cut,.array pages,.array plain,.nat total,.bytes tips,.nat born,.nat expires] => do
    return ⟨⟨id,← hash d,← encodeAt 16 cut,← pages.mapM digest,total,born,expires⟩,
      ← hash raw,← plain.mapM digest,tips⟩
  | _ => none

def image : Data → Option Image
  | .array [.nat n,.array rs,ks,.bytes tips] =>
    return ⟨n,← rs.mapM CutVector.parseMember,← group ks,tips⟩
  | _ => none

def page : Data → Option (Page × Digest)
  | .array [packed,raw,.bytes keys] => return (⟨← digest packed,← group (← ProtocolCbor.read keys)⟩,← digest raw)
  | _ => none

def observe : Data → Option Observed
  | .array [h,d,raw,.array ps,db] => do
    let pages ← ps.mapM page
    return ⟨← hash h,← hash d,← hash raw,pages.map Prod.fst,pages.map Prod.snd,← image db⟩
  | _ => none

def run (sealedBytes manifest original evidence : ByteArray) : Option Bool := do
  return valid (← readSeal (← ProtocolCbor.read sealedBytes)) (← readManifest (← ProtocolCbor.read manifest))
    (← observe (← ProtocolCbor.read evidence)) (← image (← ProtocolCbor.read original))

#print axioms anchored
#print axioms vectorCut
#print axioms sameCursor
#print axioms exactPages
#print axioms rawAt
end Wvn.BackupBundle
