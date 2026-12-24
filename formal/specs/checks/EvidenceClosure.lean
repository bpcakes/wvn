import ReceiptBytes
import DistinctKeys
import FileRead

/- PS-WIRE-CHK-01. Enumerate roles selected by the actual lookup,
   including dictionaries on the manifest, chunks and signed material.
   Count distinct roles 2, 3 and 4 for artifacts and logs. Apply tombstones
   by Digest to all roles. InternalBlobs are read to completion. -/
namespace Wvn.EvidenceClosure
open SequenceWire (Digest)
open ReceiptBytes (Artifact Claim Slot)
open PackLookup (buf)
open EntryMerkle (Hash)

abbrev Ref := Digest × Nat

structure Reader where
  hash : Hash
  codec : PackLookup.Codec
  gear : FastCDC.Gear
  packs : PackLookup.Cut
  removed : List Digest

def footprint (r : Reader) (key : Ref) : Option (List Ref) := do
  let (_,env) ← PackLookup.locate r.packs key.1 key.2
  let dict := env.dictionary.map fun xs => (Digest.mk key.1.alg (buf xs),5)
  let ids := key::dict.toList
  guard (ids.all (fun k => decide (k.1 ∉ r.removed)))
  return ids

def opened (r : Reader) (d : Digest) (kind : Nat) : Option ByteArray := do
  let bytes ← PackLookup.member r.hash r.codec r.packs d kind
  let _ ← footprint r (d,kind)
  return bytes

def checkedFile (r : Reader) (a : Artifact) :=
  FileRead.read r.hash r.codec r.gear r.packs a.blob a.representation a.size

def references (r : Reader) (a : Artifact) : Option (List Ref) := do
  guard (a.blob ∉ r.removed ∧ a.chunked = decide (262144 < a.size))
  let _ ← checkedFile r a
  if !a.chunked then return [(a.blob,3)]
  let raw ← PackLookup.member r.hash r.codec r.packs a.representation 2
  let m ← CoreManifest.parse raw
  return (a.representation,2)::m.pieces.map fun p => (p.key,4)

def closure (r : Reader) (a : Artifact) : Option (List Ref) := do
  let keys ← references r a
  let groups ← keys.mapM (footprint r)
  return groups.flatten

-- A single log or trace Digest names its *representation*. A whole
-- reference names kind 3. A chunked reference names kind 2, whose
-- canonical body commits the whole-file hash. Never reverse-search
-- unrelated manifests by the whole-file hash or guess between roles.
def single (r : Reader) (d : Digest) : Option Artifact := do
  let whole := (PackLookup.locate r.packs d 3).isSome
  let chunk := (PackLookup.locate r.packs d 2).isSome
  guard (whole ≠ chunk)
  if chunk then
    let m ← CoreManifest.parse (← opened r d 2)
    guard (m.whole.alg = d.alg ∧ m.pieces.all (fun c => c.key.alg == d.alg) = true)
    return ⟨m.whole,d,true,m.total⟩
  else
    let bs ← opened r d 3
    guard (bs.size ≤ 262144)
    return ⟨d,d,false,bs.size⟩

def logFile (r : Reader) : Option Digest → Option (List Ref)
  | none => some []
  | some d => do closure r (← single r d)

def readBytes (r : Reader) (d : Digest) : Option ByteArray := do
  let a ← single r d
  let _ ← closure r a
  checkedFile r a

theorem ambiguous (p : (PackLookup.locate r.packs d 2).isSome = true)
    (q : (PackLookup.locate r.packs d 3).isSome = true) :
    single r d = none := by simp [single,p,q,guard]

theorem selected (ok : single r d = some a) :
    a.representation = d ∧ a.blob.alg = d.alg ∧
    ((a.chunked = false ∧ a.blob = d ∧ a.size ≤ 262144) ∨
     (a.chunked = true ∧ 262144 < a.size ∧
       ∃ raw m, opened r d 2 = some raw ∧ CoreManifest.parse raw = some m ∧
         m.whole = a.blob ∧ m.total = a.size ∧ ∀ c ∈ m.pieces, c.key.alg = d.alg)) := by
  by_cases chunk : (PackLookup.locate r.packs d 2).isSome = true
  · simp [single,chunk,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,raw,member,m,parse,⟨same,all⟩,rfl⟩ := ok
    have size := (CoreManifest.exactInput.mp parse).2
    simp only [CoreManifest.valid,Bool.and_eq_true,decide_eq_true_eq] at size
    exact ⟨rfl,same,Or.inr ⟨rfl,size.1.1.2.1,raw,m,member,parse,rfl,rfl,all⟩⟩
  · simp [single,chunk,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,bs,_,len,rfl⟩ := ok
    exact ⟨rfl,rfl,Or.inl ⟨rfl,rfl,len⟩⟩

def counted (refs : List Ref) :=
  refs.filter fun k => k.2 == 2 || k.2 == 3 || k.2 == 4

def artifacts (r : Reader) (c : Claim) : Option (List Ref) := do
  let groups ← c.internal.mapM (closure r)
  let logs ← logFile r c.log
  let distinct := (groups.flatten ++ logs).eraseDups
  guard ((counted distinct).length ≤ 4096 ∧ ∀ k ∈ logs, k.1 ∉ r.removed)
  return distinct

theorem reached (ok : footprint r ref = some xs) :
    ref ∈ xs ∧ (∀ k ∈ xs, k.1 ∉ r.removed) ∧
    ∃ e env, PackLookup.locate r.packs ref.1 ref.2 = some (e,env) ∧
      ∀ d, env.dictionary = some d → (Digest.mk ref.1.alg (buf d),5) ∈ xs := by
  simp [footprint,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,env,loc,clean,rfl⟩ := ok
  refine ⟨List.mem_cons_self,?_,e,env,loc,?_⟩
  · simpa using clean
  · intro d eq
    simp [eq]

theorem supported (ok : opened r d kind = some bs) :
    PackLookup.member r.hash r.codec r.packs d kind = some bs ∧ d ∉ r.removed ∧
      MemberInput.identify r.hash d.alg kind bs = some d := by
  simp [opened,Option.bind_eq_some_iff] at ok
  obtain ⟨hit,xs,read⟩ := ok
  obtain ⟨m,clean,_⟩ := reached read
  exact ⟨hit,clean _ m,(PackLookup.readMember hit).1⟩

theorem shallow (ok : references r a = some refs) :
    a.blob ∉ r.removed ∧ a.chunked = decide (262144 < a.size) ∧
    ∃ bytes, checkedFile r a = some bytes ∧ bytes.size = a.size ∧
      r.hash a.blob.alg bytes = some a.blob.bytes := by
  simp [references,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨clear,mode⟩,⟨bs,read⟩,_⟩ := ok
  refine ⟨clear,mode,bs,read,?_⟩
  by_cases large : 262144 < a.size
  · obtain ⟨_,len,_,auth⟩ := FileRead.joined read large
    exact ⟨len,auth⟩
  · obtain ⟨_,len,_,auth⟩ := FileRead.whole read (by omega)
    exact ⟨len,auth⟩

theorem allInputs {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) (m : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨z,one,rest,tail,rfl⟩ := ok
    rcases List.mem_cons.mp m with rfl|sub
    · exact ⟨_,List.mem_cons_self,one⟩
    obtain ⟨y,h,found⟩ := ih tail sub
    exact ⟨y,List.mem_cons_of_mem _ h,found⟩

theorem allOutputs {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) (m : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; contradiction
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨z,one,rest,tail,rfl⟩ := ok
    rcases List.mem_cons.mp m with rfl|sub
    · exact ⟨_,List.mem_cons_self,one⟩
    obtain ⟨x,h,found⟩ := ih tail sub
    exact ⟨x,List.mem_cons_of_mem _ h,found⟩

theorem footprintComplete (ok : closure r a = some ks) :
    (∀ k ∈ ks, k.1 ∉ r.removed) ∧ ∃ rows, references r a = some rows ∧
      ∀ ref ∈ rows, ∃ ds, footprint r ref = some ds ∧ ∀ k ∈ ds, k ∈ ks := by
  simp [closure,Option.bind_eq_some_iff] at ok
  obtain ⟨rows,selected,groups,all,rfl⟩ := ok
  constructor
  · intro k m
    obtain ⟨xs,hit,mem⟩ := List.mem_flatten.mp m
    obtain ⟨x,_,read⟩ := allOutputs all hit
    exact (reached read).2.1 k mem
  · refine ⟨rows,selected,?_⟩
    intro ref m
    obtain ⟨xs,hit,read⟩ := allInputs all m
    exact ⟨xs,read,fun k mk => List.mem_flatten.mpr ⟨_,hit,mk⟩⟩

theorem idem {k : Ref} {xs : List Ref} : k ∈ xs.eraseDups ↔ k ∈ xs := DistinctKeys.idem

theorem artifactBound (ok : artifacts r c = some refs) :
    (counted refs).length ≤ 4096 ∧ (∀ k ∈ refs, k.1 ∉ r.removed) ∧
      (∃ logs, logFile r c.log = some logs ∧ ∀ k ∈ logs, k ∈ refs) ∧
      ∀ a ∈ c.internal, ∃ ks, closure r a = some ks ∧ ∀ k ∈ ks, k ∈ refs := by
  simp [artifacts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨groups,all,logs,file,⟨limit,clear⟩,rfl⟩ := ok
  refine ⟨limit,?_,⟨logs,file,fun k mk => idem.mpr (List.mem_append_right _ mk)⟩,?_⟩
  · intro k m
    rcases List.mem_append.mp (idem.mp m) with h|h
    · obtain ⟨ks,hit,mem⟩ := List.mem_flatten.mp h
      obtain ⟨_,_,read⟩ := allOutputs all hit
      exact (footprintComplete read).1 _ mem
    · exact clear _ _ h
  · intro a m
    obtain ⟨ks,hit,read⟩ := allInputs all m
    exact ⟨_,read,fun k mk => idem.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,hit,mk⟩))⟩

theorem countRole : x ∈ counted refs ↔ x ∈ refs ∧ (x.2 = 2 ∨ x.2 = 3 ∨ x.2 = 4) := by
  simp [counted,or_assoc]

theorem dictionaryExcluded (d : Digest) : (d,5) ∉ counted refs := by
  simp [countRole]

theorem materialized (ok : readBytes r d = some bytes) :
    ∃ a refs, single r d = some a ∧ logFile r (some d) = some refs ∧
      (∀ k ∈ refs, k.1 ∉ r.removed) ∧ a.blob ∉ r.removed ∧
      checkedFile r a = some bytes ∧ bytes.size = a.size ∧
      r.hash a.blob.alg bytes = some a.blob.bytes := by
  simp [readBytes,Option.bind_eq_some_iff] at ok
  obtain ⟨a,choice,⟨refs,hit⟩,read⟩ := ok
  obtain ⟨alive,rows,selected,_⟩ := footprintComplete hit
  obtain ⟨clear,_,bs,same,len,auth⟩ := shallow selected
  cases Option.some.inj (read.symm.trans same)
  exact ⟨a,refs,choice,by simp [logFile,choice,hit],alive,clear,read,len,auth⟩

theorem assembled (ok : readBytes r d = some bytes) (large : 262144 < bytes.size) :
    ∃ whole, FileRead.assembled r.hash r.codec r.gear r.packs whole d bytes.size bytes ∧
      r.hash whole.alg bytes = some whole.bytes := by
  obtain ⟨a,_,choice,_,_,_,read,len,auth⟩ := materialized ok
  have yes := (FileRead.joined read (len ▸ large)).1
  rw [(selected choice).1,← len] at yes
  exact ⟨a.blob,yes,auth⟩

#print axioms ambiguous
#print axioms selected
#print axioms reached
#print axioms supported
#print axioms shallow
#print axioms allInputs
#print axioms allOutputs
#print axioms footprintComplete
#print axioms idem
#print axioms artifactBound
#print axioms countRole
#print axioms dictionaryExcluded
#print axioms materialized
#print axioms assembled

end Wvn.EvidenceClosure
