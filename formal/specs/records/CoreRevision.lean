import CoreTree
import PageAdmission
/- PS-WIRE-TREE-02. Repository, actor and origin references still
   require a lookup. Path map iteration uses semantic raw UTF-8 order
   after the decoder has verified deterministic CBOR key order. -/
namespace Wvn.CoreRevision
open SignedRecords RecordCbor
open WireCbor (Data)

def copy := fields [digest,path]
def provenance := fields [segment,bit,segment,optional segment,optional segment,segment,
  optional segment,optional slash]

def upsert : Test
  | .array [blob,rep,chunked,mode,n,source,lfs] =>
    CoreTree.file (.array [blob,rep,chunked,mode,n]) && optional copy source && maybe lfs
  | _ => false

def change := tagged [upsert,fields [bytes 1 4096,optional copy],CoreTree.sub,
  CoreTree.conflict,fields []]

abbrev row := mapRow
abbrev raw := rawKeys
abbrev paths := pathMap

theorem canonicalPaths (ok : paths test (.map entries) = true) :
    ∃ keys ps, entries.mapM (row test) = some keys ∧
      (raw keys).Pairwise (fun a b => a.toList < b.toList) ∧
      (raw keys).mapM RepoPath.normalized = some ps ∧ RepoPath.safeSet ps ∧
      (raw keys).Perm keys := acceptedMap ok

def withinPage (v : Data) :=
  (JournalCbor.encodeAt 32 v).any fun encoded => decide (encoded.size ≤ PageAdmission.budget)

def fileChangePage : Test := fun x => withinPage x &&
  fields [version,num 0 63,paths change] x

def changes := tagged [paths change,many 1 64 digest]

theorem fileChangeBounds (ok : fileChangePage (.array [v,.nat n,.map rows]) = true) :
    n < 64 ∧ paths change (.map rows) = true ∧
    ∃ bytes', JournalCbor.encodeAt 32 (.array [v,.nat n,.map rows]) = some bytes' ∧
      bytes'.size ≤ 25165824 := by
  simp only [fileChangePage,fields,tuple,Bool.and_eq_true,num,decide_eq_true_eq,
    withinPage,Option.any_eq_true] at ok
  exact ⟨by omega,ok.2.2.2.1,ok.1⟩

def revision := fields [version,segment,segment,maybe,many 0 64 digest,changes,
  digest,digest,flag,num 0 6,maybe,provenance,positive]

theorem parentBound (ok : revision (.array [v,r,c,b,.array parents,d,t,i,l,o,s,p,m]) = true) :
    parents.length ≤ 64 ∧ (∀ x ∈ parents, digest x = true) ∧ changes d = true := by
  simp only [revision,fields,tuple,many,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have xs := ok.2.2.2.2
  exact ⟨xs.1.1.2,xs.1.2,xs.2.1⟩

theorem intentRequired (ok : revision (.array [v,r,c,b,ps,d,t,i,l,o,s,p,m]) = true) :
    digest i = true := by
  simp only [revision,fields,tuple,Bool.and_eq_true] at ok
  exact ok.2.2.2.2.2.2.2.1

def scopedEntry := tagged [fields [digest,flag,integer],CoreTree.link,CoreTree.sub]

def listing : Test
  | .array [dir,.array xs] =>
    optional path dir && many 0 65536 (counted 1 255) (.array xs) &&
    (xs.mapM (fun (x : Data) => match x with | .text n => some n | _ => none)).any fun (names : List String) =>
      names.all RepoPath.segment && CoreTree.names names
  | _ => false

def page : Test := fun x => withinPage x &&
  fields [version,num 0 63,paths scopedEntry,many 0 65536 listing] x

def rowBytes (x : Data × Data) : Option Nat := do
  let k ← JournalCbor.encodeAt 32 x.1
  let v ← JournalCbor.encodeAt 32 x.2
  return k.size + v.size

def ord : Data × Data → List UInt8
  | (.text path',_) => path'.toUTF8.toList
  | _ => []

def stats : Data × Nat → Option PageAdmission.Slice
  | (x@(.array [_,.nat n,.map es,.array ls]),k) => do
    guard (k = n ∧ page x = true)
    let rows := es.mergeSort fun a b => decide (ord a ≤ ord b)
    return (← rows.mapM rowBytes, ← ls.mapM fun v => (JournalCbor.encodeAt 32 v).map ByteArray.size)
  | _ => none

def manifest : Test
  | .array [.nat 1,.flag w,.array ids,.nat files,.nat dirs] =>
    many 1 64 digest (.array ids) && ScopePaging.enough files dirs &&
    decide (0 < dirs ∧ (w = true → ids.length = 1))
  | _ => false

def bundle : Test
  | .array [h@(.array [.nat 1,.flag w,.array ids,.nat f,.nat d]),.array ps] =>
    manifest h &&
    (if w then ps.isEmpty else decide (ids.length = ps.length) &&
      (ps.zipIdx.mapM stats).any (PageAdmission.admit f d))
  | _ => false

theorem pagesBound (ok : manifest (.array [.nat 1,.flag w,.array ids,.nat n,.nat d]) = true) :
    1 ≤ ids.length ∧ ids.length ≤ 64 ∧ ScopePaging.enough n d = true := by
  simp only [manifest,Bool.and_eq_true,many,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.2⟩

theorem compact (ok : bundle (.array [.array [.nat 1,.flag true,.array ids,.nat n,.nat d],.array ps]) = true) :
    ids.length = 1 ∧ ps = [] := by
  simp [bundle,manifest] at ok
  exact ⟨ok.1.2.2,ok.2⟩

theorem exactSlice (ok : bundle (.array [.array [.nat 1,.flag false,.array ids,.nat n,.nat d],.array ps]) = true) :
    ids.length = ps.length ∧ ∃ slices, ps.zipIdx.mapM stats = some slices ∧
      (PageAdmission.entries slices).length = n ∧ (PageAdmission.dirs slices).length = d ∧
      PageAdmission.greedy 0 slices = true := by
  simp only [bundle,Bool.false_eq_true,if_false,Bool.and_eq_true,Option.any_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨_,size,s,h,admit⟩ := ok
  exact ⟨size,s,h,(PageAdmission.exact admit).2.2⟩

#print axioms canonicalPaths
#print axioms fileChangeBounds
#print axioms parentBound
#print axioms intentRequired
#print axioms pagesBound
#print axioms compact
#print axioms exactSlice

end Wvn.CoreRevision
