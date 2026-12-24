import ScopeListing
/- PS-WIRE-DER-01. Six structural records. Each posting is interpreted
   as a zero-based index into indexed_paths. SymbolPages enforces flat-stream order and page boundaries.
   Extents use BoundedSqlInt. The source admission limit is independent. -/
namespace Wvn.CoreDerived
open RecordCbor SignedRecords
open WireCbor (Data)

def child : Test
  | .array [.text name,k,d] => RepoPath.segment name && bit k && maybe d
  | _ => false

def skeleton := fields [version,digest,many 0 65536 child]
def dag : Test
  | .array [v,level,.nat lo,.nat hi,parents,rev] =>
    version v && num 0 255 level && num lo (LogBounds.M-1) (.nat hi) &&
      many 0 64 (fun x => integer x && match x with | .nat n => decide (n < lo) | _ => false) parents && digest rev
  | _ => false

def fastlog := fields [version,digest,path,optional CoreRevision.copy]
def blame := fields [version,u32,u32,digest,segment,digest,optional slash,CoreRevision.provenance]

def slot (n : Nat) : Test
  | .nat x => decide (x < n ∧ x < 4294967296)
  | _ => false

def posting (n : Nat) := fields [bytes 3 3,many 1 65536 (slot n)]

def pathBytes : Data → Option ByteArray
  | .text p => some p.toUTF8
  | _ => none

def inBucket (n : Nat) : Test
  | .array [.bytes g,_] => g.data[0]?.any (fun b => b.toNat == n)
  | _ => false

def trigram : Test
  | .array [.nat 1,rev,.nat bucket,shard,.array ids,rows] =>
    digest rev && num 0 255 (.nat bucket) && num 0 65535 shard && decide (ids.length ≤ 65536) && (ids.mapM pathBytes).any RepoPath.check &&
    many 0 65536 (fun x => posting ids.length x && inBucket bucket x) rows
  | _ => false

def symbol := fields [version,digest,u32,many 0 65536
  (fields [path,counted 1 1024,num 0 7,integer,integer])]

theorem intervals (ok : dag (.array [v,l,.nat lo,.nat hi,.array ps,r]) = true) :
    lo ≤ hi ∧ hi < LogBounds.M ∧ ps.length ≤ 64 := by
  simp only [dag,num,many,Bool.and_eq_true,decide_eq_true_eq] at ok
  have large : 0 < LogBounds.M := by decide
  omega

theorem prior (ok : dag (.array [v,l,.nat lo,.nat hi,.array ps,r]) = true) (m : Data.nat i ∈ ps) :
    i < lo := by
  simp only [dag,many,Bool.and_eq_true,List.all_eq_true] at ok
  exact of_decide_eq_true (ok.1.2.2 _ m).2

theorem memberBucket
    (ok : trigram (.array [.nat 1,r,.nat bucket,shard,.array ids,.array rows]) = true)
    (m : row ∈ rows) : posting ids.length row = true ∧ inBucket bucket row = true := by
  simp only [trigram,many,Bool.and_eq_true,List.all_eq_true] at ok
  exact ok.2.2 _ m

theorem resolves (ok : posting n (.array [key,.array positions]) = true)
    (present : Data.nat i ∈ positions) : i < n := by
  simp only [posting,fields,tuple,many,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have hit := ok.2.1.2 _ present
  exact (of_decide_eq_true hit : i < n ∧ i < 4294967296).1

theorem sorted (ok : trigram (.array [.nat 1,r,.nat bucket,shard,.array ids,rows]) = true) :
    ∃ xs, ids.mapM pathBytes = some xs ∧ xs.Pairwise (fun a b => a.toList < b.toList) := by
  have names := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [Option.any_eq_true] at names
  obtain ⟨xs,h,k⟩ := names
  exact ⟨xs,h,(RepoPath.accepted k).1⟩

theorem bucketBound : 256 * 256 = (65536 : Nat) ∧
    16 * 65536 = (1048576 : Nat) := by decide

theorem symbolOverflow : (65537 : Nat) > 65536 ∧ 65537 * 16 < (4194304 : Nat) := by decide

theorem blobTrigrams : 65536 < (256:Nat)*256*256 ∧
    65537*3 ≤ (262144:Nat) := by decide

#print axioms intervals
#print axioms prior
#print axioms memberBucket
#print axioms resolves
#print axioms sorted
#print axioms bucketBound
#print axioms symbolOverflow
#print axioms blobTrigrams

end Wvn.CoreDerived
