import SignedRecords
/- PS-WIRE-TREE-01. Positive conflict occurrences preserve multiplicity.
   Both base and positive submodules contribute to the flag rollup. -/
namespace Wvn.CoreTree
open SignedRecords RecordCbor
open WireCbor (Data)

def encoded (x : Data) := (JournalCbor.encodeAt 32 x).map ByteArray.toList

def file : Test
  | .array [blob,rep,.flag chunked,.flag _,.nat n] =>
    digest blob && digest rep && integer (.nat n) &&
    (if n ≤ 262144 then !chunked && encoded blob == encoded rep else chunked)
  | _ => false

def git := tagged [bytes 20 20,bytes 32 32]
def link := fields [bytes 1 4096]
def sub := fields [git]
def term := tagged [file,link,sub]
def side := fields [term,fields [segment,digest,u32,counted 0 256]]

def ordered (xs : List Data) : Bool :=
  (xs.mapM encoded).any fun ys => decide (ys.Pairwise (· ≤ ·))

def conflict : Test
  | .array [base,.array xs] =>
    optional term base && many 2 16 side (.array xs) && ordered xs
  | _ => false

def isGit : Test
  | .array [.nat 2,_] => true
  | _ => false

def flags : Data → Bool × Bool
  | .array [.nat 2,.array [_,.flag c,.flag g]] => (c,g)
  | .array [.nat 3,_] => (false,true)
  | .array [.nat 4,.array [base,.array xs]] =>
    (true,isGit base || xs.any fun x => match x with
      | .array [item,_] => isGit item
      | _ => false)
  | _ => (false,false)

def entry := tagged [file,link,fields [digest,flag,flag],sub,conflict]

def parseEntry : Data → Option (String × Bool × Bool)
  | .array [.text name,value] =>
    if RepoPath.segment name && entry value then some (name,flags value) else none
  | _ => none

def names (xs : List String) :=
  decide ((xs.map (fun x => x.toUTF8.toList)).Pairwise (· < ·) ∧
    (xs.map UnicodePath.fold).Nodup)

def tree : Test
  | .array [.nat 1,.flag conflicts,.flag modules,.array es] =>
    decide (es.length ≤ 65536) && (es.mapM parseEntry).any fun items =>
      names (items.map Prod.fst) && (items.any (·.2.1)) == conflicts && (items.any (·.2.2)) == modules
  | _ => false

theorem small (ok : file (.array [blob,rep,.flag chunk,.flag mode,.nat n]) = true) (h : n ≤ 262144) :
    chunk = false ∧ encoded blob = encoded rep := by
  simp only [file,h,if_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  exact ok.2

theorem large (ok : file (.array [blob,rep,.flag chunk,.flag mode,.nat n]) = true) (h : 262144 < n) :
    chunk = true := by
  simp only [file, Nat.not_le.mpr h,if_false,Bool.and_eq_true] at ok
  exact ok.2

theorem exactFlags (ok : tree (.array [.nat 1,.flag c,.flag m,.array es]) = true) :
    ∃ items, es.mapM parseEntry = some items ∧ names (items.map Prod.fst) = true ∧
      (items.any (·.2.1)) = c ∧ (items.any (·.2.2)) = m := by
  simp only [tree,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at ok
  obtain ⟨_,items,h,⟨a,b⟩,d⟩ := ok
  exact ⟨items,h,a,b,d⟩

theorem occurrenceOrder (ok : conflict (.array [b,.array xs]) = true) :
    2 ≤ xs.length ∧ xs.length ≤ 16 ∧ (∀ x ∈ xs, side x = true) ∧
      ∃ ys, xs.mapM encoded = some ys ∧ ys.Pairwise (· ≤ ·) := by
  simp only [conflict,many,Bool.and_eq_true,ordered,Option.any_eq_true,List.all_eq_true,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.2.1.1,ok.1.2.1.2,ok.1.2.2,ok.2⟩

#print axioms small
#print axioms large
#print axioms exactFlags
#print axioms occurrenceOrder

end Wvn.CoreTree
