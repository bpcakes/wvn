import ScopeCapacity
/- PS-WIRE-CHK-02. This module isolates cardinality. pageCount is the
   minimum before byte limits and maximum is the worst such minimum
   at admission. PageAdmission verifies the actual 1..64 greedy slices.
   Construct a compact
   legal Tree DAG. At each level the two entries named a and b reference
   the same child. A terminal directory has one file f.
   Reuse of a child TreeId cannot suppress a distinct RepoPath. -/
namespace Wvn.ScopePaging

def width : Nat := 65536
def maximum : Nat := 16
def size : Nat := maximum * width
def enough (files dirs : Nat) := decide (files ≤ size ∧ dirs ≤ size)
def pageCount (files dirs : Nat) := max 1 ((max files dirs + 65535) / 65536)

theorem fits :
    enough f d = true ↔ 1 ≤ pageCount f d ∧ pageCount f d ≤ maximum := by
  simp only [enough, size, maximum, width, pageCount, decide_eq_true_eq]
  omega

variable {α : Type}

theorem boundedPages (ok : (ps : List (List α)).length ≤ maximum)
    (le : ∀ p ∈ ps, p.length ≤ width) : ps.flatten.length ≤ size := by
  have bound : ps.flatten.length ≤ ps.length * width := by
    clear ok
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have pt := le p (by simp)
      have rest := ih fun q m => le q (by simp [m])
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ ok)

def leaves (height : Nat) := 2^height
def directories (height : Nat) := 2^(height+1) - 1
def bytesPerPath (height : Nat) := 2*height+1

theorem population (n : Nat) :
    (ScopeCapacity.paths n).length = leaves n ∧
    (ScopeCapacity.directories n).length = directories n := by
  refine ⟨ScopeCapacity.count n,?_⟩
  have count := ScopeCapacity.dirCount n
  unfold directories
  omega

theorem smallDAG :
    bytesPerPath 19 = 39 ∧ leaves 19 = 524288 ∧ directories 19 = 1048575 ∧
    enough (leaves 19) (directories 19) = true ∧
    enough (leaves 20) (directories 20) = false ∧
    pageCount (leaves 20) (directories 20) = 32 := by decide

theorem cannotEncode (ps : List (List (List String))) (ok : ps.length ≤ maximum)
    (le : ∀ p ∈ ps, p.length ≤ width) :
    ¬ (∀ p ∈ ScopeCapacity.directories 20, p ∈ ps.flatten) := by
  intro full
  have cap := boundedPages ok le
  have hd : size < directories 20 := by decide
  have h := ScopeCapacity.enough (ScopeCapacity.dirNames 20) full
  rw [(population 20).2] at h
  omega

def sliceWidth (count index : Nat) := min width (count - width*index)
def page (xs : List α) (i : Nat) := (xs.drop (width*i)).take width

theorem layout (xs : List α) (i : Nat) :
    (page xs i).length = sliceWidth xs.length i := by
  simp [page,sliceWidth]

theorem complete (h : i < n) :
    i / width < pageCount n d ∧ i % width < sliceWidth n (i / width) ∧
    width * (i / width) + i % width = i := by
  unfold sliceWidth pageCount width
  omega

theorem locate (h : xs[i]? = some x) :
    (page xs (i / width))[i % width]? = some x := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  have eq := (complete (d := 0) lt).2.2
  simp [page,List.getElem?_drop,eq,h,Nat.mod_lt _ (show 0 < width by decide)]

theorem uneven :
    enough 65537 3 = true ∧ pageCount 65537 3 = 2 ∧
    sliceWidth 65537 0 = 65536 ∧ sliceWidth 3 0 = 3 ∧ sliceWidth 3 1 = 0 := by decide

-- A five-byte name occupies six CBOR bytes. A symlink entry consists
-- of two array headers, a tag and a three-byte length plus 4096 bytes.
-- The Tree also has one pair header per member. The narrow page instead
-- repeats each selected name once in the root listing.
def treeBytes (n : Nat) := 7 + n * (1+6+2+1+3+4096)
def pageBytes (n : Nat) := 12 + n * (6+2+1+3+4096+6)

theorem uncompressed :
    enough 8192 1 = true ∧ pageCount 8192 1 = 1 ∧ sliceWidth 8192 0 = 8192 ∧
    treeBytes 8192 = 33660935 ∧ treeBytes 8192 ≤ 50*1024*1024 ∧
    pageBytes 8192 = 33701900 ∧ 32*1024*1024 < pageBytes 8192 := by decide

-- Duplicating this leaf Tree below 16 different root children is
-- within the cardinality limit. Even optimal page packing cannot hold
-- the path/entry map alone in sixteen 32 MiB members.
theorem aggregateBytes :
    enough (16*8192) 17 = true ∧
    maximum * (32*1024*1024) < 16*8192*(4096+6) := by decide

theorem cascade : 64 < (List.range 65).length := by simp

-- A second boundary needs only two Tree objects and one Blob.
-- Each distinct directory name refers to the same child Tree. Each
-- child filename refers to the same Blob. The path is their pair.
def paths2 (dirs files : List String) : List (String × String) :=
  dirs.flatMap (fun d => files.map (d,·))

theorem pairs : (d,f) ∈ paths2 dirs files ↔ d ∈ dirs ∧ f ∈ files := by
  simp [paths2]

theorem pathCount : (paths2 dirs files).length = dirs.length * files.length := by
  induction dirs with
  | nil => simp [paths2]
  | cons d dirs ih =>
    rw [show paths2 (d::dirs) files = files.map (d,·) ++ paths2 dirs files from rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem differentPaths (ds : dirs.Nodup) (fs : files.Nodup) :
    (paths2 dirs files).Nodup := by
  induction dirs with
  | nil => simp [paths2]
  | cons d dirs ih =>
    have ok := List.nodup_cons.mp ds
    rw [show paths2 (d::dirs) files = files.map (d,·) ++ paths2 dirs files from rfl,
      List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨fs.imp (by simp),ih ok.2,?_⟩
    intro x h y k same
    subst y
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
    exact ok.1 (pairs.mp k).1

theorem twoLevelLimit {dirs files : List String} (ds : dirs.Nodup) (fs : files.Nodup)
    (wide : dirs.length = 17) (many : files.length = 65536)
    (ps : List (List (String × String))) (ok : ps.length ≤ maximum)
    (le : ∀ p ∈ ps, p.length ≤ width) :
    ¬ (∀ d ∈ dirs, ∀ f ∈ files, (d,f) ∈ ps.flatten) := by
  intro full
  have limit := boundedPages ok le
  have total : (paths2 dirs files).length ≤ ps.flatten.length := by
    apply ScopeCapacity.enough (differentPaths ds fs)
    rintro ⟨d,f⟩ m
    exact full d (pairs.mp m).1 f (pairs.mp m).2
  rw [pathCount,wide,many] at total
  have tooMany : size < 17 * 65536 := by decide
  omega

#print axioms fits
#print axioms boundedPages
#print axioms population
#print axioms smallDAG
#print axioms cannotEncode
#print axioms layout
#print axioms complete
#print axioms locate
#print axioms uneven
#print axioms uncompressed
#print axioms aggregateBytes
#print axioms cascade
#print axioms pairs
#print axioms pathCount
#print axioms differentPaths
#print axioms twoLevelLimit

end Wvn.ScopePaging
