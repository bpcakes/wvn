import WireCbor
import UnicodePath
/- §3.2. Path identity is exact UTF-8 bytes split on ASCII slash.
   Build the semantic file_changes map in raw path order. A CBOR map
   separately compares the *encoded* keys. -/
namespace Wvn.RepoPath

def segment (s : String) : Bool :=
  decide (s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ '\x00' ∉ s.toList ∧ '/' ∉ s.toList ∧
          s.toUTF8.size ≤ 255) && UnicodePath.canonical s

def normalized (bs : ByteArray) : Option (List String) := do
  guard (1 ≤ bs.size ∧ bs.size ≤ 4096)
  let s ← WireCbor.utf8 bs
  let xs := s.splitOn "/"
  guard (xs ≠ [] ∧ xs.all segment = true ∧ String.intercalate "/" xs = s)
  return xs

theorem decoded (ok : normalized bs = some xs) :
    (String.intercalate "/" xs).toUTF8 = bs ∧ xs ≠ [] ∧
    (1 ≤ bs.size ∧ bs.size ≤ 4096) ∧
    ∀ x ∈ xs, (x ≠ "" ∧ x ≠ "." ∧ x ≠ ".." ∧ '\x00' ∉ x.toList ∧ '/' ∉ x.toList ∧
      x.toUTF8.size ≤ 255) ∧ UnicodePath.canonical x = true := by
  have size : 1 ≤ bs.size ∧ bs.size ≤ 4096 := by
    apply Classical.byContradiction
    intro h
    simp [normalized,guard,h,failure] at ok
  simp only [normalized,guard,bind,pure,failure,Option.bind_eq_some_iff,if_pos size,
    Option.bind_some] at ok
  obtain ⟨s,read,_,check,same⟩ := ok
  cases same
  split at check
  · rename_i h
    exact ⟨by rw [h.2.2]; exact (WireCbor.roundtrip read).2,h.1,size,
      by simpa [List.all_eq_true,segment] using h.2.1⟩
  · contradiction

theorem unique (yes : normalized bs = some xs) (also : normalized other = some xs) :
    bs = other := (decoded yes).1.symm.trans (decoded also).1

def overlaps (x y : List String) : Bool := x.isPrefixOf y || y.isPrefixOf x

def disjoint (paths : List (List String)) :=
  paths.Pairwise (fun a b => overlaps a b = false)

-- Raw UTF-8 order can place "a-b" between "a" and "a/b". For
-- collision detection only, sort a copy by whole segments. With
-- allowPrefix = false, compare strictly at a differing segment.
def branch (allowPrefix : Bool) : List String → List String → Bool
  | [],_ => allowPrefix
  | _::_,[] => false
  | a::xs,b::ys => if a = b then branch allowPrefix xs ys else decide (a < b)

theorem chain (flag : Bool) (x y z : List String)
    (xy : branch flag x y = true) (yz : branch flag y z = true) :
    branch flag x z = true := by
  induction x generalizing y z with
  | nil => exact xy
  | cons a xs ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      cases z with
      | nil => contradiction
      | cons c zs =>
        simp only [branch] at xy yz ⊢
        by_cases ab : a = b
        · subst a
          simp only [if_true] at xy
          by_cases bc : b = c
          · subst b
            rw [if_pos rfl] at yz ⊢
            exact ih ys zs xy yz
          · simpa only [if_neg bc] using yz
        · simp only [if_neg ab,decide_eq_true_eq] at xy
          by_cases bc : b = c
          · subst c
            simp [ab,xy]
          · simp only [if_neg bc,decide_eq_true_eq] at yz
            have lt := String.lt_trans xy yz
            have ne : a ≠ c := fun eq => String.lt_irrefl _ (eq ▸ lt)
            simp [ne,lt]

theorem total (xs ys : List String) : (branch true xs ys || branch true ys xs) = true := by
  induction xs generalizing ys with
  | nil => simp [branch]
  | cons a xs ih =>
    cases ys with
    | nil => simp [branch]
    | cons b ys =>
      by_cases eq : a = b
      · subst b
        simpa [branch] using ih ys
      · simp only [branch,if_neg eq,if_neg (Ne.symm eq),Bool.or_eq_true,decide_eq_true_eq]
        exact Classical.or_iff_not_imp_left.mpr fun h =>
          Classical.byContradiction fun g =>
            eq (String.le_antisymm (String.not_lt.mp g) (String.not_lt.mp h))

theorem divergence (xs ys : List String) :
    branch false xs ys = true ↔ branch true xs ys = true ∧ overlaps xs ys = false := by
  have relation (as bs : List String) :
      overlaps as bs = false ↔ ¬as <+: bs ∧ ¬bs <+: as := by
    simp [overlaps,←Bool.not_eq_true,List.isPrefixOf_iff_prefix]
  rw [relation]
  induction xs generalizing ys with
  | nil => simp [branch]
  | cons a xs ih =>
    cases ys with
    | nil => simp [branch]
    | cons b ys =>
      by_cases eq : a = b
      · subst b
        simpa [branch,List.cons_prefix_cons] using ih ys
      · simp [branch,List.cons_prefix_cons,eq,Ne.symm eq]

def separate (xs : List (List String)) :=
  WireCbor.adjacent (branch false) (xs.mergeSort (branch true))

theorem separateExact (xs : List (List String)) : separate xs = true ↔ disjoint xs := by
  rw [separate,WireCbor.allPairs (chain false)]
  have sorted := List.sorted_mergeSort (chain true) total xs
  have perm : disjoint (xs.mergeSort (branch true)) ↔ disjoint xs :=
    (List.mergeSort_perm xs (branch true)).pairwise_iff (by
      intro a b h
      simpa [overlaps,Bool.or_comm] using h)
  rw [←perm]
  exact ⟨fun pairs => pairs.imp fun yes => ((divergence _ _).mp yes).2,
         fun clean => (sorted.and clean).imp fun yes => (divergence _ _).mpr yes⟩

-- Segment collisions are tested at the first differing component. A/B
-- and a/C are different folded paths but A and a alias in their parent.
abbrev F := UnicodePath.fold
def visiblePair : List String → List String → Bool
  | [],_ | _,[] => true
  | a::xs,b::ys => if a = b then visiblePair xs ys else decide (F a ≠ F b)

def sameSpelling (xs : List (List String)) :=
  xs.Pairwise (fun a b => visiblePair a b = true)

def foldedBefore (xs ys : List String) := branch true (xs.map F) (ys.map F)

def good : List String → List String → Bool
  | [],_ => true
  | _::_,[] => false
  | a::xs,b::ys => if a = b then good xs ys else decide (F a < F b)

theorem symmetric (xs ys : List String) : visiblePair xs ys = visiblePair ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      by_cases eq : a = b
      · subst b; simp [visiblePair,ih]
      · simp [visiblePair,eq,Ne.symm eq,ne_comm]

theorem goodExact (xs ys : List String) :
    good xs ys = true ↔ foldedBefore xs ys = true ∧ visiblePair xs ys = true := by
  induction xs generalizing ys with
  | nil => simp [good,visiblePair,foldedBefore,branch]
  | cons a xs ih =>
    cases ys with
    | nil => simp [good,foldedBefore,branch]
    | cons b ys =>
      by_cases eq : a = b
      · subst b; simpa [good,visiblePair,foldedBefore,branch] using ih ys
      · by_cases alias : F a = F b
        · simp [good,visiblePair,eq,alias,String.lt_irrefl]
        · simp [good,visiblePair,foldedBefore,branch,eq,alias]

theorem goodChain (x y z : List String)
    (xy : good x y = true) (yz : good y z = true) : good x z = true := by
  induction x generalizing y z with
  | nil => rfl
  | cons a xs ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      cases z with
      | nil => contradiction
      | cons c zs =>
        simp only [good] at xy yz ⊢
        by_cases ab : a = b
        · subst a
          simp only [if_true] at xy
          by_cases bc : b = c
          · subst b
            rw [if_pos rfl] at yz ⊢
            exact ih ys zs xy yz
          · simpa only [if_neg bc] using yz
        · simp only [if_neg ab,decide_eq_true_eq] at xy
          by_cases bc : b = c
          · subst c; simp [ab,xy]
          · simp only [if_neg bc,decide_eq_true_eq] at yz
            have lt := String.lt_trans xy yz
            have ne : a ≠ c := fun eq => String.lt_irrefl _ (eq ▸ lt)
            simp [ne,lt]

def spellings (xs : List (List String)) :=
  WireCbor.adjacent good (xs.mergeSort foldedBefore)

theorem spellingExact : spellings xs = true ↔ sameSpelling xs := by
  rw [spellings,WireCbor.allPairs goodChain]
  have sorted := List.sorted_mergeSort
    (le := foldedBefore) (fun a b c => chain true (a.map F) (b.map F) (c.map F))
    (fun a b => total (a.map F) (b.map F)) xs
  have perm : sameSpelling (xs.mergeSort foldedBefore) ↔ sameSpelling xs :=
    (List.mergeSort_perm xs foldedBefore).pairwise_iff (by
      intro a b h
      rw [symmetric]
      exact h)
  rw [←perm]
  exact ⟨fun pairs => pairs.imp fun yes => ((goodExact _ _).mp yes).2,
         fun clean => (sorted.and clean).imp fun yes => (goodExact _ _).mpr yes⟩

theorem aliasAtDepth (base x y : List String) (different : a ≠ b) (alias : F a = F b) :
    visiblePair (base ++ a::x) (base ++ b::y) = false := by
  induction base with
  | nil => simp [visiblePair,different,alias]
  | cons _ _ ih => simpa [visiblePair] using ih

def safeSet (xs : List (List String)) := disjoint xs ∧ sameSpelling xs

def check (paths : List ByteArray) : Bool :=
  match paths.mapM normalized with
  | none => false
  | some xs => WireCbor.increasing id paths && (separate xs && spellings xs)

theorem accepted (ok : check paths = true) :
    paths.Pairwise (fun a b => a.toList < b.toList) ∧
    ∃ xs, paths.mapM normalized = some xs ∧ safeSet xs := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i xs parsed
    rw [Bool.and_eq_true,WireCbor.increasingExact,Bool.and_eq_true,separateExact,spellingExact] at ok
    exact ⟨ok.1,xs,parsed,ok.2⟩

theorem checkExact :
    check paths = true ↔ paths.Pairwise (fun a b => a.toList < b.toList) ∧
        ∃ xs, paths.mapM normalized = some xs ∧ safeSet xs := by
  refine ⟨accepted,?_⟩
  rintro ⟨sorted,xs,read,distinct⟩
  simp [check,read,WireCbor.increasingExact,separateExact,spellingExact,sorted,distinct.1,distinct.2]

theorem noCollision {xs : List (List String)} (ok : disjoint xs) (hi : i < xs.length) (hj : j < xs.length) (ordered : i < j) :
    ¬ xs[i] <+: xs[j] ∧ ¬ xs[j] <+: xs[i] := by
  have yes := List.pairwise_iff_getElem.mp ok i j hi hj ordered
  simpa [overlaps,← List.isPrefixOf_iff_prefix] using yes

theorem parent (a children : List String) : overlaps a (a ++ children) = true := by
  simp [overlaps,List.isPrefixOf_iff_prefix]

theorem duplicate (xs : List String) : overlaps xs xs = true := by
  simpa using parent xs []

#print axioms decoded
#print axioms unique
#print axioms chain
#print axioms total
#print axioms divergence
#print axioms separateExact
#print axioms symmetric
#print axioms goodExact
#print axioms goodChain
#print axioms spellingExact
#print axioms aliasAtDepth
#print axioms accepted
#print axioms checkExact
#print axioms noCollision
#print axioms parent
#print axioms duplicate

end Wvn.RepoPath
