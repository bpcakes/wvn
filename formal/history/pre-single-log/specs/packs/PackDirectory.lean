import PackBytes
/- The fanout is recomputed from the ordered BlobIds. A monotone array
   with the right final count alone would lose valid entries. -/
namespace Wvn.PackDirectory
open PackBytes
abbrev Id := Block 32
def first (i : Id) := (i.val.headD 0).val
def before (a b : Id) := List.Lex (· < ·) a.val b.val

theorem ordered {a b : Id} (h : before a b) : first a ≤ first b := by
  rcases a with ⟨_ | ⟨x,xs⟩,ha⟩
  · contradiction
  rcases b with ⟨_ | ⟨y,ys⟩,hb⟩
  · contradiction
  change List.Lex _ (x :: xs) (y :: ys) at h
  change x.val ≤ y.val
  cases h with
  | rel h => exact Nat.le_of_lt h
  | cons _ => exact Nat.le_refl _

theorem noSelf (xs : Bytes) : ¬List.Lex (· < ·) xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel lt => exact (Nat.lt_irrefl x.val) lt
    | cons h => exact ih h

theorem unique {ids : List Id} (h : ids.Pairwise before) : ids.Nodup :=
  by
    apply List.Pairwise.imp _ h
    intro a b e same
    subst b
    exact noSelf a.val e

def upper (ids : List Id) (x : Nat) := ids.countP (fun i => decide (first i ≤ x))
def lower (ids : List Id) (x : Nat) := ids.countP (fun i => decide (first i < x))

theorem prefixRange (ids : List Id) (x : Nat) :
    lower ids x = if x = 0 then 0 else upper ids (x-1) := by
  split
  · rename_i h
    simp [lower,h]
  · rename_i h
    apply List.countP_congr
    intro i _
    simp only [decide_eq_true_eq]
    omega

theorem monotone (ids : List Id) {i j : Nat} (le : i ≤ j) :
    upper ids i ≤ upper ids j := by
  apply List.countP_mono_left
  intro _ _
  simp only [decide_eq_true_eq]
  exact fun h => Nat.le_trans h le

theorem total (ids : List Id) : upper ids 255 = ids.length := by
  apply List.countP_eq_length.mpr
  intro x _
  exact decide_eq_true (Nat.le_of_lt_succ (x.val.headD 0).isLt)

-- A matching identifier at position pre.length is inside the search interval.
theorem inBucket (pre post : List Id) (i : Id)
    (sorted : (pre ++ i :: post).Pairwise before) :
    lower (pre ++ i :: post) (first i) ≤ pre.length ∧
    pre.length < upper (pre ++ i :: post) (first i) := by
  obtain ⟨_,after,both⟩ := List.pairwise_append.mp sorted
  have large := (List.pairwise_cons.mp after).1
  have none : (i :: post).countP (fun x => decide (first x < first i)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hit
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp hit with rfl | m
    · exact Nat.lt_irrefl _
    · exact Nat.not_lt_of_le (ordered (large x m))
  have all : pre.countP (fun x => decide (first x ≤ first i)) = pre.length := by
    apply List.countP_eq_length.mpr
    intro x hit
    exact decide_eq_true (ordered (both x hit i (.head _)))
  unfold lower upper
  rw [List.countP_append,none,Nat.add_zero,List.countP_append,all,List.countP_cons]
  refine ⟨List.countP_le_length,?_⟩
  simp

def wrong (i : Nat) : Nat := if i < 255 then 0 else 1

theorem wrongBucket :
    let zeroId : Id := ⟨List.replicate 32 0,by simp⟩
    (∀ i j, i ≤ j → wrong i ≤ wrong j) ∧ wrong 255 = [zeroId].length ∧
    wrong (first zeroId) = 0 ∧ upper [zeroId] (first zeroId) = 1 := by
  refine ⟨?_,rfl,rfl,by decide⟩
  intro i j h
  unfold wrong
  split <;> split <;> omega

def counts (ids : List Id) := (List.range 256).map (fun i => putLE 4 (upper ids i))
def metadata (rs : List IndexBounds.Record) := rs.map (fun r => (row r).flatten)
def index (ids : List Id) (rs : List IndexBounds.Record) :=
  (counts ids).flatten ++ (ids.map Subtype.val).flatten ++ (metadata rs).flatten

theorem dense {A : Type} (ls : List A) (f : A → Bytes) (w : Nat)
    (width : ∀ a, (f a).length = w) : (ls.map f).flatten.length = w * ls.length := by
  induction ls with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,width,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem fanoutSize (ids : List Id) : (counts ids).flatten.length = 1024 := by
  unfold counts
  rw [dense _ _ 4 (fun _ => putLength _ _),List.length_range]

theorem indexSize {ids : List Id} {rs : List IndexBounds.Record} (same : rs.length = ids.length) :
    (index ids rs).length = IndexBounds.directory 4 ids.length := by
  unfold index metadata
  rw [List.length_append,List.length_append,fanoutSize,dense _ _ 32 (fun a => a.property),
    dense _ _ 17 (by intro r; simp [row,putLength]),same]
  unfold IndexBounds.directory
  omega

theorem word (ids : List Id) (fit : ids.length < 256^4) {i : Nat} (byte : i < 256) :
    (counts ids)[i]?.map readLE = some (upper ids i) := by
  have h : upper ids i < 256^4 := Nat.lt_of_le_of_lt List.countP_le_length fit
  simp [counts,byte,roundTrip h]

#print axioms ordered
#print axioms noSelf
#print axioms unique
#print axioms prefixRange
#print axioms monotone
#print axioms total
#print axioms inBucket
#print axioms wrongBucket
#print axioms dense
#print axioms fanoutSize
#print axioms indexSize
#print axioms word
end Wvn.PackDirectory
