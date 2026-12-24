import CorePack
import PackDirectory

/- PS-WIRE-PACK-02. Width-independent byte ordering, fanout and exact
   role lookup. Decompressor and primitive checks live outside this table. -/
namespace Wvn.CoreDirectory
open CorePack (Footer Row rowFields rowAt)
open PackBytes (Bytes putLE readLE putLength roundTrip)
open PackDirectory (dense noSelf)

abbrev Id := Bytes
def first (i : Id) := (i.headD 0).val
def before (a b : Id) := List.Lex (· < ·) a b

theorem ordered {a b : Id} (h : before a b) : first a ≤ first b := by
  cases a with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    cases b with
    | nil => cases h
    | cons y ys =>
      change x.val ≤ y.val
      cases h with
      | rel lt => exact Nat.le_of_lt lt
      | cons _ => exact Nat.le_refl _

theorem unique {ids : List Id} (h : ids.Pairwise before) : ids.Nodup :=
  by
    apply List.Pairwise.imp _ h
    intro a b e same
    subst b
    exact noSelf a e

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
  exact decide_eq_true (Nat.le_of_lt_succ (x.headD 0).isLt)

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

def counts (ids : List Id) := (List.range 256).map (fun i => putLE 4 (upper ids i))

theorem fanoutSize (ids : List Id) : (counts ids).flatten.length = 1024 := by
  unfold counts
  rw [dense _ _ 4 (fun _ => putLength _ _),List.length_range]


theorem word (ids : List Id) (fit : ids.length < 256^4) {i : Nat} (byte : i < 256) :
    (counts ids)[i]?.map readLE = some (upper ids i) := by
  have h : upper ids i < 256^4 := Nat.lt_of_le_of_lt List.countP_le_length fit
  simp [counts,byte,roundTrip h]

structure Entry where
  id : Bytes
  row : Row
  deriving DecidableEq

def directory (es : List Entry) :=
  let ids := es.map Entry.id
  (counts ids).flatten ++ ids.flatten ++ (es.map (fun x => (rowFields x.row).flatten)).flatten

def continuous (bound off : Nat) : List Row → Bool
  | [] => off == bound
  | r::rs => r.offset == off && decide (0 < r.compressed ∧ off ≤ bound ∧ r.compressed ≤ bound-off)
      && continuous bound (off+r.compressed) rs

def arranged (es : List Entry) :=
  (es.map Entry.row).mergeSort fun a b => decide (a.offset ≤ b.offset)

-- Strict adjacent comparisons are linear even for the full .widx.
-- Transitivity gives the same all-pairs order and uniqueness.
def increasing {α : Type} [LT α] [DecidableLT α] [DecidableEq α] : List (List α) → Bool
  | [] | [_] => true
  | x :: y :: zs => decide (x < y) && increasing (y :: zs)

theorem allPairs {α : Type} [LT α] [DecidableLT α] [DecidableEq α]
    (step : ∀ {a b c : α}, a < b → b < c → a < c) (xs : List (List α)) :
    increasing xs = true ↔ xs.Pairwise (fun a b => List.Lex (· < ·) a b) := by
  induction xs with
  | nil => simp [increasing]
  | cons x ys ih =>
    cases ys with
    | nil => simp [increasing]
    | cons y zs =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons (a := x)]
      constructor
      · rintro ⟨lt,sorted⟩
        refine ⟨?_,sorted⟩
        intro z h
        rcases List.mem_cons.mp h with rfl | m
        · exact lt
        · exact List.lex_trans step lt ((List.pairwise_cons.mp sorted).1 z m)
      · exact fun ⟨all,rest⟩ => ⟨all y List.mem_cons_self,rest⟩

def validate (f : Footer) (es : List Entry) (table : Bytes) :=
  es.length == f.count &&
    es.all (fun e => e.id.length == RecordCbor.hashWidth f.alg && rowAt f e.row) &&
    increasing (es.map Entry.id) &&
    continuous f.offset 0 (arranged es) && directory es == table

theorem strictIds (ok : validate f es table = true) :
    (es.map Entry.id).Pairwise before ∧ (es.map Entry.id).Nodup := by
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have ord := (allPairs (α := Fin 256) (fun a b => Nat.lt_trans a b) (es.map Entry.id)).mp (Bool.and_eq_true_iff.mp check).2
  exact ⟨ord,unique ord⟩

theorem directorySize (ok : validate f es table = true) :
    table.length = 1024 + (RecordCbor.hashWidth f.alg + 17)*f.count := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  have all := ok.1.1.1.2
  have equal : (es.map Entry.id).flatten.length = RecordCbor.hashWidth f.alg * es.length := by
    clear ok
    induction es with
    | nil => simp
    | cons e more ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,(all e (.head _)).1,
        ih (fun x mem => all x (List.mem_cons_of_mem _ mem)),List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [←ok.2]
  unfold directory
  simp only [List.length_append,fanoutSize,equal,
    dense es _ 17 (fun _ => CorePack.rowSize _),ok.1.1.1.1,Nat.add_mul,Nat.add_assoc]

theorem exactCover (ok : continuous bound off rows = true) :
    off + (rows.map Row.compressed).sum = bound := by
  induction rows generalizing off with
  | nil => simpa [continuous] using ok
  | cons x xs ih =>
    simp only [continuous,Bool.and_eq_true] at ok
    simpa [Nat.add_assoc] using ih ok.2

theorem localBounds (ok : continuous bound off rows = true) (m : r ∈ rows) :
    off ≤ r.offset ∧ 0 < r.compressed ∧ r.offset+r.compressed ≤ bound := by
  induction rows generalizing off with
  | nil => contradiction
  | cons x xs ih =>
    simp only [continuous,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rcases List.mem_cons.mp m with eq|tail
    · subst r; omega
    · have h := ih ok.2 tail; omega

theorem noOverlap (ok : continuous bound off rows = true) :
    rows.Pairwise (fun a b => a.offset+a.compressed ≤ b.offset) := by
  induction rows generalizing off with
  | nil => simp
  | cons x xs ih =>
    simp only [continuous,Bool.and_eq_true,beq_iff_eq] at ok
    exact List.pairwise_cons.mpr ⟨fun _ m => ok.1.1.symm ▸ (localBounds ok.2 m).1,ih ok.2⟩

def lookup (f : Footer) (es : List Entry) (alg : Nat) (key : Id) (expected : Nat) :=
  if f.alg = alg then es.find? (fun x => x.id == key && x.row.kind == expected) else none

theorem role (ok : lookup f es alg key expected = some e) :
    f.alg = alg ∧ e ∈ es ∧ e.id = key ∧ e.row.kind = expected := by
  unfold lookup at ok
  split at ok
  · rename_i h
    exact ⟨h,List.mem_of_find?_eq_some ok,by simpa using List.find?_some ok⟩
  · contradiction

theorem uniqueEntry {es : List Entry} (h : (es.map Entry.id).Nodup)
    (mx : x ∈ es) (my : y ∈ es) (same : x.id = y.id) : x = y := by
  induction es with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp mx with rfl|lx <;> rcases List.mem_cons.mp my with rfl|ly
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,ly,same.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_,lx,same⟩))
    · exact ih tail lx ly

theorem conflict (hit : lookup f es a key k = some x) (other : lookup f es a key j = some y)
    (ok : validate f es table = true) : x = y ∧ k = j := by
  obtain ⟨_,mx,ex,hx⟩ := role hit
  obtain ⟨_,my,ey,hy⟩ := role other
  have eq := uniqueEntry (strictIds ok).2 mx my (ex.trans ey.symm)
  exact ⟨eq,hx.symm.trans ((congrArg (fun z => z.row.kind) eq).trans hy)⟩

#print axioms ordered
#print axioms unique
#print axioms prefixRange
#print axioms monotone
#print axioms total
#print axioms inBucket
#print axioms fanoutSize
#print axioms word
#print axioms allPairs
#print axioms strictIds
#print axioms directorySize
#print axioms exactCover
#print axioms localBounds
#print axioms noOverlap
#print axioms role
#print axioms uniqueEntry
#print axioms conflict

end Wvn.CoreDirectory
