import DerivedData
/- sharded MUT-DER-01. Exact reference search on the decoded DAG. Vertices
   are in parent-first order. The order of RevisionId bytes is independent
   of this numbering. Generations start at zero at a parentless vertex. -/
namespace Wvn.MergeBases
open Graph

structure Vertex where
  rev : ByteArray
  generation : Nat
  parents : List Nat

abbrev Dag := List Vertex

def atV (d : Dag) (v : Nat) := d[v]?.getD ⟨ByteArray.empty,0,[]⟩
def parent (d : Dag) (a b : Nat) := b ∈ (atV d a).parents
def prior (d : Dag) := ∀ a b, parent d a b → b < a

def next (d : Dag) (v : Nat) :=
  (atV d v).parents.foldl (fun g p => max g ((atV d p).generation+1)) 0

def valid (d : Dag) :=
  (List.range d.length).all (fun v =>
    let x := atV d v
    decide (x.rev.size = 32 ∧ x.parents.length ≤ 16 ∧ x.generation = next d v) &&
    x.parents.all (fun p => decide (p < v)) &&
    (List.range v).all (fun u => decide ((atV d u).rev ≠ x.rev)))

theorem decreases (ok : valid d = true) : prior d := by
  intro a b edge
  by_cases live : a < d.length
  · have row := List.all_eq_true.mp ok a (List.mem_range.mpr live)
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _ |>.mp
      (Bool.and_eq_true _ _ |>.mp row).1).2) b edge)
  · simp [parent,atV,List.getElem?_eq_none (Nat.le_of_not_lt live)] at edge

def reaches (d : Dag) : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | k+1,v,p => v == p || (atV d v).parents.any (fun next => reaches d k next p)

theorem first (h : Reach r v p) :
    v = p ∨ ∃ u, r v u ∧ Reach r u p := by
  induction h with
  | root => exact .inl rfl
  | edge _ move ih =>
    rcases ih with rfl | ⟨x,one,rest⟩
    · exact .inr ⟨_,move,.root⟩
    · exact .inr ⟨_,one,.edge rest move⟩

theorem exact (order : prior d) (depth : v < k) :
    reaches d k v p = true ↔ Reach (parent d) v p := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    simp only [reaches,Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
    constructor
    · rintro (rfl | ⟨u,edge,hit⟩)
      · exact .root
      · have lt := order v u edge
        exact Graph.trans (.edge .root edge) ((ih (by omega : u < k)).mp hit)
    · intro path
      rcases first path with eq | ⟨u,edge,rest⟩
      · exact .inl eq
      · have lt := order v u edge
        exact .inr ⟨_,edge,(ih (by omega : u < k)).mpr rest⟩

def ancestor (d : Dag) (v p : Nat) := reaches d (v+1) v p
def common (d : Dag) (a b v : Nat) := ancestor d a v && ancestor d b v

theorem shared (order : prior d) :
    common d a b k = true ↔ Reach (parent d) a k ∧ Reach (parent d) b k := by
  simp only [common,Bool.and_eq_true,ancestor,exact order (Nat.lt_succ_self _)]

def maximal (d : Dag) (a b k : Nat) :=
  common d a b k && (List.range d.length).all fun closer =>
    !(common d a b closer && ancestor d closer k) || ancestor d k closer

theorem stays (order : prior d) (live : a < d.length) (walk : Reach (parent d) a k) :
    k < d.length := by
  induction walk with
  | root => exact live
  | edge _ edge ih => exact Nat.lt_trans (order _ _ edge) ih

theorem isBase (order : prior d) (live : a < d.length) :
    maximal d a b k = true ↔ DerivedData.MergeBase (parent d) a b k := by
  simp only [maximal,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨commonAB,h⟩
    have both := (shared order).mp commonAB
    refine ⟨both.1,both.2,?_⟩
    intro x ax bx xk
    have test := h x (stays order live ax)
    have yes := (shared order).mpr ⟨ax,bx⟩
    have down : ancestor d x k = true := (exact order (Nat.lt_succ_self _)).mpr xk
    simp [yes,down] at test
    exact (exact order (Nat.lt_succ_self _)).mp test
  · rintro ⟨aK,bK,closer⟩
    refine ⟨(shared order).mpr ⟨aK,bK⟩,?_⟩
    intro x _
    by_cases cond : common d a b x = true ∧ ancestor d x k = true
    · have h := (shared order).mp cond.1
      have answer := closer x h.1 h.2 ((exact order (Nat.lt_succ_self _)).mp cond.2)
      exact Bool.or_eq_true _ _ |>.mpr (.inr ((exact order (Nat.lt_succ_self _)).mpr answer))
    · have no : (common d a b x && ancestor d x k) = false := by
        simpa [Bool.and_eq_true] using cond
      simp [no]

def leId : List UInt8 → List UInt8 → Bool
  | [],_ => true
  | _::_,[] => false
  | a::xs,b::ys => if a = b then leId xs ys else decide (a.toNat < b.toNat)

theorem idChain {x y z : List UInt8} (one : leId x y = true) (two : leId y z = true) :
    leId x z = true := by
  induction x generalizing y z with
  | nil => rfl
  | cons a xs ih =>
    cases y with
    | nil => contradiction
    | cons b ys =>
      cases z with
      | nil => contradiction
      | cons c zs =>
        simp only [leId] at one two ⊢
        by_cases ab : a = b
        · subst a
          simp only [if_true] at one
          split
          · next eq => subst c; exact ih one (by simpa using two)
          · next diff => simpa [diff] using two
        · simp only [if_neg ab,decide_eq_true_eq] at one
          by_cases bc : b = c
          · subst c; simp [ab,one]
          · simp only [if_neg bc,decide_eq_true_eq] at two
            have low := Nat.lt_trans one two
            have diff : a ≠ c := by intro eq; subst c; exact Nat.lt_irrefl _ low
            simp [diff,low]

theorem idTotal (x y : List UInt8) : leId x y = true ∨ leId y x = true := by
  induction x generalizing y with
  | nil => exact .inl rfl
  | cons a xs ih =>
    cases y with
    | nil => exact .inr rfl
    | cons b ys =>
      by_cases eq : a = b
      · subst b; simpa [leId] using ih ys
      · simp only [leId,if_neg eq,if_neg (Ne.symm eq),decide_eq_true_eq]
        have diff : a.toNat ≠ b.toNat := fun h => eq (UInt8.toNat_inj.mp h)
        omega

def earlier (d : Dag) (a b : Nat) :=
  let x := atV d a
  let y := atV d b
  decide (x.generation > y.generation ∨ x.generation = y.generation ∧ leId x.rev.toList y.rev.toList = true)

theorem chain (d : Dag) (a b c : Nat)
    (ab : earlier d a b = true) (bc : earlier d b c = true) : earlier d a c = true := by
  simp only [earlier,decide_eq_true_eq] at ab bc ⊢
  rcases ab with hi | ⟨eq,x⟩ <;> rcases bc with hi' | ⟨eq',y⟩
  · exact .inl (Nat.lt_trans hi' hi)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨eq.trans eq',idChain x y⟩

theorem total (d : Dag) (a b : Nat) : (earlier d a b || earlier d b a) = true := by
  simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
  rcases Nat.lt_trichotomy (atV d a).generation (atV d b).generation with low | eq | high
  · exact .inr (.inl low)
  · rcases idTotal (atV d a).rev.toList (atV d b).rev.toList with le | ge
    · exact .inl (.inr ⟨eq,le⟩)
    · exact .inr (.inr ⟨eq.symm,ge⟩)
  · exact .inl (.inl high)

def bases (d : Dag) (a b : Nat) :=
  ((List.range d.length).filter (maximal d a b)).mergeSort (earlier d)

theorem allMaximal (ok : valid d = true) (live : a < d.length) :
    k ∈ bases d a b ↔ DerivedData.MergeBase (parent d) a b k := by
  have order := decreases ok
  rw [bases,List.mem_mergeSort,List.mem_filter,List.mem_range,isBase order live]
  exact ⟨And.right,fun h => ⟨stays order live h.1,h⟩⟩

theorem ordered (d : Dag) (a b : Nat) :
    (bases d a b).Pairwise (fun i j => earlier d i j = true) :=
  List.sorted_mergeSort (chain d) (total d) _

theorem unique (d : Dag) (a b : Nat) : (bases d a b).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact List.Pairwise.filter _ List.nodup_range

theorem segments (ok : valid d = true) (live : a < d.length)
    (lossless : DerivedData.Correct c (parent d)) :
    k ∈ bases d a b ↔ DerivedData.MergeBase (DerivedData.decoded c) a b k :=
  (allMaximal ok live).trans (DerivedData.sameBases lossless).symm

#print axioms decreases
#print axioms first
#print axioms exact
#print axioms shared
#print axioms stays
#print axioms isBase
#print axioms idChain
#print axioms idTotal
#print axioms chain
#print axioms total
#print axioms allMaximal
#print axioms ordered
#print axioms unique
#print axioms segments
end Wvn.MergeBases
