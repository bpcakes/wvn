import MyersCost
import LineMerge

/- PS-MUT-LAND-01. Myers charges one frontier point and one unit per
   matched snake line, including the complete final wave. Patience
   charges both stripped lengths before each scan over 128 lines.
   Each budget is shared across partitions and both alignments. These
   units measure line operations, independent of elapsed time. -/
namespace Wvn.MyersBudget
open MatchingBlock
open MyersCost (visits)

abbrev Run (α : Type) := Nat → Option (α × Nat)

def probe (a b : File) : Nat → Cursor → Run Cursor
  | _,_,0 => none
  | 0,c,f+1 => some (c,f)
  | k+1,c,f+1 => if same a b c then probe a b k (keep c) f else some (c,f)

def diagonal (a b : File) (c : Cursor) := probe a b (a.size-c.x) c

theorem probed (ok : probe a b k c fuel = some (d,left)) :
    d = snake a b k c ∧ left < fuel := by
  induction k generalizing c fuel with
  | zero =>
    cases fuel <;> simp [probe] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨rfl,Nat.lt_succ_self _⟩
  | succ k ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      rw [probe] at ok
      rw [snake]
      by_cases cont : same a b c
      · rw [if_pos cont] at ok ⊢
        obtain ⟨eq,lt⟩ := ih ok
        exact ⟨eq,Nat.lt_succ_of_lt lt⟩
      · rw [if_neg cont] at ok ⊢
        cases ok
        exact ⟨rfl,Nat.lt_succ_self _⟩

def row (a b : File) : Cursor → List Cursor → Run (List Cursor)
  | l,[],n => do
    let (x,m) ← diagonal a b (right l) n
    return ([x],m)
  | l,r::rs,n => do
    let (x,m) ← diagonal a b (choose l r) n
    let (xs,z) ← row a b r rs m
    return (x::xs,z)

theorem rowOK (ok : row a b l xs fuel = some (ds,left)) :
    ds = interior a b l xs ∧ left + ds.length ≤ fuel := by
  induction xs generalizing l fuel ds with
  | nil =>
    simp [row,Option.bind_eq_some_iff] at ok
    obtain ⟨x,yes,rfl⟩ := ok
    obtain ⟨eq,spent⟩ := probed yes
    exact ⟨by rw [eq]; rfl,spent⟩
  | cons r rs ih =>
    simp [row,Option.bind_eq_some_iff] at ok
    obtain ⟨x,m,yes,ys,more,rfl⟩ := ok
    obtain ⟨eq,spent⟩ := probed yes
    obtain ⟨tail,used⟩ := ih more
    refine ⟨by rw [eq,tail]; rfl,?_⟩
    rw [List.length_cons]; omega

def level (a b : File) : List Cursor → Run (List Cursor)
  | [],n => do
    let (x,m) ← diagonal a b zero n
    return ([x],m)
  | c::cs,n => do
    let (x,m) ← diagonal a b (down c) n
    let (xs,z) ← row a b c cs m
    return (x::xs,z)

theorem levelOK (ok : level a b prev fuel = some (ds,left)) :
    ds = wave a b prev ∧ left + ds.length ≤ fuel := by
  cases prev with
  | nil =>
    simp [level,Option.bind_eq_some_iff] at ok
    obtain ⟨x,yes,rfl⟩ := ok
    obtain ⟨eq,spent⟩ := probed yes
    exact ⟨by rw [eq]; rfl,spent⟩
  | cons c cs =>
    simp [level,Option.bind_eq_some_iff] at ok
    obtain ⟨x,m,yes,ys,more,rfl⟩ := ok
    obtain ⟨eq,spent⟩ := probed yes
    obtain ⟨tail,used⟩ := rowOK more
    refine ⟨by rw [eq,tail]; rfl,?_⟩
    rw [List.length_cons]; omega

def loop (a b : File) : Nat → List Cursor → Run (List Pair)
  | 0,_,_ => none
  | k+1,prev,n => do
    let (ds,m) ← level a b prev n
    match ds.find? (done a b) with
    | some c => return (c.pairs.reverse,m)
    | none => loop a b k ds m

theorem result (ok : loop a b k prev fuel = some (ps,left)) :
    ps = search a b k prev ∧ left + visits a b k prev ≤ fuel := by
  induction k generalizing prev fuel with
  | zero => contradiction
  | succ k ih =>
    simp [loop,Option.bind_eq_some_iff] at ok
    obtain ⟨ds,m,read,out⟩ := ok
    obtain ⟨rfl,used⟩ := levelOK read
    rw [search,visits]
    cases hit : (wave a b prev).find? (done a b) with
    | none =>
      simp only [hit] at out
      obtain ⟨eq,le⟩ := ih out
      exact ⟨eq,by simp; omega⟩
    | some c =>
      simp [hit] at out
      obtain ⟨rfl,rfl⟩ := out
      exact ⟨rfl,by simp; omega⟩

def limited (a b : File) (n : Nat) :=
  if a.isEmpty || b.isEmpty then some ([],n)
  else loop a b (a.size+b.size+1) [] n

theorem correct (ok : limited a b n = some (ps,left)) : ps = myers a b ∧ left ≤ n := by
  unfold limited at ok
  unfold myers
  split at ok
  · rename_i h; rw [if_pos h]; cases ok; exact ⟨rfl,Nat.le_refl _⟩
  · rename_i h; rw [if_neg h]
    obtain ⟨eq,spent⟩ := result ok
    exact ⟨eq,by omega⟩

theorem reject (apart : MyersCost.Apart a b) (lhs : a.isEmpty = false)
    (rhs : b.isEmpty = false) (size : n = a.size + b.size)
    (short : 2*budget < n*(n+1)) : limited a b budget = none := by
  simp [limited,lhs,rhs]
  cases hit : loop a b (a.size+b.size+1) [] budget with
  | none => rfl
  | some p =>
    obtain ⟨ps,left⟩ := p
    have := (result hit).2
    have lb := MyersCost.quadratic apart size
    rw [size] at lb short
    omega

open PatienceAlignment (move run common anchors link align)

-- The low-level Myers worker spends only its own counter. At the
-- alignment boundary, thread both counters in a single immutable value.
def allowance : Nat := 262144
def patienceAllowance : Nat := 1048576

structure Fuel where
  myers : Nat
  patience : Nat

def Fuel.spent (initial final : Fuel) (cost : Nat) : Prop :=
  final.myers ≤ initial.myers ∧ final.patience + cost = initial.patience

theorem idle (n : Fuel) : n.spent n 0 := ⟨Nat.le_refl _,rfl⟩

theorem combineCosts (h : Fuel.spent n m i) (k : Fuel.spent m z j) :
    n.spent z (i+j) := by
  unfold Fuel.spent at *
  omega

abbrev Match := File → File → Fuel → Option (List Pair × Fuel)
abbrev Cost := File → File → Nat

-- Count the stripped rectangles on the unmetered alignment tree. This
-- specification is used only in proofs. The evaluator never traverses
-- a subtree after exhaustion just to compute how much work it skipped.
def scanCost (a b : File) :=
  if a.size + b.size > 128 then a.size + b.size else 0

def partitionCost (cost : Cost) (a b : File) : Nat → Nat → List Pair → Nat
  | l,r,[] => cost (a.extract l) (b.extract r)
  | l,r,(i,j)::ps => cost (a.extract l i) (b.extract r j) +
      partitionCost cost a b (i+1) (j+1) ps

def middleCost (cost : Cost) (a b : File) :=
  if a.isEmpty || b.isEmpty then 0 else
  scanCost a b + match anchors a b with
    | [] => 0
    | ps => partitionCost cost a b 0 0 ps

def alignmentCost : Nat → Cost
  | 0,_,_ => 0
  | k+1,a,b =>
    if a.isEmpty || b.isEmpty then 0 else
    let p := common a b
    let x := a.extract p
    let y := b.extract p
    let s := common x.reverse y.reverse
    middleCost (alignmentCost k) (x.extract 0 (x.size-s)) (y.extract 0 (y.size-s))

def work (a b : File) := alignmentCost (min a.size b.size+1) a b

def refines (worker : Match) (original : File → File → List Pair) (cost : Cost) : Prop :=
  ∀ a b n ps left, worker a b n = some (ps,left) →
    ps = original a b ∧ Fuel.spent n left (cost a b)

def weave (recur : Match) (a b : File) : Nat → Nat → List Pair → Fuel →
    Option (List Pair × Fuel)
  | l,r,[],n => do
    let (xs,m) ← recur (a.extract l) (b.extract r) n
    return (move l r xs,m)
  | l,r,(i,j)::ps,n => do
    let (xs,m) ← recur (a.extract l i) (b.extract r j) n
    let (ys,z) ← weave recur a b (i+1) (j+1) ps m
    return (move l r xs ++ (i,j)::ys,z)

theorem shared (small : refines recur original cost)
    (ok : weave recur a b l r ps n = some (xs,left)) :
    xs = link original a b l r ps ∧ n.spent left (partitionCost cost a b l r ps) := by
  induction ps generalizing l r n xs with
  | nil =>
    simp [weave,Option.bind_eq_some_iff] at ok
    obtain ⟨v,h,rfl⟩ := ok
    obtain ⟨eq,le⟩ := small _ _ _ _ _ h
    exact ⟨by rw [eq]; rfl,le⟩
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp [weave,Option.bind_eq_some_iff] at ok
    obtain ⟨v,m,h,tail,yes,rfl⟩ := ok
    obtain ⟨eq,le⟩ := small _ _ _ _ _ h
    obtain ⟨more,lt⟩ := ih yes
    exact ⟨by rw [eq,more]; rfl,combineCosts le lt⟩

def middle (worker : Match) (a b : File) (n : Fuel) : Option (List Pair × Fuel) :=
  if a.isEmpty || b.isEmpty then some ([],n) else
  let charge := scanCost a b
  if n.patience < charge then none else
  let paid := {n with patience := n.patience - charge}
  match anchors a b with
  | [] => do
    let (ps,m) ← limited a b paid.myers
    return (ps,{paid with myers := m})
  | ps => weave worker a b 0 0 ps paid

theorem patienceExhausted (a b : File) (n : Fuel) (lhs : a.isEmpty = false)
    (rhs : b.isEmpty = false) (large : 128 < a.size + b.size)
    (short : n.patience < a.size + b.size) : middle worker a b n = none := by
  simp [middle,lhs,rhs,scanCost,large,short]

theorem smallMiddle {a b : File} (small : a.size + b.size ≤ 128) (n : Fuel) :
    middle worker a b n =
      (limited a b n.myers).map fun (ps,m) => (ps,{n with myers := m}) := by
  by_cases empty : a.isEmpty || b.isEmpty
  · simp [middle,empty,limited]
  · simp only [middle,if_neg empty,scanCost,if_neg (Nat.not_lt_of_ge small),
      Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,PatienceAlignment.empty small]
    cases limited a b n.myers <;> rfl

-- Even when the scan finds no anchors, the fallback must keep the
-- exact Patience debit. Equality with the remaining budget is legal.
theorem paidFallback {a b : File} (lhs : a.isEmpty = false) (rhs : b.isEmpty = false)
    (large : 128 < a.size + b.size) (absent : anchors a b = [])
    (enough : a.size + b.size ≤ p) (ok : limited a b n = some (ps,m)) :
    middle worker a b ⟨n,p⟩ = some (ps,⟨m,p-(a.size+b.size)⟩) := by
  simp [middle,lhs,rhs,scanCost,large,Nat.not_lt_of_ge enough,absent,ok]

theorem middleOK (small : refines worker original cost)
    (ok : middle worker a b n = some (xs,left)) :
    xs = (if a.isEmpty || b.isEmpty then [] else
          match anchors a b with
          | [] => myers a b
          | ps => link original a b 0 0 ps) ∧ n.spent left (middleCost cost a b) := by
  unfold middle at ok
  unfold middleCost
  split at ok
  · rename_i h; rw [if_pos h,if_pos h]; cases ok; exact ⟨rfl,idle n⟩
  · rename_i h; rw [if_neg h,if_neg h]
    by_cases short : n.patience < scanCost a b
    · simp [short] at ok
    simp only [if_neg short] at ok
    let paid := {n with patience := n.patience - scanCost a b}
    have charge : n.spent paid (scanCost a b) :=
      ⟨Nat.le_refl _,Nat.sub_add_cancel (Nat.le_of_not_lt short)⟩
    cases hit : anchors a b with
    | nil =>
      simp [hit,Option.bind_eq_some_iff] at ok
      obtain ⟨ps,m,good,rfl,rfl⟩ := ok
      obtain ⟨eq,le⟩ := correct good
      exact ⟨eq,combineCosts charge ⟨le,rfl⟩⟩
    | cons =>
      rw [hit] at ok
      obtain ⟨eq,le⟩ := shared small ok
      exact ⟨eq,combineCosts charge le⟩

def patched : Nat → Match
  | 0,_,_,_ => none
  | k+1,a,b,n => do
    if a.isEmpty || b.isEmpty then return ([],n) else
    let p := common a b
    let x := a.extract p
    let y := b.extract p
    let s := common x.reverse y.reverse
    let (xs,left) ← middle (patched k) (x.extract 0 (x.size-s)) (y.extract 0 (y.size-s)) n
    return (run 0 0 p ++ move p p xs ++ run (a.size-s) (b.size-s) s,left)

theorem alignment (k : Nat) : refines (patched k) (align k) (alignmentCost k) := by
  induction k with
  | zero => intro _ _ _ _ _ h; contradiction
  | succ k ih =>
    intro a b n xs left ok
    rw [patched] at ok
    rw [align,alignmentCost]
    split at ok
    · rename_i h; rw [if_pos h,if_pos h]; cases ok; exact ⟨rfl,idle n⟩
    · rename_i h; rw [if_neg h,if_neg h]
      simp only [bind,pure,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨ps,m⟩,good,out⟩ := ok
      obtain ⟨eq,le⟩ := middleOK ih good
      cases Option.some.inj out
      refine ⟨?_,le⟩
      simp only [eq]
      generalize common a b = p
      generalize (a.extract p) = x
      generalize (b.extract p) = y
      generalize common x.reverse y.reverse = s
      generalize (x.extract 0 (x.size-s)) = u
      generalize (y.extract 0 (y.size-s)) = v
      cases anchors u v <;> rfl

def matchBoth (a b : File) (fuel : Fuel) : Option (List Pair × Fuel) := do
  let (ps,left) ← patched (min a.size b.size+1) a b fuel
  guard (PatienceAlignment.check a b 0 0 ps)
  return (ps,left)

theorem matchCost (ok : matchBoth a b n = some (ps,left)) :
    PatienceAlignment.matching a b = some ps ∧ n.spent left (work a b) := by
  simp [matchBoth,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,call,good,rfl,rfl⟩ := ok
  obtain ⟨eq,le⟩ := alignment _ _ _ _ _ _ call
  exact ⟨by simp [PatienceAlignment.matching,← eq,good,guard],le⟩

-- Keep the wire-facing pair and the caller-selected Myers limit.
def matching (a b : File) (fuel : Nat) : Option (List Pair × Nat) :=
  (matchBoth a b ⟨fuel,patienceAllowance⟩).map fun (ps,left) => (ps,left.myers)

theorem equivalent (ok : matching a b budget = some (ps,left)) :
    PatienceAlignment.matching a b = some ps ∧ left ≤ budget := by
  obtain ⟨⟨_,_⟩,call,out⟩ := Option.map_eq_some_iff.mp ok
  cases out
  obtain ⟨eq,le⟩ := matchCost call
  exact ⟨eq,le.1⟩

-- Charge both alignments to the same allowances and run the canonical
-- hunk and diff3 checks on the metered results.
open TextLines (Raw lines lf)
open LineEdits (Edit pieces before after locate)
open LineClusters (clusters scan)

def script (a b : Lines) (n : Fuel) : Option (List Edit × Fuel) := do
  let (ps,left) ← matchBoth a.toArray b.toArray n
  let spans := CanonicalHunks.normalize a.toArray b.toArray
    (CanonicalHunks.raw a.toArray.size b.toArray.size 0 0 ps)
  let cs := pieces a.toArray b.toArray 0 spans
  guard (cs.flatMap before = a ∧ cs.flatMap after = b)
  return (locate cs 0,left)

theorem edits (ok : script a b n = some (es,left)) :
    LineEdits.edits a b = some es ∧ n.spent left (work a.toArray b.toArray) := by
  simp [script,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨ps,_,hit,good,rfl,rfl⟩ := ok
  obtain ⟨exactPs,le⟩ := matchCost hit
  exact ⟨by simp [LineEdits.edits,LineEdits.partition,CanonicalHunks.hunks,
    exactPs,guard,good],le⟩

def join (x a b : Lines) (n : Fuel) : Option (Lines × Fuel) := do
  let (left,k) ← script x a n
  let (right,rest) ← script x b k
  let out ← LineMerge.applyGroups x.toArray 0 (clusters (scan left right))
  return (out,rest)

def totalWork (x a b : Lines) := work x.toArray a.toArray + work x.toArray b.toArray

theorem clean (ok : join x a b n = some (out,left)) :
    LineMerge.merged x a b = some out ∧ n.spent left (totalWork x a b) := by
  simp [join,Option.bind_eq_some_iff] at ok
  obtain ⟨l,k,a1,r,_,b1,_,both,rfl,rfl⟩ := ok
  obtain ⟨eq1,le⟩ := edits a1
  obtain ⟨eq2,lt⟩ := edits b1
  exact ⟨by simpa [LineMerge.merged,eq1,eq2] using both,combineCosts le lt⟩

def binary (x a b : Raw) :=
  x.contains 0 || a.contains 0 || b.contains 0

def bounded (x a b : Raw) :=
  decide (x.length ≤ 262144 ∧ a.length ≤ 262144 ∧ b.length ≤ 262144)

def merge (x a b : Raw) (n : Nat) :=
  if a = b then some (a,n) else
  if a = x then some (b,n) else
  if b = x then some (a,n) else
  if binary x a b || !bounded x a b then none else
  (join (lines lf x) (lines lf a) (lines lf b) ⟨n,patienceAllowance⟩).map fun (out,left) =>
    (out.flatten,left.myers)

theorem transfer (ok : merge x a b n = some (out,left)) :
    LineMerge.merge x a b = some out ∧ left ≤ n := by
  unfold merge at ok
  unfold LineMerge.merge
  split at ok
  · rename_i h; rw [if_pos h]; cases ok; exact ⟨rfl,Nat.le_refl _⟩
  rename_i h
  rw [if_neg h]
  split at ok
  · rename_i h; rw [if_pos h]; cases ok; exact ⟨rfl,Nat.le_refl _⟩
  rename_i h₂
  rw [if_neg h₂]
  split at ok
  · rename_i h; rw [if_pos h]; cases ok; exact ⟨rfl,Nat.le_refl _⟩
  rename_i h₃
  rw [if_neg h₃]
  split at ok
  · contradiction
  obtain ⟨⟨ys,m⟩,admitted,eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨exactMerge,le⟩ := clean admitted
  cases eq
  rw [exactMerge]
  exact ⟨rfl,le.1⟩

-- In particular, even if each alignment fits in isolation, a combined
-- overrun rejects the merge for every caller-supplied Myers limit.
theorem mergeExhausted (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (over : patienceAllowance < totalWork (lines lf x) (lines lf a) (lines lf b)) :
    merge x a b n = none := by
  simp only [merge,if_neg ab,if_neg ax,if_neg bx]
  split
  · rfl
  · cases accepted : join (lines lf x) (lines lf a) (lines lf b) ⟨n,patienceAllowance⟩ with
    | none => rfl
    | some res =>
      obtain ⟨out,left⟩ := res
      have total := (clean accepted).2.2
      exact (Nat.not_le_of_lt over (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq total))).elim

theorem noApproval (conflict : LineMerge.merge x a b = none) :
    merge x a b budget = none := by
  cases ok : merge x a b budget with
  | none => rfl
  | some p =>
    obtain ⟨out,n⟩ := p
    have := (transfer ok).1
    rw [conflict] at this
    contradiction

theorem binaryConflict (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (nul : binary x a b = true) : merge x a b n = none := by
  simp [merge,ab,ax,bx,nul]

theorem trivial (x y : Raw) (n : Nat) :
    merge x y y n = some (y,n) ∧ merge x x y n = some (y,n) ∧ merge x y x n = some (y,n) := by
  by_cases h : x = y
  · subst x; simp [merge]
  · simp [merge,h,Ne.symm h]

theorem nontrivial (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x)
    (ok : merge x a b allowance = some (out,left)) :
    binary x a b = false ∧
    (lines lf x).length ≤ 262144 ∧ (lines lf a).length ≤ 262144 ∧
    (lines lf b).length ≤ 262144 ∧ left ≤ allowance ∧ LineMerge.merge x a b = some out := by
  obtain ⟨eq,le⟩ := transfer ok
  simp only [merge,if_neg ab,if_neg ax,if_neg bx] at ok
  split at ok
  · contradiction
  · rename_i h
    simp [bounded] at h
    exact ⟨h.1,TextLines.bounded x lf h.2.1,TextLines.bounded a lf h.2.2.1,
      TextLines.bounded b lf h.2.2.2,le,eq⟩

def decision (base left right : Raw) := (merge base left right allowance).map Prod.fst

theorem refinesMerge (ok : decision x a b = some out) :
    LineMerge.merge x a b = some out ∧
    ∃ left ≤ allowance, merge x a b allowance = some (out,left) := by
  obtain ⟨⟨y,k⟩,used,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨(transfer used).1,_,(transfer used).2,used⟩

#print axioms probed
#print axioms rowOK
#print axioms levelOK
#print axioms result
#print axioms correct
#print axioms reject
#print axioms idle
#print axioms combineCosts
#print axioms shared
#print axioms patienceExhausted
#print axioms smallMiddle
#print axioms paidFallback
#print axioms middleOK
#print axioms alignment
#print axioms matchCost
#print axioms equivalent
#print axioms edits
#print axioms clean
#print axioms transfer
#print axioms mergeExhausted
#print axioms noApproval
#print axioms binaryConflict
#print axioms trivial
#print axioms nontrivial
#print axioms refinesMerge

end Wvn.MyersBudget
