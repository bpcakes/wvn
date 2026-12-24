import MatchingBlock
import Std

/- PS-MUT-LAND-01. Patience anchors are lines occurring exactly once on
   each side of the stripped rectangle. Tails retain the selected path
   by sharing its reversed list. In particular a replacement of a tail
   cannot change an earlier predecessor in some longer subsequence. -/
namespace Wvn.PatienceAlignment
open MatchingBlock (File Pair myers)
open TextLines (Raw)

abbrev Positions := Std.HashMap Raw (Option Nat)

def positions (f : File) : Positions :=
  f.zipIdx.foldl (fun m (s,i) =>
    m.alter s (fun found => some (if found.isSome then none else some i))) {}

def unique (a b : File) : List Pair :=
  let x := positions a
  let y := positions b
  a.zipIdx.toList.filterMap fun (s,i) => do
    guard ((x.get? s).join == some i)
    let j ← (y.get? s).join
    return (i,j)

abbrev Tails := Array (Nat × List Pair)
def lower (t : Tails) (j : Nat) : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | k+1,l,r =>
    if l < r then
      let m := (l+r)/2
      if (t.getD m (j,[])).1 < j then lower t j k (m+1) r
      else lower t j k l m
    else l

def place (t : Tails) (p : Pair) : Tails :=
  let i := lower t p.2 t.size 0 t.size
  let prior := if i = 0 then [] else (t.getD (i-1) (0,[])).2
  let row := (p.2,p::prior)
  if i = t.size then t.push row else t.setIfInBounds i row

def lis (ps : List Pair) : List Pair :=
  (((ps.foldl place #[]).back?).getD (0,[])).2.reverse

def anchors (a b : File) : List Pair :=
  if a.size+b.size > 128 then lis (unique a b) else []

def move (l r : Nat) (ps : List Pair) : List Pair :=
  ps.map fun (i,j) => (l+i,r+j)

def run (l r n : Nat) : List Pair :=
  (List.range n).map fun i => (l+i,r+i)

def link (recur : File → File → List Pair) (a b : File) :
    Nat → Nat → List Pair → List Pair
  | l,r,[] => move l r (recur (a.extract l) (b.extract r))
  | l,r,(i,j)::ps =>
      move l r (recur (a.extract l i) (b.extract r j)) ++
        (i,j)::link recur a b (i+1) (j+1) ps

def common (xs ys : File) : Nat :=
  ((xs.toList.zip ys.toList).takeWhile fun (a,b) => a == b).length

def align : Nat → File → File → List Pair
  | 0,_,_ => []
  | k+1,a,b =>
    if a.isEmpty || b.isEmpty then [] else
    let p := common a b
    let x := a.extract p
    let y := b.extract p
    let s := common x.reverse y.reverse
    let l := x.extract 0 (x.size-s)
    let r := y.extract 0 (y.size-s)
    let middle :=
      if l.isEmpty || r.isEmpty then [] else
      match anchors l r with
      | [] => myers l r
      | ps => link (align k) l r 0 0 ps
    run 0 0 p ++ move p p middle ++ run (a.size-s) (b.size-s) s

def check (a b : File) : Nat → Nat → List Pair → Bool
  | _,_,[] => true
  | l,r,(i,j)::ps =>
      decide (l ≤ i ∧ r ≤ j ∧ i < a.size ∧ j < b.size) &&
        a[i]? == b[j]? && check a b (i+1) (j+1) ps

def matching (a b : File) : Option (List Pair) := do
  let ps := align (min a.size b.size+1) a b
  guard (check a b 0 0 ps)
  return ps

theorem shrink {a b : File} (i : Nat) (hi : i < a.size) (j : Nat) (hj : j < b.size) :
    min (a.extract 0 i).size (b.extract 0 j).size < min a.size b.size ∧
    min (a.extract (i+1)).size (b.extract (j+1)).size < min a.size b.size := by
  simp only [Array.size_extract]; omega

theorem selected (h : check a b l r ps = true) (mem : (i,j) ∈ ps) :
    l ≤ i ∧ r ≤ j ∧ i < a.size ∧ j < b.size ∧ a[i]? = b[j]? := by
  induction ps generalizing l r with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases List.mem_cons.mp mem with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2⟩
    · have ⟨hx,hy,rest⟩ := ih h.2 tail
      exact ⟨by omega,by omega,rest⟩

theorem increasing (h : check a b l r ps = true) :
    ps.Pairwise (fun i j => i.1 < j.1 ∧ i.2 < j.2) := by
  induction ps generalizing l r with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [check,Bool.and_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun (i,j) mem => ?_,ih h.2⟩
    have ⟨hx,hy,_⟩ := selected h.2 mem
    exact ⟨hx,hy⟩

theorem certificate (h : matching a b = some ps) :
    ps = align (min a.size b.size+1) a b ∧
    ps.Pairwise (fun i j => i.1 < j.1 ∧ i.2 < j.2) ∧
    ∀ i j, (i,j) ∈ ps → i < a.size ∧ j < b.size ∧ a[i]? = b[j]? := by
  simp [matching,guard,Option.bind_eq_some_iff] at h
  obtain ⟨ok,rfl⟩ := h
  exact ⟨rfl,increasing ok,fun i j mem => (selected ok mem).2.2⟩

theorem empty {a b : File} (h : a.size+b.size ≤ 128) : anchors a b = [] := by
  simp [anchors,Nat.not_lt_of_ge h]

theorem replace : lis [(0,3),(1,4),(2,2),(3,7),(4,5)] = [(0,3),(1,4),(4,5)] := by
  decide

#print axioms shrink
#print axioms selected
#print axioms increasing
#print axioms certificate
#print axioms empty
#print axioms replace

end Wvn.PatienceAlignment
