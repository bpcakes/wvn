import CoreDerived
import DerivedData
/- PS-WIRE-DER-01. Number Revisions in order of first publication in
   the authenticated prefix. Keep newest first. Level-zero succession
   can be implicit only when the new vertex has just its predecessor
   as parent. Store the complete parent list at the low endpoint.
   The log still supplies the identity of each interior Revision. -/
namespace Wvn.DagSlots
open Graph

structure Vertex where
  revision : Nat
  parents : List Nat
  deriving DecidableEq

structure Segment where
  low : Nat
  high : Nat
  parents : List Nat
  head : Nat
  deriving DecidableEq

def ordered : List Vertex → Bool
  | [] => true
  | v::vs => decide (v.parents.length ≤ 65 ∧ v.parents.Nodup ∧ ∀ p ∈ v.parents, p < vs.length) &&
    ordered vs

def one (n : Nat) (v : Vertex) : Segment := ⟨n,n,v.parents,v.revision⟩
def add (n : Nat) (v : Vertex) : List Segment → List Segment
  | [] => [one n v]
  | s::ss => if s.low ≤ s.high ∧ n = s.high+1 ∧ v.parents = [s.high] then
      ⟨s.low,n,s.parents,v.revision⟩::ss else one n v::s::ss

def compress : List Vertex → List Segment
  | [] => []
  | v::vs => add vs.length v (compress vs)

def parent : List Vertex → Nat → Nat → Prop
  | [],_,_ => False
  | v::vs,i,j => (i = vs.length ∧ j ∈ v.parents) ∨ parent vs i j

def edge (s : Segment) (i j : Nat) :=
  (i = s.low ∧ j ∈ s.parents) ∨ (s.low < i ∧ i ≤ s.high ∧ i = j+1)

def read (ss : List Segment) (i j : Nat) := ∃ s ∈ ss, edge s i j

theorem cons : read (s::ss) i j ↔ edge s i j ∨ read ss i j := by
  simp [read]

theorem single : edge (one n v) i j ↔ i = n ∧ j ∈ v.parents := by
  simp only [one,edge]
  grind

theorem insert (ss : List Segment) :
    read (add n v ss) i j ↔ (i = n ∧ j ∈ v.parents) ∨ read ss i j := by
  cases ss with
  | nil => simp [add,cons,single]
  | cons s ss =>
    rw [add]
    split
    · rename_i h
      rw [cons,cons,h.2.2,List.mem_singleton]
      simp only [edge]
      grind
    · rw [cons,single]

theorem exactEdges (vs : List Vertex) : read (compress vs) i j ↔ parent vs i j := by
  induction vs with
  | nil => simp [parent,compress,read]
  | cons v vs ih => rw [compress,parent,insert,ih]

theorem sameRelation (vs : List Vertex) : read (compress vs) = parent vs := by
  funext i j
  exact propext (exactEdges _)

theorem exactReach (vs : List Vertex) :
    Reach (read (compress vs)) i j ↔ Reach (parent vs) i j := by rw [sameRelation]

theorem exactBases (vs : List Vertex) :
    DerivedData.MergeBase (read (compress vs)) i j k ↔
      DerivedData.MergeBase (parent vs) i j k := by rw [sameRelation]

theorem older (ok : ordered vs = true) (h : read (compress vs) i j) :
    j < i ∧ i < vs.length := by
  rw [exactEdges] at h
  induction vs with
  | nil => simp [parent] at h
  | cons v vs ih =>
    rw [parent] at h
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons]
    rcases h with ⟨rfl,m⟩|r
    · exact ⟨ok.1.2.2 _ m,Nat.lt_succ_self _⟩
    · have := ih ok.2 r
      omega

theorem layout (ok : ordered vs = true) (s : Segment) (hit : s ∈ compress vs) :
    s.low ≤ s.high ∧ s.high < vs.length ∧ s.parents.length ≤ 65 ∧ ∀ p ∈ s.parents, p < s.low := by
  induction vs generalizing s with
  | nil => simp [compress] at hit
  | cons v vs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons]
    have head : ∀ t, t = one vs.length v →
        t.low ≤ t.high ∧ t.high < vs.length + 1 ∧ t.parents.length ≤ 65 ∧
        ∀ p ∈ t.parents, p < t.low := by
      rintro _ rfl
      exact ⟨Nat.le_refl _,Nat.lt_succ_self _,ok.1.1,ok.1.2.2⟩
    rw [compress] at hit
    cases e : compress vs with
    | nil =>
      simp [add,e] at hit
      exact head s hit
    | cons t ts =>
      have keep : ∀ q ∈ t::ts, q.low ≤ q.high ∧ q.high < vs.length + 1 ∧
          q.parents.length ≤ 65 ∧ ∀ p ∈ q.parents, p < q.low := by
        intro q m
        obtain ⟨a,b,c,d⟩ := ih ok.2 q (by rw [e]; exact m)
        exact ⟨a,Nat.lt_succ_of_lt b,c,d⟩
      rw [e,add] at hit
      split at hit
      · rcases List.mem_cons.mp hit with rfl|m
        · obtain ⟨a,b,c,d⟩ := keep t (by simp)
          exact ⟨Nat.le_trans a (Nat.le_of_lt_succ b),Nat.lt_succ_self _,c,d⟩
        · exact keep _ (List.mem_cons_of_mem _ m)
      · exact (List.mem_cons.mp hit).elim (head s) (keep s)

#print axioms cons
#print axioms single
#print axioms insert
#print axioms exactEdges
#print axioms sameRelation
#print axioms exactReach
#print axioms exactBases
#print axioms older
#print axioms layout

end Wvn.DagSlots
