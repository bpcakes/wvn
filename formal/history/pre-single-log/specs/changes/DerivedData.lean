import Bonsai
import Closure
/- §3.2. A linear segment represents exactly the parent edges between
   consecutive assigned indices. Cross-segment and merge edges are explicit.
   No lookup complexity or serialization cost follows from this relation. -/
namespace Wvn.DerivedData
open Graph

structure Interval where
  first : Nat
  last : Nat

def covered (segments : List Interval) (v p : Nat) :=
  ∃ s ∈ segments, s.first < v ∧ v ≤ s.last ∧ p+1 = v

structure SegmentedChangelog where
  segments : List Interval
  extra : Nat → Nat → Prop

def decoded (d : SegmentedChangelog) (v p : Nat) :=
  covered d.segments v p ∨ d.extra v p

structure Correct (d : SegmentedChangelog) (parent : Nat → Nat → Prop) : Prop where
  internal : ∀ v p, covered d.segments v p → parent v p
  cross : ∀ v p, d.extra v p → parent v p
  complete : ∀ v p, parent v p → covered d.segments v p ∨ d.extra v p

theorem ancestry (ok : Correct d parent) : Reach (decoded d) v p ↔ Reach parent v p := by
  constructor
  · intro h
    induction h with
    | root => exact .root
    | edge _ e ih => exact .edge ih (e.elim (ok.internal _ _) (ok.cross _ _))
  · intro h
    induction h with
    | root => exact .root
    | edge _ e ih => exact .edge ih (ok.complete _ _ e)

theorem interval {d : SegmentedChangelog} (s : Interval) (hit : s ∈ d.segments)
    (low : s.first ≤ p) (inside : p ≤ v) (high : v ≤ s.last) : Reach (decoded d) v p := by
  induction inside with
  | refl => exact .root
  | @step a h ih =>
    have e : decoded d (a+1) a := .inl ⟨s,hit,Nat.lt_succ_of_le (Nat.le_trans low h),high,rfl⟩
    exact Graph.trans (.edge .root e) (ih (by omega))

def MergeBase (parent : Nat → Nat → Prop) (a b k : Nat) :=
  Reach parent a k ∧ Reach parent b k ∧
  ∀ closer, Reach parent a closer → Reach parent b closer → Reach parent closer k →
    Reach parent k closer

theorem sameBases (ok : Correct d parent) :
    MergeBase (decoded d) a b k ↔ MergeBase parent a b k := by
  simp only [MergeBase,ancestry ok]

abbrev Location := Nat × Nat
structure Index where
  copy : Location → Option Bonsai.CopyInfo
  previous : Location → Location → Prop
  rank : Nat → Nat
  change : Nat → Nat
  task : Nat → Nat
  provenance : Nat → Nat

def Fastlog (i : Index) (x y : Location) :=
  match i.copy x with
  | some fromRev => y = (fromRev.fromRev,fromRev.fromPath)
  | none => i.previous x y

theorem follows (copied : i.copy x = some c) :
    Fastlog i x y ↔ y = (c.fromRev,c.fromPath) := by simp [Fastlog,copied]

def Ordered (i : Index) := ∀ x y, Fastlog i x y → i.rank y.1 < i.rank x.1

theorem noCycle (ok : Ordered i) (path : Reach (Fastlog i) x y) : ¬Fastlog i y x := by
  have monotone : i.rank y.1 ≤ i.rank x.1 := by
    induction path with
    | root => exact Nat.le_refl _
    | edge _ step ih => exact Nat.le_trans (Nat.le_of_lt (ok _ _ step)) ih
  exact Nat.not_lt_of_ge monotone ∘ ok _ _

def attribution (i : Index) (source : Location) :=
  (source.1, i.change source.1, i.task source.1, i.provenance source.1)

def Blame (i : Index) (head : Location) (lineOrigin : Location → Prop)
    (read : Location → Prop) (record : Nat × Nat × Nat × Nat) :=
  ∃ x, Reach (Fastlog i) head x ∧ lineOrigin x ∧ read x ∧ record = attribution i x

theorem linked {read : Location → Prop} (ok : Blame i head origin read (v,c,t,p)) :
    c = i.change v ∧ t = i.task v ∧ p = i.provenance v ∧ ∃ path, read (v,path) := by
  obtain ⟨⟨rev,path⟩,_,_,visible,same⟩ := ok
  simp [attribution] at same
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same
  exact ⟨rfl,rfl,rfl,path,visible⟩

def skeleton (xs : List Fetch.Leaf) := xs.map Fetch.Leaf.path

theorem skeletonSound (xs : List Fetch.Leaf) (c : Fetch.Client) :
    Fetch.Complete c xs ↔ ∀ p ∈ skeleton xs, Fetch.effective c p := by
  simp [Fetch.Complete,skeleton]

#print axioms ancestry
#print axioms interval
#print axioms sameBases
#print axioms follows
#print axioms noCycle
#print axioms linked
#print axioms skeletonSound
end Wvn.DerivedData
