import LogReplay

import LogBounds

/- PS-CORE-02 and PS-WIRE-REL-01. Only page collections have a
   65,536-element bound. The journal is a stream. The paging functions
   below also model arbitrary bounded chunks of that stream. -/
namespace Wvn.BundleStream
open LogReplay

def Fits (frames packs redactions retired : Nat) :=
  0 < frames ∧ frames ≤ LogBounds.M-2 ∧ packs ≤ 65536^2 ∧ redactions ≤ 65536^2 ∧
  retired ≤ 65536^2

theorem independentLimits :
    Fits 65537 65537 65537 65537 ∧ Fits (LogBounds.M-2) (65536^2) (65536^2) (65536^2) ∧
    ¬Fits (LogBounds.M-1) 0 0 0 ∧ ¬Fits 1024 (65536^2+1) 0 0 ∧ ¬Fits 1024 0 (65536^2+1) 0 ∧
    ¬Fits 1024 0 0 (65536^2+1) := by
  unfold Fits
  decide

theorem maxFrames (slot : n < LogBounds.M-2) : n+1 ≤ 2^63-3 := by
  unfold LogBounds.M at slot
  omega

structure Block (P R T : Type) where
  index : Nat
  packs : List P
  erased : List R
  retired : List T
  encodedBytes : Nat

def verifyMeta (packs erased retired : Nat) (bs : List (Block P R T)) : Bool :=
  decide (0 < bs.length ∧ bs.length ≤ 65536 ∧
    (bs.flatMap Block.packs).length = packs ∧ (bs.flatMap Block.erased).length = erased ∧
    (bs.flatMap Block.retired).length = retired) &&
  bs.zipIdx.all fun (b,i) => decide (b.index = i ∧ b.packs.length ≤ 65536 ∧ b.erased.length ≤ 65536 ∧
    b.retired.length ≤ 65536 ∧ b.encodedBytes ≤ 16777216)

theorem counts (ok : verifyMeta p e r bs = true) :
    0 < bs.length ∧ bs.length ≤ 65536 ∧
    (bs.flatMap Block.packs).length = p ∧ (bs.flatMap Block.erased).length = e ∧
    (bs.flatMap Block.retired).length = r :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem contiguous (ok : verifyMeta p e r bs = true) (h : (b,i) ∈ bs.zipIdx) :
    b.index = i ∧ b.packs.length ≤ 65536 ∧ b.erased.length ≤ 65536 ∧
    b.retired.length ≤ 65536 ∧ b.encodedBytes ≤ 16777216 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ h)

theorem capacityExceeded : ¬Fits 257 (65536*65536 + 1) 0 0 := by
  unfold Fits
  decide

variable {α S : Type}

structure Page (α : Type) where
  start : Nat
  records : List α

def valid (p : Page α) (next : Nat) :=
  p.start = next ∧ 0 < p.records.length ∧ p.records.length ≤ 65536

def assemble (start : Nat) : List (Page α) → Option (List α)
  | [] => some []
  | p::ps =>
    if p.start = start ∧ 0 < p.records.length ∧ p.records.length ≤ 65536 then
      (assemble (start+p.records.length) ps).map (p.records ++ ·)
    else none

def pages (n : Nat) (xs : List α) : List (Page α) :=
  if xs.isEmpty then []
  else ⟨n,xs.take 65536⟩ :: pages (n+(xs.take 65536).length) (xs.drop 65536)
termination_by xs.length
decreasing_by
  rename_i h
  have nz : 0 < xs.length := List.length_pos_iff.mpr (by simpa using h)
  simp only [List.length_drop]
  omega

theorem lossless (n : Nat) (xs : List α) : assemble n (pages n xs) = some xs := by
  induction n,xs using pages.induct with
  | case1 n xs h => simp [pages, List.isEmpty_iff.mp h,assemble]
  | case2 n xs h ih =>
    rw [pages,if_neg h,assemble]
    have nz : 0 < xs.length := List.length_pos_iff.mpr (by simpa using h)
    have le : 0 < (xs.take 65536).length ∧ (xs.take 65536).length ≤ 65536 := by
      rw [List.length_take]
      omega
    rw [if_pos ⟨rfl,le⟩]
    simp only [ih,Option.map_some,List.take_append_drop]

theorem gap {p : Page α} (ne : p.start ≠ n) (ps : List (Page α)) : assemble n (p::ps) = none := by
  simp [assemble,ne]

theorem nonempty {p : Page α} (ok : assemble n (p::ps) = some xs) :
    valid p n ∧ ∃ more, assemble (n+p.records.length) ps = some more ∧ xs = p.records ++ more := by
  rw [assemble] at ok
  split at ok
  · rename_i h
    obtain ⟨more,rest,eq⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h,more,rest,eq.symm⟩
  · contradiction

def consume (step : S → α → Option S) (s : S) (n : Nat) : List (Page α) → Option S
  | [] => some s
  | p::ps => do
    guard (p.start = n ∧ 0 < p.records.length ∧ p.records.length ≤ 65536)
    let t ← replay step s p.records
    consume step t (n+p.records.length) ps

theorem consumeFull (step : S → α → Option S) (s : S)
    (ok : assemble n ps = some xs) : consume step s n ps = replay step s xs := by
  induction ps generalizing s n xs with
  | nil => simp [assemble] at ok; subst xs; rfl
  | cons p ps ih =>
    obtain ⟨h,more,tail,rfl⟩ := nonempty ok
    unfold valid at h
    rw [consume,LogReplay.append]
    simp [guard,h,ih _ tail]

theorem streaming (step : S → α → Option S) (s : S) (xs : List α) :
    consume step s 0 (pages 0 xs) = replay step s xs :=
  consumeFull step s (lossless 0 xs)

#print axioms independentLimits
#print axioms maxFrames
#print axioms counts
#print axioms contiguous
#print axioms capacityExceeded
#print axioms lossless
#print axioms gap
#print axioms nonempty
#print axioms consumeFull
#print axioms streaming

end Wvn.BundleStream
