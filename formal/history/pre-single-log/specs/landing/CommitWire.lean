import PackWire
/- sharded WIRE-REP-03. Check the actual ordered tuple and the whole base
   chain. Closure and policy validity require additional state. -/
namespace Wvn.CommitWire
open WireCbor WireFields

def parent : Data → Option (Option ByteArray)
  | .null => some none
  | .bytes bs => if bs.size = 32 then some (some bs) else none
  | _ => none

structure Item where
  revision : ByteArray
  base : Option ByteArray
  tip : Bool

def item : Data → Option Item
  | .array [change,approved,actor,sponsor,atMs,.bytes revision,base,tree,git,.flag tip] => do
    guard (segmentId change && octets 32 approved && segmentId actor && segmentId sponsor && sql atMs &&
      sql git && decide (revision.size = 32) && octets 32 tree)
    return ⟨revision,← parent base,tip⟩
  | _ => none

def chain : Option ByteArray → List Item → Bool
  | _,[] => true
  | base,x::xs =>
    decide (x.base = base ∧ x.tip = xs.isEmpty) && chain (some x.revision) xs

inductive Linked : Option ByteArray → List Item → Prop where
  | nil : Linked base []
  | next (eq : x.base = base) (last : x.tip = xs.isEmpty)
      (rest : Linked (some x.revision) xs) : Linked base (x::xs)

theorem exact : chain base xs = true ↔ Linked base xs := by
  induction xs generalizing base with
  | nil => exact iff_of_true rfl .nil
  | cons x xs ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · exact fun h => .next h.1.1 h.1.2 h.2
    · intro h
      cases h with
      | next eq last rest => exact ⟨⟨eq,last⟩,rest⟩

theorem oneTip (h : Linked base xs) (nonempty : xs ≠ []) : (xs.filter Item.tip).length = 1 := by
  induction xs generalizing base with
  | nil => contradiction
  | cons x xs ih =>
    cases h with
    | next _ last rest =>
      cases xs with
      | nil => simp [List.filter,last]
      | cons y ys =>
        have zero : x.tip = false := last
        rw [List.filter,zero]
        exact ih rest (by simp)

def pack := PackWire.metadata

def overrideRule : Data → Bool
  | .array [waived,.array sponsors,.array sigs,reason] =>
    many 1 128 scopedId waived && many 1 64 segmentId (.array sponsors) &&
    many 1 64 (octets 64) (.array sigs) && decide (sponsors.length = sigs.length) &&
    text 1 4096 reason
  | _ => false

def digests (xs : List Data) : Option (List ByteArray) :=
  xs.mapM fun x => do
    let .bytes b := x | none
    guard (b.size = 32)
    return b

def retract (n : Nat) : Data → Bool
  | .array [rev,.array ds,.flag bump] =>
    decide (n = 1 ∧ ds.length ≤ 65536 ∧ bump = ds.isEmpty) &&
    octets 32 rev && (digests ds).any (increasing id)
  | _ => false

structure Snapshot where
  repo : String
  branch : String
  tip : Option ByteArray
  position : Nat

def snapshot : Data → Option Snapshot
  | .array [.text repo,.text branch,tip,.nat position] => do
    guard (identifier true repo && identifier false branch && bounded position)
    return ⟨repo,branch,← parent tip,position⟩
  | _ => none

def earlier (a b : Snapshot) :=
  decide (a.repo < b.repo ∨ a.repo = b.repo ∧ a.branch < b.branch)

def consumersOK : Data → Bool
  | .array xs => decide (xs.length ≤ 64) &&
    (xs.mapM snapshot).any (fun ys => decide (ys.Pairwise (fun a b => earlier a b = true)))
  | _ => false

theorem consumerBoundary (ok : consumersOK (.array xs) = true) :
    xs.length ≤ 64 ∧ ∃ ys, xs.mapM snapshot = some ys ∧
      ys.Pairwise (fun a b => a.repo < b.repo ∨ a.repo = b.repo ∧ a.branch < b.branch) := by
  cases h : xs.mapM snapshot <;> simp [consumersOK,h,earlier] at ok ⊢
  exact ok

theorem parentBytes (ok : parent p = some (some v)) : v.size = 32 := by
  fun_cases parent p <;> simp_all [parent] <;> split at ok <;> simp_all

theorem snapshotCap (ok : snapshot x = some s) : s.position < JournalFrame.maxSQL ∧
    (∀ t, s.tip = some t → t.size = 32) := by
  fun_cases snapshot x
  · simp [snapshot,bounded,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,bound⟩,tip,good,rfl⟩ := ok
    exact ⟨bound.2,fun _ hit => parentBytes (good.trans (congrArg some hit))⟩
  · simp_all [snapshot]

def read : Data → Option (Option ByteArray × List Item)
  | .array [landing,branch,actor,sponsor,when,tip,.array items,packs,policy,undo,consumers] => do
    guard (pos landing && slashId branch && segmentId actor && segmentId sponsor && sql when &&
      many 1 4096 pack packs &&
      opt overrideRule policy && opt (retract items.length) undo && consumersOK consumers)
    let base ← parent tip
    let revisions ← items.mapM item
    guard (1 ≤ revisions.length ∧ revisions.length ≤ 64 ∧ chain base revisions = true)
    return (base,revisions)
  | _ => none

theorem window (ok : read record = some (base,items)) :
    1 ≤ items.length ∧ items.length ≤ 64 ∧ Linked base items ∧
    (items.filter Item.tip).length = 1 := by
  fun_cases read record
  · simp [read,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,b,_,xs,_,⟨one,max,valid⟩,rfl,rfl⟩ := ok
    have link := exact.mp valid
    exact ⟨one,max,link,oneTip link (by intro eq; simp [eq] at one)⟩
  · simp_all [read]

theorem solo (ok : retract n r = true) : n = 1 := by
  fun_cases retract n r <;> simp_all [retract]

theorem epoch (ok : retract n (.array [rev,.array ds,.flag bump]) = true) :
    n = 1 ∧ ds.length ≤ 65536 ∧ (bump = true ↔ ds = []) := by
  simp only [retract,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨one,cap,rfl⟩,_⟩,_⟩ := ok
  exact ⟨one,cap,by simp⟩

theorem inlineOrder (ok : retract n (.array [rev,.array ds,.flag false]) = true) :
    ds ≠ [] ∧ ∃ xs, digests ds = some xs ∧ xs.Pairwise (fun a b => a.toList < b.toList) := by
  have nonempty : ds ≠ [] := fun h => by have := (epoch ok).2.2.mpr h; contradiction
  refine ⟨nonempty,?_⟩
  cases h : digests ds with
  | none => simp [retract,h] at ok
  | some xs =>
    simp only [retract,Bool.and_eq_true,h,Option.any_some] at ok
    exact ⟨xs,rfl,(increasingExact _ _).mp ok.2⟩

#print axioms exact
#print axioms oneTip
#print axioms consumerBoundary
#print axioms parentBytes
#print axioms snapshotCap
#print axioms window
#print axioms solo
#print axioms epoch
#print axioms inlineOrder
end Wvn.CommitWire
