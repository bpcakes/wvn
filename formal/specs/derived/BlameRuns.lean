import LineHistory
/- Proposed zero-based line offsets for PS-WIRE-DER-01. Run equality
   includes Intent, TaskRef and provenance. The end offset is computed
   over Nat and checked before encoding either u32 field. -/
namespace Wvn.BlameRuns
open LineHistory

structure Span where
  start : Nat
  count : Nat
  source : Attribution
  deriving DecidableEq

def prepend (i : Nat) (a : Attribution) : List Span → List Span
  | [] => [⟨i,1,a⟩]
  | s::ss => if s.source = a then ⟨i,s.count+1,a⟩::ss else ⟨i,1,a⟩::s::ss

def encode : Nat → List Attribution → List Span
  | _,[] => []
  | i,a::as => prepend i a (encode (i+1) as)

def expand (ss : List Span) := ss.flatMap fun s => List.replicate s.count s.source

def fits : Nat → List Span → Prop
  | _,[] => True
  | i,s::ss => s.start = i ∧ 0 < s.count ∧ fits (i+s.count) ss

def maximal : List Span → Prop
  | [] => True
  | [_] => True
  | s::t::ss => s.source ≠ t.source ∧ maximal (t::ss)

theorem contiguous (xs : List Attribution) (i : Nat) : fits i (encode i xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons a xs ih =>
    have tail := ih (i+1)
    rw [encode]
    cases h : encode (i+1) xs with
    | nil => simp [prepend,fits]
    | cons s ss =>
      rw [h] at tail
      have ⟨_,_,endOk⟩ := (show s.start = i+1 ∧ 0 < s.count ∧ fits (i+1+s.count) ss from tail)
      rw [prepend]
      split
      · rw [fits]
        exact ⟨rfl,Nat.succ_pos _,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endOk⟩
      · exact ⟨rfl,Nat.succ_pos _,tail⟩

theorem coalesced (xs : List Attribution) (i : Nat) : maximal (encode i xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons a xs ih =>
    have tail := ih (i+1)
    rw [encode]
    cases h : encode (i+1) xs with
    | nil => trivial
    | cons s ss =>
      rw [h] at tail
      rw [prepend]
      split
      · rename_i eq
        subst a
        cases ss <;> exact tail
      · rename_i ne
        exact ⟨Ne.symm ne,tail⟩

theorem lossless (xs : List Attribution) (i : Nat) : expand (encode i xs) = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (i+1)
    rw [encode]
    cases h : encode (i+1) xs with
    | nil =>
      rw [h] at tail
      rw [←tail]
      rfl
    | cons s ss =>
      rw [h] at tail
      rw [prepend]
      split
      · rename_i eq
        subst a
        simpa [expand,List.replicate_succ] using congrArg (List.cons s.source) tail
      · simp [expand] at tail ⊢
        exact tail

theorem bounds (ok : fits i ss) (hit : s ∈ ss) :
    i ≤ s.start ∧ 0 < s.count ∧ s.start + s.count ≤ i + (expand ss).length := by
  induction ss generalizing i with
  | nil => contradiction
  | cons t ts ih =>
    rw [fits] at ok
    have le : (expand (t::ts)).length = t.count + (expand ts).length := by simp [expand]
    rcases List.mem_cons.mp hit with rfl|sub
    · omega
    · have := ih ok.2.2 sub
      omega

def build (db : Index) (lines : List Site) := do
  let rows ← lines.mapM (blame db)
  guard (rows.length < 4294967296)
  return encode 0 rows

theorem complete (h : build db xs = some ss) :
    fits 0 ss ∧ maximal ss ∧ xs.mapM (blame db) = some (expand ss) ∧
    ∀ s ∈ ss, s.start < 4294967296 ∧ 0 < s.count ∧ s.count < 4294967296 := by
  simp [build,guard,Option.bind_eq_some_iff] at h
  obtain ⟨rows,labels,len,rfl⟩ := h
  refine ⟨contiguous _ _,coalesced _ _,by simpa [lossless] using labels,?_⟩
  intro s hit
  have b := bounds (contiguous _ _) hit
  rw [lossless] at b
  omega

theorem unique (h : build db xs = some ss) (k : build db xs = some ts) : ss = ts :=
  Option.some.inj (h.symm.trans k)

#print axioms contiguous
#print axioms coalesced
#print axioms lossless
#print axioms bounds
#print axioms complete
#print axioms unique

end Wvn.BlameRuns
