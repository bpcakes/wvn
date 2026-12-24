import WireCapacity
import ColumnBytes
/- PS-WIRE-JF-01 and PS-WIRE-REL-01. Compare every disclosure class
   with the 16 MiB ceiling. Include the all-foreign class so a newly
   created Repository can also stream the old prefix. A stub can be
   longer than a short public entry. -/
namespace Wvn.ProjectionBudget
open WireCapacity (fits32)
open OracleCbor (lead)
open PageAdmission (append)

structure Cell where
  scope : Option String
  bytes : Nat

inductive Filter where
  | full
  | repo (r : String)
  | other
  deriving DecidableEq

def disclosed : Filter → Option String → Bool
  | .full,_ | _,none => true
  | .repo r,some s => decide (r = s)
  | .other,some _ => false

def hidden (w : Nat) := 3+2*(2+(lead 2 w).size+w)

def cost (w : Nat) (q : Filter) (e : Cell) :=
  if disclosed q e.scope then 2+e.bytes else hidden w

def fixed (components : List ByteArray) (count : Nat) :=
  (lead 4 4).size + (components.map ByteArray.size).sum + (lead 4 count).size

def size (fixedPart w : Nat) (xs : List Cell) (q : Filter) :=
  fixedPart + (xs.map (cost w q)).sum

def classes (xs : List Cell) := Filter.full :: .other :: (xs.filterMap Cell.scope).map Filter.repo

def cap := 16777216

def allFit (fixedPart w : Nat) (xs : List Cell) :=
  (classes xs).all (fun q => decide (size fixedPart w xs q ≤ cap))

theorem foreign (miss : r ∉ xs.filterMap Cell.scope) :
    size n w xs (.repo r) = size n w xs .other := by
  have eq : xs.map (cost w (.repo r)) = xs.map (cost w .other) := by
    apply List.map_congr_left
    intro x m
    cases h : x.scope with
    | none => simp [cost,h,disclosed]
    | some s =>
      have ne : r ≠ s := fun hit => miss (List.mem_filterMap.mpr ⟨x,m,by rw [hit,h]⟩)
      simp [cost,h,disclosed,ne]
  rw [size,size,eq]

theorem complete : allFit n w xs = true ↔ ∀ q, size n w xs q ≤ cap := by
  simp only [allFit,List.all_eq_true,decide_eq_true_eq]
  refine ⟨?_,fun h q _ => h q⟩
  intro valid q
  cases q with
  | full => exact valid _ (by simp [classes])
  | other => exact valid _ (by simp [classes])
  | repo r =>
    by_cases h : r ∈ xs.filterMap Cell.scope
    · exact valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)))
    · rw [foreign h]
      exact valid _ (by simp [classes])

-- The on-disk frame has bare LogEntry values. A bundle with filter_repo
-- = null still wraps each entry in [0, entry], costing two more bytes.
def bare (n : Nat) (xs : List Cell) := n + (xs.map Cell.bytes).sum

theorem wrapping : size n w xs .full = bare n xs + 2*xs.length := by
  induction xs with
  | nil => simp [size,bare]
  | cons x xs ih =>
    simp only [size,bare,List.map_cons,List.sum_cons,List.length_cons,cost,disclosed,if_true] at *
    omega

theorem disk (ok : allFit n w xs = true) : bare n xs + 2*xs.length ≤ cap := by
  rw [← wrapping (w:=w)]
  exact complete.mp ok .full

theorem fitsPrefix (ok : allFit n w xs = true) (q : Filter) :
    fits32 (size n w xs q) = true := by
  have bound := complete.mp ok q
  simp only [cap] at bound
  simp only [fits32,decide_eq_true_eq]
  omega

-- At the byte ceiling, testing just the bare frame and every single
-- Repository projection can miss the all-disclosed bundle.
def both : List Cell := [⟨some "a",8000000⟩,⟨some "b",8777076⟩]

theorem unfiltered :
    bare 140 both = cap ∧ size 140 32 both .full = cap + 4 ∧
    size 140 32 both .other ≤ cap ∧ size 140 32 both (.repo "a") ≤ cap ∧
    size 140 32 both (.repo "b") ≤ cap ∧ allFit 140 32 both = false := by decide

def emit (header cells : List ByteArray) :=
  (header ++ [cells.foldl (· ++ ·) (lead 4 cells.length)]).foldl (· ++ ·) (lead 4 4)

theorem measured (parts rows : List ByteArray)
    (ok : rows.map ByteArray.size = xs.map (cost w q)) :
    (emit parts rows).size = size (fixed parts xs.length) w xs q := by
  have n : rows.length = xs.length := by simpa using congrArg List.length ok
  simp only [emit,PageAdmission.array,List.map_append,PageAdmission.sumAppend,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,size,fixed,n,ok]
  omega

theorem exported (parts rows : List ByteArray)
    (ok : rows.map ByteArray.size = xs.map (cost w q))
    (gate : allFit (fixed parts xs.length) w xs = true) :
    (emit parts rows).size ≤ cap := by
  rw [measured _ _ ok]
  exact complete.mp gate q

theorem disclosedShape (e : ByteArray) :
    (lead 4 2 ++ lead 0 0 ++ e).size = 2+e.size := by
  rw [append,append]
  rfl

theorem hiddenShape (alg : Nat) (a b : ByteArray) (bound : alg < 4)
    (same : a.size = b.size) (n : a.size ≤ 64) :
    ColumnBytes.Measured 32
      (.array [.nat 1,.array [.array [.nat alg,.bytes a],.array [.nat alg,.bytes b]]])
      (hidden a.size) := by
  have pair := ColumnBytes.short (by simp)
    (ColumnBytes.more (ColumnBytes.digest (k:=28) (alg:=alg) (by omega) n)
      (ColumnBytes.more (ColumnBytes.digest (alg:=alg) (b:=b) (by omega) (by omega)) ColumnBytes.done))
  exact ColumnBytes.castLen (ColumnBytes.short (by simp)
    (ColumnBytes.more (ColumnBytes.tag (n:=1) (by decide)) (ColumnBytes.more pair ColumnBytes.done)))
      (by unfold hidden; rw [←same]; omega)
-- Framing arithmetic, before other admission checks. A small foreign
-- slot replaces 2+40 bytes with 3+2*36. Checking only full is unsound.
def mix : List Cell := [⟨some "a",16777024⟩,⟨some "b",40⟩]

theorem mustCountStubs :
    size 140 32 mix .full ≤ cap ∧
    cap < size 140 32 mix (.repo "a") ∧
    allFit 140 32 mix = false := by decide

theorem allStubLength (w : Nat) (ok : w = 32 ∨ w = 48 ∨ w = 64) :
    hidden w = 11 + 2*w := by rcases ok with rfl|rfl|rfl <;> decide

#print axioms foreign
#print axioms complete
#print axioms wrapping
#print axioms disk
#print axioms fitsPrefix
#print axioms unfiltered
#print axioms measured
#print axioms exported
#print axioms disclosedShape
#print axioms hiddenShape
#print axioms mustCountStubs
#print axioms allStubLength

end Wvn.ProjectionBudget
