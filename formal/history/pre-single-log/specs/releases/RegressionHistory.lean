import ProbePath
import CommitWire
/- sharded MUT-REL-02. Join a terminal session to its original landed rows,
   batch tips, CheckIdentity history and emitted event. Each input row
   pairs a LandedRevisionItem with that Check's canonical policy entry
   (null means absent). A probe here counts one midpoint consultation,
   including a cached or indeterminate result. -/
namespace Wvn.RegressionHistory
open RegressionWire SearchDecision WireCbor

structure Landed where
  change : String
  item : CommitWire.Item
  policy : Option ByteArray

def definition : Data → Option (Option ByteArray)
  | .null => some none
  | .bytes bytes => do
    let _ ← PolicyWire.entry (← ProtocolCbor.read bytes)
    return some bytes
  | _ => none

def row : Data → Option Landed
  | .array [d@(.array (.text c::_)),entry] => do
    return ⟨c,← CommitWire.item d,← definition entry⟩
  | _ => none

def path : List Landed → Bool
  | [] | [_] => true
  | x::y::xs => decide (y.item.base = some x.item.revision) && path (y::xs)

def revision (x : Landed) := x.item.revision
def tips (xs : List Landed) :=
  (xs.zipIdx.filter (fun x => x.1.item.tip)).map Prod.snd
def changed : List Landed → Bool
  | [] => false
  | x::xs => xs.any fun y => decide (y.policy ≠ x.policy)

def allKnown (xs : List Landed) (s : Session) :=
  decide (s.revisions = xs.map revision ∧ s.history.tips = tips xs ∧
    s.revisions.Nodup ∧ s.changed = changed xs ∧ s.probes = (ProbePath.schedule s.history).length) &&
  path xs && (xs.getLast?.bind Landed.policy).isSome && finalBracket s

theorem drift : changed (x::xs) = true ↔ ∃ y ∈ xs, y.policy ≠ x.policy := by
  simp [changed]

theorem unchanged (absent : changed (x::xs) = false) :
    ∀ y ∈ xs, y.policy = x.policy := by simpa [changed] using absent

theorem aligned (ok : allKnown xs s = true) :
    s.revisions = xs.map revision ∧ s.history.tips = tips xs ∧
    s.revisions.Nodup ∧ s.changed = changed xs ∧ s.probes = (ProbePath.schedule s.history).length ∧
    path xs = true ∧ (xs.getLast?.bind Landed.policy).isSome = true ∧ finalBracket s = true := by
  simpa only [allKnown,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

theorem adjacent (ok : path xs = true) (left : xs[i]? = some x)
    (right : xs[i+1]? = some y) : y.item.base = some x.item.revision := by
  induction xs generalizing i with
  | nil => simp at left
  | cons a xs ih =>
    cases xs with
    | nil => simp at right
    | cons b rest =>
      rw [path,Bool.and_eq_true,decide_eq_true_eq] at ok
      cases i with
      | zero => simp at left right; subst a; subst b; exact ok.1
      | succ i => exact ih ok.2 left right

def lookup (xs : List Landed) (v : ByteArray) :=
  (xs.find? (fun row => decide (revision row = v))).map Landed.change

theorem source (found : lookup xs v = some c) :
    ∃ x ∈ xs, revision x = v ∧ x.change = c := by
  simp only [lookup,Option.map_eq_some_iff] at found
  obtain ⟨x,hit,eq⟩ := found
  have same := List.find?_some hit
  exact ⟨x,List.mem_of_find?_eq_some hit,of_decide_eq_true same,eq⟩

def emit (s : Session) (xs : List Landed) (enabled : Bool) : Option Data := do
  guard (allKnown xs s = true)
  event (lookup xs) s enabled

theorem auto (ok : emit s (x::xs) enabled = some (.array [.nat 0,.array
    [.nat j,.bytes v,.text c,.flag true]])) :
    enabled = true ∧ (∀ y ∈ xs, y.policy = x.policy) ∧ s.revisions[j]? = some v ∧
    (∃ z ∈ (x::xs), revision z = v ∧ z.change = c) ∧
    j = s.lo+1 ∧ Regression.SafeBoundary (obs s.history) s.lo := by
  unfold emit at ok
  by_cases a : allKnown (x::xs) s = true
  · simp [guard,a] at ok
    obtain ⟨auth,rev,owner⟩ := exactName ok
    obtain ⟨on,stable,rfl,gap,why⟩ := guarded auth
    exact ⟨on,unchanged ((aligned a).2.2.2.1.symm.trans stable),rev,source owner,gap,why⟩
  · simp [guard,a,failure] at ok

theorem uncertainty (ok : allKnown xs s = true) (gap : s.hi ≠ s.lo+1) :
    (∃ i ∈ ProbePath.schedule s.history, s.lo < i ∧ i < s.hi ∧ obs s.history i = none) ∧
    authorization s enabled = none := by
  have terminal := (aligned ok).2.2.2.2.2.2.2
  refine ⟨?_,(ambiguous terminal gap).2⟩
  simp only [finalBracket,Bool.and_eq_true,decide_eq_true_eq] at terminal
  have stop := ProbePath.coverage terminal.2
  rw [←terminal.1.2] at stop
  exact stop.resolve_left gap

#print axioms drift
#print axioms unchanged
#print axioms aligned
#print axioms adjacent
#print axioms source
#print axioms auto
#print axioms uncertainty
end Wvn.RegressionHistory
