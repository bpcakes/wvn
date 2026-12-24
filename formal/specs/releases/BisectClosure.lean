import ProbeSchedule
import ReceiptRule
import CompanionRecords
/- PS-WIRE-REL-01 and PS-MUT-REL-01. The resolver supplies the authoritative
   branch, ordered revisions, batch tips and completed check observations.
   Cache misses, cancellation, timeout and missing policy resolution by
   themselves do not establish failure. Rechecking a saved report never
   trusts its claimed adjacency, policy bit or revision association. -/
namespace Wvn.BisectClosure
open SearchDecision Regression SequenceWire
open WireCbor (Data)

def observe (pass definiteFailure : Bool) : Option Bool :=
  if pass then some true else if definiteFailure then some false else none

def probe (r : EvidenceClosure.Reader) (verify : SignatureBinding.Verify)
    (p : ReceiptRule.Policy) (s : ReceiptRule.Snapshot) (env : ByteArray)
    (entries : List ReceiptCut.Entry) (definiteFailure : Bool) :=
  observe (entries.any (ReceiptRule.reuse r verify p s env)) definiteFailure

theorem passing :
    probe r verify p s env xs f = some true ↔
      ∃ e ∈ xs, (e.recorded ≤ s.now ∧ s.now < LogBounds.M) ∧ ∃ item c spec,
       ReceiptCut.checked r verify e = some (item,c) ∧
       ReceiptRule.configured r.hash p = some spec ∧
       ReceiptRule.Eligible r p s spec env item c := by
  cases f <;> simp [probe,observe,List.any_eq_true,ReceiptRule.sameRow,and_assoc]

theorem failing :
    probe r verify p s env xs f = some false ↔ f = true ∧
      ∀ e ∈ xs, ReceiptRule.reuse r verify p s env e = false := by
  cases f <;> simp [probe,observe]

theorem unresolved (miss : ∀ e ∈ xs, ReceiptRule.reuse r verify p s env e = false) :
    probe r verify p s env xs false = none := by
  have noneLive : xs.any (ReceiptRule.reuse r verify p s env) = false := by simpa using miss
  simp [probe,observe,noneLive]

structure Point where
  revision : Digest
  change : String
  policy : Digest
  result : Option Bool
  deriving DecidableEq

structure Path where
  id : String
  repo : String
  branch : String
  checkId : String
  evalPolicy : Digest
  tips : List Nat
  points : List Point

def history (p : Path) : History := ⟨p.points.map Point.result,p.tips,65535⟩
def revs (p : Path) := p.points.map Point.revision

def ready (p : Path) :=
  decide (p.points.length ≤ 65536 ∧ p.tips.length ≤ 65536) &&
  valid (history p)

def stable (p : Path) :=
  p.points.all fun x => decide (some x.policy = p.points.head?.map Point.policy)

theorem noPolicyGap (ok : stable p = true) (one : x ∈ p.points) (two : y ∈ p.points) :
    x.policy = y.policy := by
  simp only [stable,List.all_eq_true,decide_eq_true_eq] at ok
  exact Option.some.inj ((ok _ one).trans (ok _ two).symm)

theorem allSame (ok : ∀ x ∈ p.points, ∀ y ∈ p.points, x.policy = y.policy) :
    stable p = true := by
  simp only [stable,List.all_eq_true,decide_eq_true_eq]
  intro x mem
  cases points : p.points with
  | nil => simp [points] at mem
  | cons y ys =>
    have entry : y ∈ p.points := by simp [points]
    simp [ok x mem y entry]

def bounds (p : Path) := bracket (history p)
def permit (p : Path) :=
  decide ((bounds p).1 + 1 = (bounds p).2) && stable p

theorem exact (p : Path) :
    permit p = true ↔ (bounds p).1+1 = (bounds p).2 ∧
      ∀ x ∈ p.points, ∀ y ∈ p.points, x.policy = y.policy := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨eq,h⟩ => ⟨eq,fun _ a _ b => noPolicyGap h a b⟩,
    fun ⟨eq,h⟩ => ⟨eq,allSame h⟩⟩

theorem adjacent (ok : ready p = true) (auto : permit p = true) :
    ∃ good bad, p.points[(bounds p).1]? = some good ∧
      p.points[(bounds p).1+1]? = some bad ∧ good.result = some true ∧
      bad.result = some false ∧ good.policy = bad.policy := by
  have iv := actual (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨adj,same⟩ := (exact p).mp auto
  have good : obs (history p) (bounds p).1 = some true := iv.good
  have bad : obs (history p) (bounds p).2 = some false := iv.bad
  rw [← adj] at bad
  simp only [obs,history,List.getElem?_map] at good bad
  cases left : p.points[(bounds p).1]? with
  | none => simp [left] at good
  | some l =>
    cases right : p.points[(bounds p).1+1]? with
    | none => simp [right] at bad
    | some r =>
      exact ⟨l,r,rfl,rfl,by simpa [left] using good,by simpa [right] using bad,
        same l (List.mem_of_getElem? left) r (List.mem_of_getElem? right)⟩

def candidates (p : Path) :=
  ((revs p).take ((bounds p).2+1)).drop ((bounds p).1+1)

theorem ambiguous (ok : ready p = true) (gap : (bounds p).1+1 ≠ (bounds p).2) :
    permit p = false ∧ 2 ≤ (candidates p).length ∧ (candidates p).length ≤ 65535 ∧
      ∃ i ∈ ProbeSchedule.plan (history p), obs (history p) i = none := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  have b := ProbeSchedule.inside ok.2
  change (bounds p).1 < (bounds p).2 ∧ (bounds p).2 < (history p).results.length at b
  simp only [history,List.length_map] at b
  refine ⟨by simp [permit,gap],?_,?_,ProbeSchedule.unknown ok.2 gap⟩ <;>
    simp only [candidates,revs,List.length_drop,List.length_take,List.length_map] <;> omega

theorem resolvable (ok : ready p = true) :
    ∃ x, p.points[(bounds p).2]? = some x := by
  have b := (ProbeSchedule.inside (Bool.and_eq_true_iff.mp ok).2).2
  simp only [history,List.length_map] at b
  exact ⟨_,List.getElem?_eq_getElem b⟩

#print axioms passing
#print axioms failing
#print axioms unresolved
#print axioms noPolicyGap
#print axioms allSame
#print axioms exact
#print axioms adjacent
#print axioms ambiguous
#print axioms resolvable

end Wvn.BisectClosure
