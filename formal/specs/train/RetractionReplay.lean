import QueueLineage

/- PS-WIRE-LOG-05, PS-PROJ-02/06. A later erasure may relax a byte
   comparison in an already admitted inverse. It cannot change Tree
   equality. The canonical ledger uses the same priority
   as DependencyCut.capture at admission and after recovery. -/
namespace Wvn.RetractionReplay
open EvidenceClosure (Reader)
open RevertEvidence (observe Cut)
open RevertPoint (file correct inverse classify)
open RevertShape (valid priority Result)
open SequenceWire (Digest)
open TreeSplice (Leaves)
open WireCbor (Data)

-- Every previously examined file still has its original bytes or
-- an authenticated reason to skip. None (failed observation) is
-- different from some none (proved later erasure).
def Preserves (r : Reader) (c : Cut) (q : Reader) (d : Cut) : Prop :=
  ∀ v x, observe c r v = some x → observe d q v = some x ∨ observe d q v = some none

theorem justified (same : Preserves r c q d) (old : observe c r v = some (some x))
    (different : observe d q v ≠ some (some x)) :
    ∃ k ∈ q.removed, ∃ i, (k,i) ∈ d.erasures ∧ d.ordinal < i := by
  obtain ⟨k,removed,⟨i,hit⟩,later⟩ :=
    RevertEvidence.missing ((same v _ old).resolve_left different)
  exact ⟨k,removed,i,hit,later i hit⟩

theorem sameFile (same : Preserves r c q d) (ok : file r c b a t p = true) :
    file q d b a t p = true := by
  simp only [file,Option.any_eq_true] at ok
  obtain ⟨v,x,w,y,u,z,o,j,merge⟩ := ok
  rcases same b _ x with h1|h1 <;> rcases same a _ y with h2|h2 <;>
    rcases same t _ z with h3|h3 <;> rcases same p _ j with h4|h4 <;>
    simp [file,h1,h2,h3,h4,RevertEvidence.compare]
  exact merge

theorem samePath (same : Preserves r c q d) (ok : correct r c b a t p = true) :
    correct q d b a t p = true := by
  by_cases first : ResidualFiles.same a b = true
  · simpa [correct,first] using ok
  by_cases second : (ResidualFiles.same t b || ResidualFiles.same t a) = true
  · simpa [correct,first,second] using ok
  simp [correct,first,second] at ok ⊢
  exact ⟨ok.1,sameFile same ok.2⟩

theorem sameInverse (same : Preserves r c q d) (ok : inverse r c a b t p = true) :
    inverse q d a b t p = true := by
  have pair := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨pair.1,List.all_eq_true.mpr fun k m =>
    samePath same (List.all_eq_true.mp pair.2 k m)⟩

theorem accepted : valid (priority v) = valid v := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem cut : RevertShape.drop (priority v) span = RevertShape.drop v span := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem unique (hx : valid x = true) (hy : valid y = true)
    (rollback : x.rollback = y.rollback) (forward : x.forward = y.forward) :
    priority x = priority y := by
  cases x with
  | mk a b c =>
    cases y with
    | mk d e f =>
      change a = d at rollback
      change c = f at forward
      subst d f
      cases a <;> cases b <;> cases c <;> cases e <;> simp_all [priority,valid]

structure Decision where
  entry : List UInt8
  before : Leaves
  candidate : Leaves
  span : List Leaves
  distinct : Bool

structure Inputs where
  reader : Reader
  time : Cut

def test (x : Decision) (i : Inputs) :=
  classify i.reader i.time x.before x.candidate x.span x.distinct

theorem invariant (x : Decision) (i j : Inputs) :
    (test x i).rollback = (test x j).rollback ∧ (test x i).forward = (test x j).forward := by
  unfold test classify
  split <;> exact ⟨rfl,rfl⟩

theorem replay {i j : Inputs} (same : Preserves i.reader i.time j.reader j.time)
    (ok : valid (test x i) = true) :
    valid (test x j) = true ∧ priority (test x i) = priority (test x j) := by
  obtain ⟨before,tip⟩ := invariant x i j
  have admissible : valid (test x j) = true := by
    refine RevertShape.retainsAdmission ok before tip ?_
    unfold test classify
    split
    · exact sameInverse same
    · exact id
  exact ⟨admissible,unique ok admissible before tip⟩

def ledger (source : Decision → Inputs) (ds : List Decision) : DependencyCut.Ledger :=
  ds.map fun x => (x.entry, priority (test x (source x)))

theorem everyPrefix {online cold : Decision → Inputs} {ds : List Decision}
    (slots : ∀ x ∈ ds, valid (test x (online x)) = true)
    (same : ∀ x ∈ ds, Preserves (online x).reader (online x).time (cold x).reader (cold x).time)
    (n : Nat) : ledger online (ds.take n) = ledger cold (ds.take n) := by
  apply List.map_congr_left
  intro x mem
  have original := List.mem_of_mem_take mem
  rw [(replay (same x original) (slots x original)).2]

theorem queue {online cold : Decision → Inputs} {ds : List Decision}
    (slots : ∀ x ∈ ds, valid (test x (online x)) = true)
    (same : ∀ x ∈ ds, Preserves (online x).reader (online x).time (cold x).reader (cold x).time)
    (n : Nat) :
    QueueLineage.admit (ledger online (ds.take n)) es s row =
      QueueLineage.admit (ledger cold (ds.take n)) es s row ∧
    QueueLineage.ordered (ledger online (ds.take n)) es s pos =
      QueueLineage.ordered (ledger cold (ds.take n)) es s pos := by
  rw [everyPrefix slots same]
  exact ⟨rfl,rfl⟩

-- Every earlier landing of this Change is in the retracted suffix.
-- No subsequent item in the atomic window reinstates it. The result
-- holds for both values of the inverse flag, including after erasure.
theorem removed {s : ReleaseLineage.State}
    {past : List QueueLanding.Past} {form : Result} {add : List ReleaseLineage.Member}
    (full : form.rollback = true) (edits : form.forward = false)
    (coverage : ∀ x ∈ past, x.repo = r → x.branch = b → x.change = k →
      x.revision ∈ span)
    (fresh : ∀ a ∈ add, a.1 ∉ span) :
    QueueLineage.eligible past r b k
      (ReleaseLineage.publish s (RevertShape.drop form span) add).live = false := by
  rw [RevertShape.entire full edits]
  apply Bool.eq_false_iff.mpr
  intro active
  obtain ⟨x,hit,repo,br,ch,a,there,h⟩ := QueueLineage.member.mp active
  have inside : a.1 ∈ span := by rw [h]; exact coverage x hit repo br ch
  rcases ReleaseLineage.eligibility.mp there with old|new
  · exact old.2 inside
  · exact fresh a new inside

#print axioms justified
#print axioms sameFile
#print axioms samePath
#print axioms sameInverse
#print axioms accepted
#print axioms cut
#print axioms unique
#print axioms invariant
#print axioms replay
#print axioms everyPrefix
#print axioms queue
#print axioms removed

end Wvn.RetractionReplay
