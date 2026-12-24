import EvictionProof
import QueuePermit
import BranchProtection

/- PS-PROJ-06/08. Replay the history-dependent guards at the same
   immutable cut as the packet. Captured links refer to verified kind 6
   publications. The candidate Tree and Check policies have their own
   validation in EnqueuePolicy and QualifiedLanding. -/
namespace Wvn.TrainReplay
open WireCbor (Data)
open SequenceWire (Digest)
open QueuePermit (site permit denied mayEnter)
open QueueProjection (Row)
open QueueCut (Block State)
open QueueStop (action)
open EntryMerkle (Item Hash)

structure Tape where
  items : List Item := []
  headers : List QueueOrigin.Record := []
  ledger : DependencyCut.Ledger := []

def autonomous (es : List Item) (x : Row) :=
  es.any fun e => decide (action (site x) e = .enter true)

def enabled (h : Hash) (fetch : QueuePacket.Fetch) (branches : BranchProtection.Roster)
    (x : Row) : Bool := Id.run do
  let some d := branches.tips.reverse.lookup (x.repo,x.branch) | return false
  let some raw := fetch d 13 | return false
  if MemberInput.identify h d.alg 13 raw ≠ some d then return false
  let some cfg := PolicyConfiguration.read raw | return false
  return QueuePermit.enabled cfg x.branch

def grant (t : Tape) (s : State) (book : AuthorityPrefix.Book) (index : SlotAuthority.Index)
    (enable : Row → Bool) (es : List Item) (b : Block) :=
  (b.fresh.all fun x =>
    let auto := autonomous es x
    mayEnter t.ledger t.items s t.headers x auto (auto && enable x)) &&
  (b.landed.all fun p => permit book index.admissions s.live p &&
    QueueLineage.ordered t.ledger t.items s p)

def advance (ordinal : Nat) (os : DependencyCut.Openings) (h : Hash) (fetch : QueuePacket.Fetch) (t : Tape) (s : State)
    (book : AuthorityPrefix.Book) (index : SlotAuthority.Index) (branches : BranchProtection.Roster)
    (es : List Item) (b : Block) : Option Tape := do
  guard (grant t s book index (enabled h fetch branches) es b)
  guard (es.all fun e => EvictionProof.allow ordinal os (t.items.map BundleScope.Entry.body) s.live e.body)
  let new ← es.mapM fun e => QueueOrigin.capture h fetch e.body
  let cuts ← es.mapM fun e => DependencyCut.capture ordinal os (t.items.map BundleScope.Entry.body) e.body
  return ⟨t.items ++ es,t.headers ++ new.flatten,t.ledger ++ cuts.flatten⟩

theorem frozen (ok : advance ordinal os h fetch t s book index branches es b = some out) :
    grant t s book index (enabled h fetch branches) es b = true ∧ out.items = t.items ++ es ∧
    ∃ new cuts, es.mapM (fun e => QueueOrigin.capture h fetch e.body) = some new ∧
      out.headers = t.headers ++ new.flatten ∧
      es.mapM (fun e => DependencyCut.capture ordinal os (t.items.map BundleScope.Entry.body)
        e.body) = some cuts ∧ out.ledger = t.ledger ++ cuts.flatten := by
  simp [advance,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨valid,_,new,rows,cuts,verified,rfl⟩ := ok
  exact ⟨valid,rfl,new,cuts,rows,rfl,verified,rfl⟩

theorem conflicts (ok : advance ordinal os h fetch t s book index branches es b = some out)
    (present : e ∈ es) :
    EvictionProof.allow ordinal os (t.items.map BundleScope.Entry.body) s.live e.body = true := by
  simp [advance,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.1 e present

theorem admission (ok : grant t s book index enable es b = true)
    (present : x ∈ b.fresh) (automatic : autonomous es x = true) :
    enable x = true ∧ (QueuePermit.stopped t.items x).blocked = false ∧
      (QueuePermit.stopped t.items x).constrained = false ∧
      QueueLineage.hold t.items x.repo x.change ≠ .repair ∧
      QueueOrigin.bases (QueueOrigin.links t.headers x.repo x.change)
        (QueueLineage.ever s.past x.repo) x.expected = true := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 x present
  simp only [automatic,Bool.true_and] at yes
  exact QueuePermit.mandatory yes

-- If the Writer can enqueue after a constrained caller admission, the
-- disclosed history must contain an explicit release at that exact site.
theorem requiresRelease (ok : grant t s book index enable es b = true)
    (present : x ∈ b.fresh) (automatic : autonomous es x = true)
    (prior : t.items = pre ++ e :: tail)
    (tagged : action (site x) e = .constrain) :
    ∃ a ∈ tail, action (site x) a = .enter false ∨ action (site x) a = .land := by
  apply Classical.byContradiction
  intro missing
  have keep : ∀ a ∈ tail, QueueStop.releasesConstraint (action (site x) a) = false :=
    fun a mem => Bool.eq_false_iff.mpr fun h =>
      missing ⟨a,mem,QueueStop.releaseExactly.mp h⟩
  have stop := (admission ok present automatic).2.2.1
  unfold QueuePermit.stopped at stop
  rw [prior,QueueStop.history tagged keep] at stop
  contradiction

theorem landing (ok : grant t s book index enable es b = true)
    (present : p ∈ b.landed) (automatic : p.automatic = true) :
    QueueLineage.ordered t.ledger t.items s p = true ∧
    (∃ x, QueueCohort.lookup s.live p = some x ∧ x.expected = p.revision) ∧
    ∃ a, index.admissions.find? (QueueKeys.atSite p.repo p.branch p.change) = some a ∧
      (∀ k ∈ a.credentials, k ∉ denied book) ∧
      ∀ who ∈ a.sponsor, QueuePermit.manages book a.repo who = true := by
  have yes := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p present)
  exact ⟨yes.2, QueuePermit.checked yes.1 automatic⟩

theorem projection (ok : advance ordinal os h f t s book index branches es b = some out) :
    QueueStop.observe k (QueueStop.observe k {} t.items)
      (es.filter (BundleScope.visible (some k.repo))) =
    QueueStop.observe k {} out.items := by
  rw [(frozen ok).2.1,QueueStop.resume]

#print axioms frozen
#print axioms conflicts
#print axioms admission
#print axioms requiresRelease
#print axioms landing
#print axioms projection

end Wvn.TrainReplay
