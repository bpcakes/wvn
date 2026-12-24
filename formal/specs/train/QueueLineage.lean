import QueueOrigin
import DependencyCut
import QueueKeys

/- PS-WIRE-LOG-05, PS-MUT-QUE-01 and PS-MUT-LAND-01. The historical
   set of landed Revisions survives retraction. Dependency eligibility
   uses the live index for the exact Repository and Branch. Spent group
   IDs remain in QueueCut.past even after the last live Revision leaves. -/
namespace Wvn.QueueLineage
open SequenceWire (Digest)
open QueueLanding (Past)
open QueueCohort (Position lookup)
open QueueProjection (Row)
open QueueCut (State)
open EntryMerkle (Item)
open ReleaseLineage (Member)
open WireCbor (Data)

def ever (past : List Past) (r : String) :=
  (past.filter fun x => x.repo == r).map Past.revision

def atBranch (ledger : DependencyCut.Ledger) (es : List Item) (r b : String) :=
  (es.map BundleScope.Entry.body).foldlM (DependencyCut.advance ledger (r,b)) ReleaseLineage.empty

def eligible (past : List Past) (r b c : String) (rows : List Member) :=
  past.any fun x => x.repo == r && x.branch == b && x.change == c &&
    rows.any fun m => decide (m.1 = x.revision)

def active (ledger : DependencyCut.Ledger) (es : List Item) (past : List Past) (r b c : String) :=
  (atBranch ledger es r b).any fun s => eligible past r b c s.live

-- This is a projection onto the two statuses relevant to admission.
-- A tag 11 Create on an existing Change leaves its status intact.
inductive Hold
  | free | repair | abandoned
  deriving DecidableEq

def classify (c : String) (old : Hold) : Data → Hold
  | .array [_,.nat 10,.array (.text change::_)] => if change == c then .free else old
  | .array [_,.nat 11,.array (.text change::.nat a::_)] =>
    if change != c then old else if a == 1 then .abandoned else if a == 2 then .free else old
  | .array [_,.nat 16,.array (.array [.nat 0,.array (_::_::.text change::_)]::_)] =>
    if change == c then .free else old
  | .array [_,.nat 16,.array (.array [.nat a,.array (_::.text change::_)]::_)] =>
    if change != c then old else if a == 2 then .repair else .free
  | .array [_,.nat 17,.array (_::.array (_::_::_::_::_::.array xs::_)::_)] =>
    if (xs.filterMap QueueKeys.item).contains c then .free else old
  | _ => old

def hold (es : List Item) (r c : String) :=
  es.foldl (fun h e => if e.scope = some r then classify c h e.body else h) Hold.free

def admit (ledger : DependencyCut.Ledger) (es : List Item) (s : State) (x : Row) :=
  x.parent.all fun c => active ledger es s.past x.repo x.branch c ||
    (decide (hold es x.repo c ≠ .abandoned) && (QueueCut.entry s x c).isSome)

def ordered (ledger : DependencyCut.Ledger) (es : List Item) (s : State) (p : Position) :=
  ((lookup s.live p).bind Row.parent).all fun c =>
    p.earlier.contains c || active ledger es s.past p.repo p.branch c

theorem member :
    eligible past r b c rows = true ↔ ∃ x ∈ past, x.repo = r ∧ x.branch = b ∧ x.change = c ∧
      ∃ m ∈ rows, m.1 = x.revision := by simp [eligible,and_assoc]

theorem advanced (prior : eligible past r b c s.live = true) :
    eligible past r b c (ReleaseLineage.publish s [] add).live = true := by
  obtain ⟨x,seen,repo,branch,change,m,live,eq⟩ := member.mp prior
  exact member.mpr ⟨_,seen,repo,branch,change,_,ReleaseLineage.advanced live _,eq⟩

theorem removed {past : List Past} {add : List Member} (drop : ReleaseLineage.removal s binding scopes = some gone)
    (all : ∀ x ∈ past, x.repo = r → x.branch = b → x.change = c →
      x.revision ∈ ReleaseLineage.interval s binding ∧
      ∀ m ∈ add, m.1 ≠ x.revision) :
    eligible past r b c (ReleaseLineage.publish s gone add).live = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  obtain ⟨x,seen,repo,branch,change,m,live,eq⟩ := member.mp valid
  have every := all x seen repo branch change
  exact ReleaseLineage.withdrawn drop (eq.symm ▸ every.1)
    (fun mem => every.2 m mem eq) live

theorem historical (ok : active ledger es past r b c = true) :
    ∃ d ∈ ever past r, ∃ s, atBranch ledger es r b = some s ∧
      ∃ m ∈ s.live, m.1 = d := by
  simp only [active,Option.any_eq_true] at ok
  obtain ⟨s,branch,openAt⟩ := ok
  obtain ⟨x,seen,repo,_,_,m,live,eq⟩ := member.mp openAt
  exact ⟨x.revision,List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,by simp [repo]⟩),
    s,branch,m,live,eq⟩

theorem immediate {x : Row} (dep : x.parent = some c) :
    admit ledger es s x = true ↔ active ledger es s.past x.repo x.branch c = true ∨
    (hold es x.repo c ≠ .abandoned ∧ (QueueCut.entry s x c).isSome) := by
  simp [admit,dep]

theorem abandonedFollowup {x : Row} (dep : x.parent = some c) (holdNow : hold es x.repo c = .abandoned) :
    admit ledger es s x = active ledger es s.past x.repo x.branch c := by
  simp [admit,dep,holdNow]

theorem inWindow (ok : ordered ledger es s p = true)
    (queued : lookup s.live p = some x) (dep : x.parent = some c) :
    c ∈ p.earlier ∨ active ledger es s.past p.repo p.branch c = true := by
  simpa [ordered,queued,dep] using ok

theorem spentForever {s : State} {bs : List QueueCut.Block} (seen : row ∈ s.past) (spent : row.spent = some g) :
    g ∈ QueueCut.spent (bs.foldl QueueCut.apply s) := by
  have old : g ∈ QueueCut.spent s := List.mem_filterMap.mpr ⟨_,seen,spent⟩
  clear seen spent
  induction bs generalizing s with
  | nil => exact old
  | cons _ _ ih => exact ih (QueueCut.persistent old)

#print axioms member
#print axioms advanced
#print axioms removed
#print axioms historical
#print axioms immediate
#print axioms abandonedFollowup
#print axioms inWindow
#print axioms spentForever

end Wvn.QueueLineage
