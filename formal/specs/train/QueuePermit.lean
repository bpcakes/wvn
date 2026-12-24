import QueueLineage
import AuthorityPrefix
import EnqueuePolicy

/- PS-WIRE-TOK-01, PS-MUT-QUE-01, PS-MUT-LAND-01. The sponsor and
   delegation chain are captured at Enqueue. Check permanent denials
   at the later landing cut, including after writer publications. -/
namespace Wvn.QueuePermit
open WireCbor (Data)
open SequenceWire (Digest)
open SlotAuthority (Admission Index)
open FrameIndependence (Key)
open AuthorityPrefix (Book join)
open QueueProjection (Row)
open QueueStop (Site)
open QueueCohort (Position)
open EntryMerkle (Item)

def subject (p : EntityRing.Owner) : Key :=
  if p.kind = 0 then .principal p.name else .keyOwner p.kind p.name

def denied (b : Book) :=
  b.denied.map subject ++ b.retired.map (fun d => Key.globalKey (CheckedFrame.key d)) ++
    b.tokens.map (fun id => Key.tokenChain id.data.toList)

def manages (book : Book) (repo sponsor : String) : Bool :=
  book.role none sponsor 0 || (RoleMatrix.required 16).any (book.role (some repo) sponsor)

def current (book : Book) (a : Admission) :=
  (a.credentials.all fun k => decide (k ∉ denied book)) &&
    a.sponsor.all (manages book a.repo)

def permit (book : Book) (index : List Admission)
    (q : List Row) (p : Position) :=
  QueueLanding.permission q p &&
    (!p.automatic || (index.find? (QueueKeys.atSite p.repo p.branch p.change)).any
      (current book))

def site (x : Row) : Site := ⟨x.repo,x.branch,x.change⟩

def stopped (es : List Item) (x : Row) := QueueStop.observe (site x) {} es

def mayEnter (ledger : DependencyCut.Ledger) (prior : List Item) (s : QueueCut.State) (xs : List QueueOrigin.Record)
    (x : Row) (auto enable : Bool) :=
  let kind := QueueLineage.hold prior x.repo x.change
  let done := QueueLineage.ever s.past x.repo
  decide (x.expected ∉ done ∧ kind ≠ .abandoned) && QueueLineage.admit ledger prior s x &&
    (!auto || QueueOrigin.solo x (stopped prior x) enable (if kind = .repair then 6 else 0)
      (QueueOrigin.links xs x.repo x.change) done)

def enabled (c : PolicyConfiguration.Config) (br : String) : Bool :=
  match FirstLanding.resolved c br with
  | some (.array (.flag auto::_)) => auto
  | _ => false

def configured (ledger : DependencyCut.Ledger) (prior : List Item) (s : QueueCut.State) (xs : List QueueOrigin.Record)
    (x : Row) (auto : Bool) (a c : PolicyConfiguration.Config) :=
  EnqueuePolicy.both a c x.branch && mayEnter ledger prior s xs x auto (enabled a x.branch)

theorem monotone (h : k ∈ denied b) : k ∈ denied (join delta b) := by
  simp [denied,join] at h ⊢
  rcases h with left|middle|right
  · exact .inr (.inl left)
  · exact .inr (.inr (.inr (.inl middle)))
  · exact .inr (.inr (.inr (.inr (.inr right))))

theorem checked (ok : permit book index q p = true) (aut : p.automatic = true) :
    (∃ x, QueueCohort.lookup q p = some x ∧ x.expected = p.revision) ∧
    ∃ a, index.find? (QueueKeys.atSite p.repo p.branch p.change) = some a ∧
      (∀ k ∈ a.credentials, k ∉ denied book) ∧
      ∀ p ∈ a.sponsor, manages book a.repo p = true := by
  refine ⟨QueueLanding.active (Bool.and_eq_true_iff.mp ok).1 aut,?_⟩
  simpa [aut,Option.any_eq_true,current,Option.all_eq_true] using (Bool.and_eq_true_iff.mp ok).2

theorem roleAtLanding (ok : permit book index q p = true)
    (aut : p.automatic = true)
    (row : index.find? (QueueKeys.atSite p.repo p.branch p.change) = some a)
    (signed : a.sponsor = some who) :
    book.role none who 0 = true ∨
    ∃ k ∈ [0,1,2], book.role (some p.repo) who k = true := by
  obtain ⟨_,chosen,_,active⟩ := (checked ok aut).2
  cases Option.some.inj (chosen.symm.trans row)
  have here : a.repo = p.repo := by
    have hit := List.find?_some row
    simp [QueueKeys.atSite] at hit
    exact hit.1.1
  simpa only [manages,here,RoleMatrix.required,Bool.or_eq_true,List.any_eq_true]
    using active who signed

theorem demoted {book : Book} {index : List Admission} {p : Position}
    (aut : p.automatic = true)
    (row : index.find? (QueueKeys.atSite p.repo p.branch p.change) = some a)
    (signed : a.sponsor = some who) (globalOff : book.role none who 0 = false)
    (localOff : ∀ k ∈ [0,1,2], book.role (some p.repo) who k = false) :
    permit book index q p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases roleAtLanding ok aut row signed with g|⟨k,m,hit⟩
  · simp [globalOff] at g
  · simp [localOff k m] at hit

theorem cut {index : List Admission} {p : Position} (found : index.find? (QueueKeys.atSite p.repo p.branch p.change) = some a)
    (auto : p.automatic = true) (enrollment : k ∈ a.credentials) (revoked : k ∈ denied book) :
    permit (join delta book) index q p = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,grant,fresh,_⟩ := (checked ok auto).2
  cases Option.some.inj (grant.symm.trans found)
  exact fresh k enrollment (monotone revoked)

theorem caller {p : Position} (manual : p.automatic = false) : permit book index q p = true := by
  simp [permit,QueueLanding.permission,manual]

theorem mandatory (ok : mayEnter ledger es s xs x true enabledAtCut = true) :
    enabledAtCut = true ∧ (stopped es x).blocked = false ∧ (stopped es x).constrained = false ∧
    QueueLineage.hold es x.repo x.change ≠ .repair ∧
    QueueOrigin.bases (QueueOrigin.links xs x.repo x.change)
      (QueueLineage.ever s.past x.repo) x.expected = true := by
  have solo := (Bool.and_eq_true_iff.mp ok).2
  simp only [Bool.not_true,Bool.false_or] at solo
  obtain ⟨enabledAt,_,_,ordinary,constrained,repair,bases⟩ := QueueOrigin.necessary solo
  exact ⟨enabledAt,ordinary,constrained,by simpa using repair,bases⟩

theorem dual (ok : configured ledger es s xs x auto a c = true) :
    EnqueuePolicy.names a x.branch = true ∧ EnqueuePolicy.names c x.branch = true := by
  simpa [EnqueuePolicy.both] using (Bool.and_eq_true_iff.mp ok).1

theorem blocked (h : (stopped es x).blocked = true) :
    mayEnter ledger es s xs x true flag = false := by
  exact Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true
    ((mandatory ok).2.1.symm.trans h)

theorem constrained (h : (stopped es x).constrained = true) :
    mayEnter ledger es s xs x true flag = false := by
  exact Bool.eq_false_iff.mpr fun ok => Bool.false_ne_true
    ((mandatory ok).2.2.1.symm.trans h)

#print axioms constrained
#print axioms monotone
#print axioms checked
#print axioms roleAtLanding
#print axioms demoted
#print axioms cut
#print axioms caller
#print axioms mandatory
#print axioms dual
#print axioms blocked

end Wvn.QueuePermit
