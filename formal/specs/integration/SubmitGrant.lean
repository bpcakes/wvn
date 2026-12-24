import ParentLane
import ChangePages
import PublicationState
import PublicationCut

/- PS-MUT-PUB-01. The request names a live UploadSession and the tag 10
   entry supplies CallerAuth. Both are checked at the journal clock. -/
namespace Wvn.SubmitGrant
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)
open DelegatedGrant (Grant)
open DelegationCut (Snapshot Request approve reads)
open SubmitClosure (History)
open BonsaiProjection (Change splice)
open TreeSplice (Leaves)

structure Header where
  repo : String
  edits : List Change
  base : Option Digest
  actor : String
  kind : Nat
  sponsor : String
  runtime : Option String
  thread : String
  origin : Nat
  created : Nat
  parents : List Digest
  change : String
  intent : Digest
  description : Option Digest
  anonymousFields : Bool

def Header.reconcile (h : Header) := decide (h.origin = 4)

def header (r : EvidenceClosure.Reader) : Data → Option Header
  | .array [_,.text repo,.text change,base,.array parents,delta,_,intent,_,.nat origin,description,
      .array [.text actor,.nat kind,.text sponsor,rt,model,.text thread,nonce,trace],.nat created] => do
    guard (SubmitClosure.salted r SignedRecords.saltedText (← SequenceWire.readDigest description))
    return ⟨repo,← ChangePages.read r delta,← SequenceWire.readDigest base,
      actor,kind,sponsor,← SequenceWire.readString rt,thread,origin,created,← parents.mapM Digest.read,change,
      ← Digest.read intent,← SequenceWire.readDigest description,
      [rt,model,nonce,trace].all LogSchemas.notPresent⟩
  | _ => none

structure Session where
  name : String
  owner : Nat
  born : Nat
  expires : Nat
  now : Nat
  keys : List String
  heads : List Digest

def current (s : Session) : Data → Bool
  | .array [_,.text session,.array [_,_,_,_,_,_,.array heads,_,_,_],_] =>
    decide (s.name = session ∧ heads.mapM Digest.read = some s.heads)
  | _ => false

def custody (s : Session) (writer clock : Nat) (req : ByteArray) (added : List CatalogFrame.Pack) :=
  PublicationCut.sessionOK s.owner writer s.born s.expires s.now clock &&
    (decode req).any (current s) && added.all (fun pack => decide (pack.key ∈ s.keys))

theorem reserved (h : custody s writer clock req added = true) :
    s.owner = writer ∧ PackLifecycle.live s.born s.expires s.now = true ∧
    PackLifecycle.live s.born s.expires clock = true ∧
    (∃ q, decode req = some q ∧ current s q = true) ∧ ∀ p ∈ added, p.key ∈ s.keys := by
  simp only [custody,PublicationCut.sessionOK,Bool.and_eq_true,decide_eq_true_eq,
    Option.any_eq_true,List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.2.2,h.1.1.1.1.2,h.1.1.1.2,h.1.2,h.2⟩

-- Attribution is independent of the inherited deltas. The publication
-- checks every link's lanes against the authenticated Trees below.
def action (h : Header) : Request :=
  ⟨h.actor,h.sponsor,h.kind,(if h.reconcile then 2 else 1),h.repo,[]⟩

def authorize (r : EvidenceClosure.Reader) (history : History) (s : Snapshot) (chain : List Grant) (heads : List Digest) (h : Header) (prior after : Leaves) :=
  ParentLane.all r history (ParentLane.consumed heads h.parents history.everLanded) prior after chain &&
  (approve s (action h) chain &&
  chain.getLast?.any fun g =>
    decide (g.runtime = h.runtime ∧ g.thread = h.thread) &&
      BonsaiProjection.valid ⟨[[]],[]⟩ prior after h.edits)

theorem actual (ok : authorize r history s chain heads h prior after = true) :
    approve s (action h) chain = true ∧
    ∃ g, chain.getLast? = some g ∧ g.actor = h.actor ∧ g.sponsor = h.sponsor ∧
      g.kind = h.kind ∧ g.runtime = h.runtime ∧ g.thread = h.thread ∧
      ∀ leaf, leaf ∈ after ↔ leaf ∈ splice prior h.edits := by
  simp only [authorize,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,yes,g,last,⟨rt,thread⟩,edits⟩ := ok
  obtain ⟨leaf,l,actor,_⟩ := (DelegationCut.inspect yes).1
  rw [last] at l
  cases l
  obtain ⟨sponsor,kind,_⟩ := DelegationCut.allLinks yes (List.mem_of_mem_getLast? last)
  exact ⟨yes,g,last,actor.symm,sponsor,kind,rt,thread,BonsaiProjection.exactPost edits⟩

theorem everyGrant (ok : authorize r history s chain heads h prior after = true)
    (link : g ∈ chain) :
    ∃ ps, (ParentLane.consumed heads h.parents history.everLanded).mapM (ParentLane.read history) = some ps ∧
      ParentLane.respects r g.lanes ps ⟨prior,after⟩ = true :=
  ParentLane.everyGrant (Bool.and_eq_true_iff.mp ok).1 link

theorem preserve (ok : authorize r history s chain heads h prior after = true)
    (link : g ∈ chain) (no : RepositoryAccess.write p g.lanes = false)
    (stable : ∀ ps, (ParentLane.consumed heads h.parents history.everLanded).mapM (ParentLane.read history) = some ps →
      ∀ x ∈ ps, ParentLane.modified p x = false) :
    prior.lookup p = after.lookup p := by
  obtain ⟨_,hit,proof⟩ := everyGrant ok link
  exact ParentLane.untouched proof no (stable _ hit)

theorem coframe (ok : authorize r history s chain heads h prior after = true)
    (link : g ∈ chain) :
    g.id ∉ s.revoked ∧ FrameIndependence.admit
      [⟨[],[.tokenChain g.id]⟩,⟨reads chain,writes⟩] = false := by
  exact ⟨fun revoked => Bool.false_ne_true
    ((DelegationCut.noRevoked link revoked).symm.trans (actual ok).1),
    DelegationCut.cannotRevoke link (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem actorCut (ok : authorize r history s chain heads h prior after = true)
    (link : g ∈ chain) :
    g.actor ∉ s.deniedActors ∧ FrameIndependence.admit
      [⟨[],[.principal g.actor]⟩,⟨reads chain,writes⟩] = false :=
  ⟨(DelegationCut.liveActors (actual ok).1 link).1,
   DelegationCut.cannotRevoke link (Or.inr (Or.inl rfl))⟩

#print axioms actorCut

#print axioms reserved
#print axioms actual
#print axioms everyGrant
#print axioms preserve
#print axioms coframe

end Wvn.SubmitGrant
