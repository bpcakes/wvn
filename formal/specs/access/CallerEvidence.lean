import DelegationCut
import EntityRing

/- PS-WIRE-TOK-01, PS-MUT-00. A request digest alone loses the chain.
   Tag 10 now carries CallerAuth separately. This mutation projects it
   away to check necessity of the read set. -/
namespace Wvn.CallerEvidence
open FrameIndependence
open DelegationCut
open DelegatedGrant (Grant)
open SequenceWire (Digest)
open WireCbor (Data)

def token (i : UInt8) := List.replicate 16 i

def issuer : Digest := ⟨1,⟨Array.replicate 32 9⟩⟩

def grant (i : UInt8) : Grant :=
  ⟨token i,[],issuer,none,"dev",0,"dev",none,"thread",[issuer],2,⟨[[]],[]⟩,0,100⟩

def call : Request := ⟨"dev","dev",0,1,"acme",[["a"]]⟩
def before : Snapshot := ⟨1,[issuer],[("dev",0)],[],[],[("acme",⟨Array.replicate 32 0⟩,1)],(fun _ _ => some issuer.bytes),[("dev",0,"dev")],[]⟩
def after : Snapshot := {before with revoked := [token 1]}

def publish (i : UInt8) : Access :=
  ⟨reads [grant i],[.idem (some "acme") "dev" "same",.repoChange "acme" "c"]⟩

def conflict (i : UInt8) :=
  admit [⟨[],[.tokenChain (token 1)]⟩,publish i]

theorem sameActor :
    approve before call [grant 1] = true ∧ approve before call [grant 2] = true ∧
    approve after call [grant 1] = false ∧ approve after call [grant 2] = true := by decide

theorem differentFootprints :
    conflict 1 = false ∧ conflict 2 = true := by decide

-- Fields are the entire pre-frame view, the SubmitReq bytes, the full
-- publication with CallerAuth removed, and the other slot.
theorem cannotRecover {Fields : Type} (fields : Fields) (recover : Fields → Bool) :
    ¬ (∀ i, approve before call [grant i] = true → recover fields = conflict i) := by
  intro both
  have eq := (both 1 sameActor.1).symm.trans (both 2 sameActor.2.1)
  rw [differentFootprints.1,differentFootprints.2] at eq
  contradiction

-- Resolve the owner slot for an enrolled TokenIssuer. The protocol
-- also permits an embedded, unenrolled parent holder. An optional
-- lookup is the explicit candidate completion for this second case.
abbrev Registry := Digest → Option String

def actorReads (actor : String) : List Key :=
  [.principal actor,.keyOwner 0 actor]

def direct (actor : String) (key : Digest) :=
  actorReads actor ++ [.globalKey (CheckedFrame.key key)]

def localReads (g : Grant) : List Key :=
  .principal g.actor :: .globalId g.actor :: .globalKey (CheckedFrame.key g.issuer) :: .tokenChain g.id ::
    g.ancestors.map Key.tokenChain ++
    g.holder.toList.map (fun kid => .globalKey (CheckedFrame.key kid))

def ownerReads (resolve : Registry) (g : Grant) :=
  (resolve g.issuer).toList.map (Key.keyOwner 1)

def access (resolve : Registry) (chain : List Grant) :=
  chain.flatMap fun g => actorReads g.sponsor ++ localReads g ++ ownerReads resolve g

theorem included {chain : List Grant} (link : g ∈ chain)
    (key : k ∈ actorReads g.sponsor ∨ k ∈ localReads g ∨ k ∈ ownerReads resolve g) :
    k ∈ access resolve chain :=
  List.mem_flatMap.mpr ⟨_,link,by simpa only [List.mem_append,or_assoc] using key⟩

theorem revoker (h : g ∈ chain) (useKey : k ∈ localReads g ∨ k ∈ ownerReads resolve g) :
    admit [⟨[],[k]⟩,⟨access resolve chain,writes⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact pairConflict (k := k) ok (by simp) (Or.inl (included h (Or.inr useKey)))

theorem enrollment (h : g ∈ chain) :
    admit [⟨[],[.principal g.actor]⟩,⟨access resolve chain,writes⟩] = false :=
  revoker h (.inl (by simp [localReads]))

theorem actorReservation (h : g ∈ chain) :
    admit [⟨[],[.globalId g.actor]⟩,⟨access resolve chain,writes⟩] = false :=
  revoker h (.inl (by simp [localReads]))

theorem issuerRevocation (h : g ∈ chain) (owner : resolve g.issuer = some who) :
    admit [⟨[],[.keyOwner 1 who]⟩,⟨access resolve chain,writes⟩] = false :=
  revoker h (Or.inr (by simp [ownerReads,owner]))

theorem holderRevocation (h : g ∈ chain) (held : g.holder = some kid) :
    admit [⟨[],[.globalKey (CheckedFrame.key kid)]⟩,⟨access resolve chain,writes⟩] = false :=
  revoker h (Or.inl (by simp [localReads,held]))

theorem ancestorRevocation (h : g ∈ chain) (anc : a ∈ g.ancestors) :
    admit [⟨[],[.tokenChain a]⟩,⟨access resolve chain,writes⟩] = false :=
  revoker h (Or.inl (by simp [localReads,anc]))

theorem holderOnly (h : resolve g.issuer = none) :
    ownerReads resolve g = [] ∧ .globalKey (CheckedFrame.key g.issuer) ∈ localReads g := by
  simp [localReads,ownerReads,h]

-- A co-frame discriminator for an issuer-entity denial. Writing
-- KeyOwner(1, name) need not write any particular GlobalKey.
def pair (keys : List Key) :=
  admit [⟨[],[.keyOwner 1 "issuer"]⟩,
         ⟨keys,[.repoSeq "acme" "next",.idem (some "acme") "dev" "same"]⟩]

theorem ownerOmission :
    pair (actorReads "dev" ++ localReads (grant 1)) = true ∧
    pair (access (fun _ => some "issuer") [grant 1]) = false := by decide

theorem runnerGrant (r n : String) :
    admit [⟨[],[.runnerRepo r n]⟩,⟨[.runnerRepo r n],writes⟩] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact pairConflict (k := .runnerRepo r n) ok (by simp) (Or.inl List.mem_cons_self)

#print axioms sameActor
#print axioms differentFootprints
#print axioms cannotRecover
#print axioms included
#print axioms revoker
#print axioms enrollment
#print axioms actorReservation
#print axioms issuerRevocation
#print axioms holderRevocation
#print axioms ancestorRevocation
#print axioms holderOnly
#print axioms ownerOmission
#print axioms runnerGrant

end Wvn.CallerEvidence
