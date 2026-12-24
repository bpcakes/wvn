import Authority
import Publication
/- §8. Keep the read and mutation projections separate. Paths have been
   normalized and a request's actual logical before/after namespace is
   supplied, including removals and both endpoints of moves. -/
namespace Wvn.Capabilities
open Authority

inductive Agent where
  | codex | claude | agy
  deriving DecidableEq

structure Provenance where
  actor : Nat
  sponsor : Nat
  agent : Option Agent
  model : Option Nat
  thread : Nat
  leadThread : Nat
  taskUid : Option Nat
  deriving DecidableEq

inductive PrincipalKind where
  | Human | Fleet
  deriving DecidableEq

-- The live registry is the journal projection at the decision instant.
abbrev Registry := Nat → Option PrincipalKind

def Attributed (roots : Registry) (p : Provenance) :=
  ∃ k, roots p.sponsor = some k ∧
    (p.agent = none → k = .Human ∧ p.actor = p.sponsor)

structure Capability where
  read : Grant
  write : Grant
  sameActor : read.actor = write.actor
  sameRepo : read.repo = write.repo
  sameSponsor : read.sponsor = write.sponsor

structure Session where
  claim : Provenance
  registry : Nat → Registry
  token : Capability
  root : Capability
  actor : claim.actor = token.read.actor
  sponsor : claim.sponsor = token.read.sponsor
  readFrom : Delegated root.read token.read
  writeFrom : Delegated root.write token.write

variable {V : Type} {s : Session} {when op : Nat} {p : Place} {before after : DB V}

def mayRead (s : Session) (when op : Nat) (p : Place) :=
  May s.token.read when s.claim.actor op p ∧ Attributed (s.registry when) s.claim

def mayWrite (s : Session) (when op : Nat) (p : Place) :=
  May s.token.write when s.claim.actor op p ∧ Attributed (s.registry when) s.claim

theorem ancestorRead (read : mayRead s when op p) :
    s.claim.sponsor = s.root.read.sponsor ∧ May s.root.read when s.root.read.actor op p := by
  unfold mayRead at read
  rw [s.actor] at read
  have inherited := attenuated s.readFrom read.1
  exact ⟨s.sponsor.trans inherited.1,inherited.2⟩

theorem ancestorWrite (write : mayWrite s when op p) :
    s.claim.sponsor = s.root.write.sponsor ∧ May s.root.write when s.root.write.actor op p := by
  unfold mayWrite at write
  rw [s.actor,s.token.sameActor] at write
  have inherited := attenuated s.writeFrom write.1
  exact ⟨s.sponsor.trans (s.token.sameSponsor.trans inherited.1),inherited.2⟩

structure Mutation (s : Session) (now verb : Nat) (before after : DB V)
    (q : Publication.Request) (record : Provenance) : Prop where
  actor : q.key.actor = s.claim.actor
  repo : q.key.repo = s.token.write.repo
  provenance : record = s.claim
  enrolled : Attributed (s.registry now) record
  footprint : ∀ p, before p ≠ after p → mayWrite s now verb p

variable {q : Publication.Request} {record : Provenance}

theorem changed (ok : Mutation s when op before after q record) (diff : before p ≠ after p) :
    q.key.actor = record.actor ∧ p.repo = q.key.repo ∧
    record.sponsor = s.root.write.sponsor ∧ May s.root.write when s.root.write.actor op p := by
  have atPath := ok.footprint p diff
  rw [ok.provenance]
  exact ⟨ok.actor,atPath.1.2.2.2.1.trans ok.repo.symm,ancestorWrite atPath⟩

theorem endpoints (ok : Mutation s when op before after q record)
    (src dst : Place) (removed : before src ≠ after src) (created : before dst ≠ after dst) :
    mayWrite s when op src ∧ mayWrite s when op dst :=
  ⟨ok.footprint _ removed,ok.footprint _ created⟩

theorem notByName (absent : ∀ p, mayRead s when op p → before p ≠ some b) :
    ¬reusable before (mayRead s when op) b := by
  rintro ⟨p,present⟩
  by_cases allowed : mayRead s when op p
  · exact absent p allowed (by simpa [view,allowed] using present)
  · simp [view,allowed] at present

theorem invisibility (same : ∀ p, mayRead s when op p → before p = after p) (b : V) :
    reusable before (mayRead s when op) b ↔ reusable after (mayRead s when op) b :=
  (indistinguishable same).2 b

-- One grant may authorize reading file 1 and updating file 2. A union
-- of both allow lists would accidentally grant both unwanted rights.
theorem distinct :
    ∃ (s : Session) (a b : Place), mayRead s 0 1 a ∧ ¬mayWrite s 0 1 a ∧
      mayWrite s 0 1 b ∧ ¬mayRead s 0 1 b := by
  let scope := fun (x : Nat) => Grant.mk 1 1 1 1 (fun _ => True) (· = x)
    (fun _ => False) (fun _ => True)
  let cap := Capability.mk (scope 1) (scope 2) rfl rfl rfl
  let user := Provenance.mk 1 1 none none 4 4 none
  let live := Session.mk user (fun _ _ => some .Human) cap cap rfl rfl .self .self
  refine ⟨live,⟨1,1⟩,⟨1,2⟩,?_⟩
  simp [mayRead,mayWrite,May,EffectivePath,Attributed,live,user,cap,scope]

-- A projected submit carries an explicit footprint even for a move
-- that preserves file bytes or replaces an existing subtree.
structure Projected (s : Session) (now read write : Nat) (touched : Place → Prop)
    (before after : DB V) : Prop where
  covers : ∀ p, before p ≠ after p → touched p
  visible : ∀ p, touched p → mayRead s now read p ∧ mayWrite s now write p

theorem hiddenUnchanged {read write : Nat} {touched : Place → Prop}
    (ok : Projected s when read write touched before after)
    (hidden : ¬mayRead s when read p) : before p = after p :=
  Classical.byContradiction fun diff => hidden (ok.visible p (ok.covers p diff)).1

theorem sponsorRevoked (revoked : s.registry when s.claim.sponsor = none) :
    ¬mayRead s when op p ∧ ¬mayWrite s when op p := by
  have denied : ¬Attributed (s.registry when) s.claim := by
    rintro ⟨_,h,_⟩
    rw [revoked] at h
    contradiction
  exact ⟨fun h => denied h.2,fun h => denied h.2⟩

#print axioms hiddenUnchanged
#print axioms sponsorRevoked
#print axioms ancestorRead
#print axioms ancestorWrite
#print axioms changed
#print axioms endpoints
#print axioms notByName
#print axioms invisibility
#print axioms distinct
end Wvn.Capabilities
