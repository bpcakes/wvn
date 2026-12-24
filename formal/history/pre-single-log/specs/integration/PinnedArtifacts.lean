import Dictionary
import Release
/- §§3.1, 6.2–6.4 and 9.1. Specialize cut coverage to verified
   CatalogedPackMeta and actual Pack directory membership. A location
   is an immutable Repository / physical incarnation identity. -/
namespace Wvn.PinnedArtifacts
open JournalProjection CutCoverage PackCatalog

structure CatalogedPackMeta where
  key : PhysicalKey.Key
  length : Nat

structure Catalog where
  metadata : Pack → CatalogedPackMeta
  authenticated : Pack → Prop
  bytes : Objects
  digest : Digest
  available : Pack → Prop
  deleting : Pack → Prop
  codec : PhysicalKey.Key → Nat → Dictionary.Encoding
  dependencies : Nat → Nat → Nat → Prop
  complete : Dictionary.Complete codec dependencies digest bytes

def usable (c : Catalog) (p : Pack) :=
  let loc := c.metadata p
  loc.key.repo = p.1 ∧ c.authenticated p ∧ c.available p ∧ ¬ c.deleting p ∧
    loc.length = (c.bytes loc.key).length

def contents (c : Catalog) : Contents :=
  fun p m => usable c p ∧ listed c.digest c.bytes (c.metadata p).key m

def localIndex (c : Catalog) (repo : Nat) := Release.repoMember repo (contents c)

-- The whole pinned list is checked even if there is another usable copy.
def beforeJournal (c : Catalog) (active : Pack → Prop) (repo : Nat)
    (locations : List Pack) (need : Needs) :=
  (∀ p ∈ locations, active p ∧ usable c p) ∧ mapped (localIndex c repo) repo locations need

theorem activeMember (ready : beforeJournal c active repo locations need)
    (member : need m) : ∃ p ∈ locations, active p ∧ p.1 = repo ∧
        usable c p ∧ listed c.digest c.bytes (c.metadata p).key m := by
  obtain ⟨p,h,same,loc,entry⟩ := ready.2.2 _ member
  exact ⟨p,h,(ready.1 _ h).1,same,loc,entry⟩

variable {c : Catalog} {s : State} {add : Introduced}

theorem missingPack (reported : p ∈ locations)
    (failed : ¬c.available p ∨ c.deleting p ∨ ¬c.authenticated p) :
    ¬ beforeJournal c active repo locations need := by
  intro valid
  obtain ⟨_,_,signed,found,clear,_⟩ := valid.1 p reported
  exact failed.elim (fun h => h found) (fun h => h.elim clear (fun bad => bad signed))

theorem located (present : Index.Has (localIndex c repo) s.packs m) :
    ∃ p, s.packs p ∧ (c.metadata p).key.repo = repo ∧ usable c p ∧
      ∃ body i row, Located c.digest c.bytes (c.metadata p).key m body i row := by
  obtain ⟨p,hit,localKey,loc,entry⟩ := present
  exact ⟨p,hit,loc.1.trans localKey,loc,locate entry⟩

theorem releaseRestored {c : Catalog} {b : ReleaseIdentity.Bundle}
    (initial : sufficient (localIndex c b.repo) need s)
    (log : Verified (localIndex c b.repo) (Release.introduced landing e)
      s need (.publishRelease b locations :: more))
    (member : Release.closure e b m) :
    let db := project s (.publishRelease b locations :: more)
    ∃ p, db.packs p ∧ (c.metadata p).key.repo = b.repo ∧ usable c p ∧
      ∃ body i row, Located c.digest c.bytes (c.metadata p).key m body i row := by
  exact located ((Release.replayClosure initial log).1 m member)

theorem qualificationRestored {pair : QualifiedLanding.Pair}
    (initial : sufficient (localIndex c pair.version.repo) need s)
    (log : Verified (localIndex c pair.version.repo) add s need (.qualifyScope pair pins :: more))
    (member : add.qualification pair rid m) :
    let db := project s (.qualifyScope pair pins :: more)
    db.receiptPins pair.version.repo rid m ∧
    ∃ p, db.packs p ∧ (c.metadata p).key.repo = pair.version.repo ∧ usable c p ∧
      ∃ body i row, Located c.digest c.bytes (c.metadata p).key m body i row := by
  have result := qualificationReplay initial log member
  exact ⟨result.1,located result.2⟩

theorem dictionaryRestored {c : Catalog} {b : ReleaseIdentity.Bundle}
    (initial : sufficient (localIndex c b.repo) need s)
    (log : Verified (localIndex c b.repo) (Release.introduced landing e)
      s need (.publishRelease b locations :: more))
    (links : ∀ a d, c.dependencies b.repo a d → e.depends a d)
    (member : Release.closure e b m)
    (source : localIndex c b.repo k m) (uses : Dictionary.uses c.codec (c.metadata k).key m d) :
    let db := project s (.publishRelease b locations :: more)
    ∃ p, db.packs p ∧ (c.metadata p).key.repo = b.repo ∧ usable c p ∧
      listed c.digest c.bytes (c.metadata p).key d ∧
      c.codec (c.metadata p).key d = .raw ∧ ∀ next, ¬Dictionary.uses c.codec (c.metadata p).key d next := by
  have live := (Release.replayClosure initial log).1
  obtain ⟨same,loc,entry⟩ := source
  have r := loc.1.trans same
  have link := c.complete.recorded _ _ _ entry uses
  rw [r] at link
  obtain ⟨name,root,kind,metadata,internal,path⟩ := member
  obtain ⟨p,hit,here,other,raw⟩ := live d
    ⟨name,root,kind,metadata,internal,.edge path (links _ _ link)⟩
  have localKey := other.1.trans here
  exact ⟨p,hit,localKey,other,raw,
    Dictionary.depthZero c.complete entry uses (localKey.trans r.symm) raw⟩

#print axioms activeMember
#print axioms missingPack
#print axioms located
#print axioms releaseRestored
#print axioms qualificationRestored
#print axioms dictionaryRestored
end Wvn.PinnedArtifacts
