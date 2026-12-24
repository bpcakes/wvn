import Bonsai
import UploadCommit
import PhysicalKey
import Continuity
/- §3.1 Steps 4b–4d. One Repository projection of Service. A candidate
   Revision names its immutable decoded Tree. The hash-to-Tree relation,
   transitive member graph, verified bytes and the complete descendant
   set are inputs. Milliseconds are used for both the grant and the session.
   A positive have_check supplies custody only. Access is tested anew. -/
namespace Wvn.BonsaiCommit
open Service Store Graph Index UploadCommit
abbrev Key := PhysicalKey.Key
abbrev Cut := Service.State Key

structure Request where
  client : Fetch.Client
  writeGrant : Authority.Grant
  writeVerb : Nat
  request : Publication.Request
  base : Nat
  edits : List Bonsai.Edit
  descendants : Nat → Nat → Prop
  references : Nat → Nat → Prop
  submodules : Prop
  supplied : Nat → Prop
  tree : Nat → Nat
  leaves : Nat → Bonsai.Tree
  edge : Nat → Nat → Prop
  index : Key → Nat → Prop
  initial : Lifetime Key
  upload : Lifetime Key
  rows : Key → Reaper.Record
  generation : Nat

def member (x : Request) (p : Key) (b : Nat) :=
  PhysicalKey.inside x.index p ⟨x.client.repo,b⟩

def staged (x : Request) (p : Key) := x.upload.attached p = true

def lookup (x : Request) (root path : Nat) :=
  match x.leaves (x.tree root) path with
  | some (.file b _ _) => some b
  | _ => none

def catalog (s : Cut) (x : Request) : Fetch.Catalog where
  published := logged s.db
  lookup repo r p := if repo = x.client.repo then lookup x r p else none
  stored repo b := repo = x.client.repo ∧ Has (member x) s.world.idx.active b

def write (x : Request) (p : Nat) :=
  let who := x.client.who
  Authority.May x.writeGrant who.atTime who.actor x.writeVerb ⟨x.client.repo,p⟩

def rights (s : Cut) (x : Request) : Bonsai.Rights where
  read := Fetch.effective x.client
  write := write x
  published := logged s.db x.client.repo
  resolves r p := (x.leaves (x.tree r) p).isSome
  supplied := x.supplied
  readableSource := Bonsai.AtSource (catalog s x) x.client
  references := x.references
  allowsSubmodules := x.submodules

structure Ready (s : Cut) (x : Request) (generation : Nat) (frozen : Nat → Prop) : Prop where
  authorized : Session.Authorized s.ledger x.request x.upload.session
  generationCurrent : x.generation = generation
  free : ¬frozen x.request.change
  actor : x.client.who.actor = x.request.key.actor
  repo : x.client.repo = x.request.key.repo
  now : x.client.who.atTime = s.ledger.now
  verbs : x.client.who.readVerb ≠ x.writeVerb
  writer : x.writeGrant.actor = x.request.key.actor ∧ x.writeGrant.repo = x.request.key.repo ∧
    x.writeGrant.verb x.writeVerb ∧ x.writeGrant.sponsor = x.client.who.grant.sponsor
  liveGrant : x.writeGrant.valid s.ledger.now
  beforeExpiry : s.ledger.now < x.writeGrant.expires
  ordered : Bonsai.Admitted (rights s x) x.base x.edits x.descendants
  derived : x.leaves (x.tree x.request.revision) =
    Bonsai.splice (x.leaves (x.tree x.base)) x.edits
  session : x.upload.owner = x.request.session
  renewals : Renewals x.initial x.upload
  custody : ∀ p, staged x p → p.repo = x.client.repo ∧
    (x.rows p).now = s.ledger.now ∧ Reaper.cell (x.rows p) = key s.world p ∧
    (x.rows p).pendingExpiry = x.upload.table p ∧ (x.rows p).confirmed x.request.session
  unfenced : ∀ p, staged x p → ¬ s.world.deleting p
  dataSupply : ∀ b, x.supplied b → ∃ p, staged x p ∧ p.kind = .data ∧ x.index p b
  unused : s.db.records x.request.key = none
  heads : s.db.heads x.request.key.repo x.request.change = x.request.expected
  fresh : ¬logged s.db x.request.key.repo x.request.revision
  basis : ∀ b, x.upload.session.base b ↔ b = x.tree x.base

def Complete (s : Cut) (x : Request) :=
  ∀ b, Visit x.edge x.upload.session.base (x.tree x.request.revision) b →
    Has (member x) (staged x) b ∨ Has (member x) s.world.idx.active b

noncomputable def submit (s : Cut) (x : Request) :=
  Service.commit s x.edge (member x) x.tree x.request x.upload.session (staged x)

variable {s t : Cut} {x : Request} {g : Nat} {frozen : Nat → Prop}

theorem sameSession {a b : Lifetime Key} (h : Renewals a b) :
    b.owner = a.owner ∧ b.session.repo = a.session.repo ∧ b.session.actor = a.session.actor ∧
    b.session.base = a.session.base ∧ b.attached = a.attached ∧ a.session.expiry ≤ b.session.expiry := by
  induction h with
  | start _ => exact ⟨rfl,rfl,rfl,rfl,rfl,Nat.le_refl _⟩
  | step _ ok ih =>
    obtain ⟨id,repo,actor,base,keys,deadline⟩ := ih
    exact ⟨id,repo,actor,base,keys,Nat.le_trans deadline ok.advances⟩

theorem originalOwner (h : Ready s x g frozen) :
    x.initial.owner = x.request.session ∧ x.initial.session.repo = x.request.key.repo ∧
    x.initial.session.actor = x.request.key.actor ∧
    x.upload.session.expiry ≤ x.initial.session.created + Session.maxLifetime := by
  obtain ⟨id,repo,actor,_⟩ := sameSession h.renewals
  exact ⟨id.symm.trans h.session,repo.symm.trans h.authorized.2.1.symm,
    actor.symm.trans h.authorized.2.2.symm,(absoluteLimit h.renewals).2.2⟩

theorem reserves (h : Ready s x g frozen) : Staged s x.request.session (staged x) x.rows := by
  refine ⟨fun p hit => (h.custody p hit).2.1,fun p hit => (h.custody p hit).2.2.1,?_,
    fun p hit => (h.custody p hit).2.2.2.2⟩
  intro p hit
  refine ⟨x.upload.session.expiry,?_,h.authorized.1.2⟩
  rw [(h.custody p hit).2.2.2.1,← h.session,(absoluteLimit h.renewals).2.1.2]
  simp [staged] at hit
  simp [hit]

theorem rejectsMissingTree (hit : staged x p) (absent : (x.rows p).pendingExpiry x.request.session = none) :
    ¬ Ready s x g frozen := fun h => missingTree hit absent (reserves h)

theorem rightsAtCommit (h : Ready s x g frozen)
    (hit : x.edits.lookup p = some (.upsertFile b exe size origin ptr)) (old : ¬x.supplied b) :
    Fetch.effective x.client p ∧ write x p ∧
    ∃ r path, Fetch.Authorized (catalog s x) x.client b (.anchored r path) := by
  obtain ⟨read,edit⟩ := h.ordered.target p _ hit
  exact ⟨read,edit,Bonsai.reuse h.ordered (fun _ basis => basis) hit old⟩

theorem sources (h : Ready s x g frozen) (hit : x.edits.lookup p = some ch)
    (uses : Bonsai.Refers x.references ch b) :
    (∃ k, staged x k ∧ k.kind = .data ∧ k.repo = x.client.repo ∧
            x.index k b ∧ ¬ s.world.deleting k ∧
            ∃ expiry, (x.rows k).pendingExpiry x.request.session = some expiry ∧
              s.ledger.now < expiry) ∨
    (∃ root path, Fetch.Authorized (catalog s x) x.client b (.anchored root path)) := by
  rcases Bonsai.provenance h.ordered hit uses with sent | stored
  · obtain ⟨k,stagedHere,kind,index⟩ := h.dataSupply b sent
    exact .inl ⟨k,stagedHere,kind,(h.custody k stagedHere).1,index,
      h.unfenced k stagedHere,(reserves h).reserved k stagedHere⟩
  · obtain ⟨root,path,valid,lookup,read⟩ := stored
    exact .inr ⟨root,path,.path _ _ valid lookup read⟩

theorem deniedAtCommit (hit : x.edits.lookup p = some ch)
    (uses : Bonsai.Refers x.references ch b) (missing : ¬ x.supplied b)
    (denied : ¬ Bonsai.AtSource (catalog s x) x.client b) : ¬ Ready s x g frozen := by
  intro h
  exact denied ((Bonsai.provenance h.ordered hit uses).resolve_left missing)

theorem noFencedPack (keyUsed : staged x k) (fenced : s.world.deleting k) :
    ¬ Ready s x g frozen := fun h => h.unfenced k keyUsed fenced

-- The old observation may precede any number of online Service steps.
-- Its observing principal need not even have the same current rights.
def observed (s : Cut) (x : Request) (who : Fetch.Client) (b : Nat) :=
  who.repo = x.client.repo ∧
  Continuity.haveCheck s (member x) (Bundles.can who.who)
    (fun repo p blob => (catalog s x).lookup repo x.base p = some blob) who.repo x.base b

theorem prior (history : Service.History x.edge (member x) x.tree s)
    (later : Continuity.Suffix x.edge (member x) x.tree s t)
    (accounted : ∀ b, Visit x.edge x.upload.session.base (x.tree x.request.revision) b →
      Has (member x) (staged x) b ∨ Has (member x) t.world.idx.active b ∨
      observed s x who b) : Complete t x := by
  intro b hit
  rcases accounted b hit with added | here | old
  · exact .inl added
  · exact .inr here
  · obtain ⟨p,active,inside,_⟩ := Continuity.stateless history later old.2
    exact .inr ⟨p,active,inside⟩

theorem publish (history : Service.History x.edge (member x) x.tree s)
    (h : Ready s x g frozen) (delta : Complete s x) :
    let done := submit s x
    Service.History x.edge (member x) x.tree done ∧
    logged done.db x.client.repo x.request.revision ∧
    done.ledger.rows x.request.session = none ∧
    done.db.records x.request.key = some (x.request.hash,x.request.reply) ∧
    done.db.epoch = s.db.epoch+1 ∧
    (∀ p, ¬Fetch.effective x.client p →
      x.leaves (x.tree x.request.revision) p = x.leaves (x.tree x.base) p) ∧
    (∀ b, Reach x.edge (x.tree x.request.revision) b →
      ∃ k, k.repo = x.client.repo ∧ done.world.idx.active k ∧ x.index k b ∧
        done.world.bytes k ∧ ¬done.world.deleting k) := by
  have inv := Joint.joint (always history).publications
  obtain ⟨k,base,_⟩ := h.ordered.published
  have retained : ∀ b, x.upload.session.base b → s.world.idx.roots b := by
    intro b hit
    rw [(h.basis b).mp hit]
    exact inv.roots k _ base
  obtain ⟨result,gone,record,epoch⟩ := noOmission history h.authorized.1 h.authorized.2.1
    h.authorized.2.2 h.unused h.heads h.fresh retained delta (reserves h)
  refine ⟨result,⟨x.request.key,.head _,h.repo.symm⟩,gone,record,epoch,?_,?_⟩
  · intro p denied
    rw [h.derived]
    exact Bonsai.hidden h.ordered _ denied
  · intro b path
    have post := Joint.joint (always result).publications
    have root := post.roots x.request.key x.request.revision (.head _)
    obtain ⟨p,active,bound,durable,kept⟩ := readable post.history (.inl ⟨_,root,path⟩)
    exact ⟨p,bound.1,active,bound.2,durable,kept⟩

theorem transfer (h : Ready s x g frozen) (hit : staged x p) :
    let done := submit s x
    p.repo = x.client.repo ∧ done.world.idx.active p ∧
    ¬ done.world.pending p x.request.session ∧
    ∀ j, j ≠ x.request.session → (done.world.pending p j ↔ s.world.pending p j) := by
  refine ⟨(h.custody p hit).1,.inr hit,?_,?_⟩
  · exact fun both => both.2 hit rfl
  · intro j other
    exact ⟨fun both => both.1,fun old => ⟨old,fun _ => other⟩⟩

#print axioms sameSession
#print axioms originalOwner
#print axioms reserves
#print axioms rejectsMissingTree
#print axioms rightsAtCommit
#print axioms sources
#print axioms deniedAtCommit
#print axioms noFencedPack
#print axioms prior
#print axioms publish
#print axioms transfer
end Wvn.BonsaiCommit
