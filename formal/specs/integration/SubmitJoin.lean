import BonsaiCommit
import SubmitGrant
import CallerGrant

/- A01, S03, S04 and V01. The append-time reader uses only the
   prior committed cut and this entry’s own additions. CallerAuth is in
   the slot. The live UploadSession is a proposal-time condition. -/
namespace Wvn.SubmitJoin
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)
open DelegatedGrant (Grant)
open SubmitCatalog (Slot Inputs Cuts)
open SubmitGrant (Header Session)
open TreeSplice (Leaves)

structure Context where
  session : Session
  authority : CallerGrant.Context
  known : List Digest
  earlier : List Digest
  priorTrees : List Digest
  finalTrees : List Digest
  everLanded : List Digest

structure Edit where
  header : Header
  before : Leaves
  after : Leaves
  tasks : Bool
  policy : Option Digest
  prior : SubmitClosure.History
  active : EvidenceClosure.Reader

def requested : Data → Option Nat
  | .array [_,.nat 10,.array [_,_,_,_,_,_,.nat s,_,_,_,_,_,_]] => some s
  | _ => none

def draft (origin : Nat) (raw : ByteArray) :=
  decide (origin = 0 ∧ (decode raw).bind requested = some 0)

theorem checkpointOnly : draft origin raw = true ↔
    origin = 0 ∧ ∃ e, decode raw = some e ∧ requested e = some 0 := by
  simp [draft,Option.bind_eq_some_iff]

def resolve (i : Inputs) (c : Context) (req entry : ByteArray) : Option Edit := do
  let s ← SubmitCatalog.slot entry
  let cuts ← SubmitCatalog.cuts i s
  guard (SubmitGrant.custody c.session i.epoch c.authority.cut.live.now req
    (cuts.active.packs.drop cuts.old.packs.length))
  let x ← SubmitCatalog.read cuts.active s req entry
  let h ← decode x.header
  guard (PublicationState.matchesSlot ⟨c.session.heads,c.known⟩ entry h)
  let info ← SubmitGrant.header cuts.active h
  guard (info.repo = s.repo ∧ 0 < info.created ∧ info.created ≤ c.authority.cut.live.now)
  let original ← SubmitCatalog.trees cuts.old c.priorTrees
  let current ← SubmitCatalog.trees cuts.active c.finalTrees
  let history : SubmitClosure.History := ⟨s.repo,c.earlier,cuts.old,original,c.everLanded⟩
  let before ← SubmitClosure.base history info.base
  let after ← current.lookup s.roots.tree
  guard (info.edits.all (SubmitClosure.linked cuts.active history))
  guard (SubmitClosure.intent cuts.active x.intent)
  guard (SubmitClosure.allLeaves cuts.active after)
  let compiled ← BonsaiCommit.publication cuts.active s.roots.tree.alg before after (draft info.origin entry)
  return ⟨info,before,after,SubmitClosure.bindsTask x.intent,compiled,history,cuts.active⟩

theorem physical (ok : resolve i c req entry = some edit) :
    ∃ s cuts x h original current,
      SubmitCatalog.slot entry = some s ∧ SubmitCatalog.cuts i s = some cuts ∧
      SubmitGrant.custody c.session i.epoch c.authority.cut.live.now req
        (cuts.active.packs.drop cuts.old.packs.length) = true ∧
      SubmitCatalog.read cuts.active s req entry = some x ∧
      decode x.header = some h ∧
      PublicationState.matchesSlot ⟨c.session.heads,c.known⟩ entry h = true ∧
      SubmitGrant.header cuts.active h = some edit.header ∧
      (edit.header.repo = s.repo ∧ 0 < edit.header.created ∧ edit.header.created ≤ c.authority.cut.live.now) ∧
      SubmitCatalog.trees cuts.old c.priorTrees = some original ∧
      SubmitCatalog.trees cuts.active c.finalTrees = some current ∧
      SubmitClosure.base ⟨s.repo,c.earlier,cuts.old,original,c.everLanded⟩ edit.header.base = some edit.before ∧
      current.lookup s.roots.tree = some edit.after ∧
      (∀ a ∈ edit.header.edits, SubmitClosure.linked cuts.active ⟨s.repo,c.earlier,cuts.old,original,c.everLanded⟩ a = true) ∧
      SubmitClosure.intent cuts.active x.intent = true ∧
      SubmitClosure.allLeaves cuts.active edit.after = true ∧
      BonsaiCommit.publication cuts.active s.roots.tree.alg edit.before edit.after
        (draft edit.header.origin entry) = some edit.policy ∧
      edit.tasks = SubmitClosure.bindsTask x.intent ∧
      edit.prior = ⟨s.repo,c.earlier,cuts.old,original,c.everLanded⟩ ∧ edit.active = cuts.active := by
  simp [resolve,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨s,pos,cs,cut,time,x,read,h,raw,heads,info,parse,repo,original,old,current,now,
    _,fromBase,_,final,linked,trace,closed,compiled,policy,rfl⟩ := ok
  exact ⟨_,_,_,_,_,_,pos,cut,time,read,raw,heads,parse,repo,old,now,fromBase,final,linked,trace,closed,policy,rfl,rfl,rfl⟩

def caller (c : Context) (e : Edit) : CallerGrant.Context :=
  { c.authority with
    reconcile := e.header.reconcile
    active := {c.authority.active with origin := e.header.origin, heads := c.session.heads} }

def full (c : Context) (e : Edit) :=
  decide (e.header.actor = e.header.sponsor ∧ e.header.kind ≤ 1 ∧
    (e.header.actor,e.header.kind) ∈ c.authority.cut.live.sponsors) &&
    BonsaiProjection.valid ⟨[[]],[]⟩ e.before e.after e.header.edits

def taskAccess (e : Edit) (gs : List Grant) :=
  !e.tasks || gs.all (fun g => g.verbs.testBit 7)

def access (c : Context) (e : Edit) : CallerGrant.Proof → Option (List Grant)
  | .direct _ => if full c e then some [] else none
  | .delegated chain => if SubmitGrant.authorize e.active e.prior c.authority.cut.live chain c.session.heads
      e.header e.before e.after && taskAccess e chain then some chain else none
  | .autonomous => none

def issue (i : Inputs) (c : Context) (v : SignatureBinding.Verify)
    (req entry : ByteArray) : Option (List Grant) := do
  let e ← resolve i c req entry
  let (q,proof) ← CallerGrant.check (caller c e) v entry
  guard (q.actor = e.header.actor ∧ q.sponsor = e.header.sponsor ∧ q.repo = e.header.repo)
  access c e proof

variable {v : SignatureBinding.Verify}

theorem authorized (ok : issue i c v req entry = some chain) :
    ∃ e q proof, resolve i c req entry = some e ∧
      CallerGrant.check (caller c e) v entry = some (q,proof) ∧ access c e proof = some chain := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,q,p,read,_,yes⟩ := ok
  exact ⟨_,_,_,found,read,yes⟩

theorem delegated (ok : access c e p = some chain) (mem : g ∈ chain) :
    p = .delegated chain ∧
    SubmitGrant.authorize e.active e.prior c.authority.cut.live chain c.session.heads e.header e.before e.after = true := by
  cases p with
  | direct d =>
    simp [access] at ok
    simp [ok.2] at mem
  | autonomous => contradiction
  | delegated gs =>
    simp only [access] at ok
    split at ok
    · rename_i guardOK
      cases ok; exact ⟨rfl,(Bool.and_eq_true_iff.mp guardOK).1⟩
    · contradiction

theorem taskGrant (hit : access c e (.delegated gs) = some accepted)
    (bound : e.tasks = true) (link : g ∈ accepted) : g.verbs.testBit 7 = true := by
  simp [access,taskAccess,bound,List.all_eq_true] at hit
  obtain ⟨⟨_,ok⟩,rfl⟩ := hit
  exact ok g link

theorem parentProtection (hit : access c e (.delegated gs) = some accepted)
    (mem : g ∈ accepted) (parentId : d ∈ e.header.parents)
    (head : d ∈ c.session.heads) (unlanded : d ∉ e.prior.everLanded)
    (no : RepositoryAccess.write p g.lanes = false) :
    ∃ x, ParentLane.read e.prior d = some x ∧ d ∈ e.prior.earlier ∧
      (x.prior.lookup p ≠ x.output.lookup p →
       RestackTrees.atPath e.active ⟨x.prior,x.output,e.before,e.after⟩ p = true) :=
  ParentLane.parent (Bool.and_eq_true_iff.mp (delegated hit mem).2).1
    (ParentLane.eligible.mpr ⟨parentId,head,unlanded⟩) mem no

theorem exactPost (ok : issue i c v req entry = some chain)
    (hit : resolve i c req entry = some e) :
    ∀ x, x ∈ e.after ↔ x ∈ BonsaiProjection.splice e.before e.header.edits := by
  obtain ⟨z,_,p,h,_,decision⟩ := authorized ok
  rw [hit] at h
  cases h
  cases p with
  | direct d =>
    simp only [access] at decision
    split at decision
    · rename_i authorised
      exact BonsaiProjection.exactPost (Bool.and_eq_true_iff.mp authorised).2
    · contradiction
  | delegated gs =>
    simp only [access] at decision
    split at decision
    · rename_i authorised
      obtain ⟨_,_,_,_,_,_,_,_,same⟩ := SubmitGrant.actual (Bool.and_eq_true_iff.mp authorised).1
      exact same
    · contradiction
  | autonomous => contradiction

theorem sourceBefore (ok : issue i c v req entry = some chain)
    (resolved : resolve i c req entry = some e) (edit : a ∈ e.header.edits)
    (copy : a.copied = some (d,p)) :
    d ∈ c.earlier ∧ ∃ rows v, SubmitClosure.locate e.prior d = some rows ∧ (p,v) ∈ rows := by
  obtain ⟨x,_,_,yes,_,_⟩ := authorized ok
  rw [resolved] at yes
  cases yes
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,linked,_,_,_,_,prior,_⟩ := physical resolved
  rw [prior]
  exact SubmitClosure.copied (SubmitClosure.pointer (linked a edit)).1 copy

theorem signedReads (ok : issue i c v req entry = some chain) (link : g ∈ chain) :
    g.id ∉ c.authority.cut.live.revoked ∧ FrameIndependence.admit
      [⟨[],[.tokenChain g.id]⟩,
       ⟨CallerEvidence.access (CallerGrant.resolve c.authority) chain,writes⟩] = false := by
  obtain ⟨_,_,_,_,_,auth⟩ := authorized ok
  exact ⟨(SubmitGrant.coframe (writes := writes) (delegated auth link).2 link).1,
    CallerEvidence.revoker link (Or.inl (by simp [CallerEvidence.localReads]))⟩

theorem tokenChoice (a : issue i c v req entry = some first)
    (b : issue i c v req entry = some second) :
    first = second ∧ first.map Grant.id = second.map Grant.id := by
  cases Option.some.inj (a.symm.trans b)
  exact ⟨rfl,rfl⟩

#print axioms checkpointOnly
#print axioms physical
#print axioms authorized
#print axioms delegated
#print axioms taskGrant
#print axioms parentProtection
#print axioms exactPost
#print axioms sourceBefore
#print axioms signedReads
#print axioms tokenChoice

end Wvn.SubmitJoin
