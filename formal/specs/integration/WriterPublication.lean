import WriterRevision
import CarryJob
import RevisionBasis

/- PS-WIRE-TOK-01. WriterRevision fixes the attribution effect.
   To admit the publication also check its actual content. Only the
   proposal's Tree may resolve in its additions. The head, its base,
   the target base and all job evidence must predate this frame. -/
namespace Wvn.WriterPublication
open SequenceWire (Digest)
open RepositoryAccess (Path)
open WireCbor (Data)
open SubmitJoin (Edit Context resolve)
open TreeSplice (Leaves)
open EvidenceClosure (Reader opened)
open CheckHistory (History)
open SignatureBinding (Verify)
open ReceiptBytes (Artifact)
open ResidualFiles (Diff changed regular plain)
open RevisionBasis (Header)
open QualifiedLanding (Candidate)
open PolicyConfiguration (Config lookup)
open RegeneratedCut (Rule)

structure Job where
  generator : String
  source : Candidate

def previous (e : Edit) (id : Digest) := do
  let raw ← opened e.prior.before id 6
  let hdr ← RevisionBasis.fetch e.prior.before.hash id raw
  guard (hdr.repo = e.header.repo ∧ hdr.change = e.header.change)
  return hdr

def baseline (e : Edit) (head : Header) : Option Digest := do
  match head.base with
  | none => return head.root
  | some d =>
    guard (d ∈ e.prior.earlier)
    let hdr ← RevisionBasis.fetch e.prior.before.hash d (← opened e.prior.before d 6)
    guard (hdr.repo = head.repo)
    return hdr.root

def context (c : Context) (old : Header) (base policy : Digest) (rule : Rule) (x : Candidate) :
    CheckResolution.Context :=
  ⟨old.repo,rule.checkId,policy,c.authority.cut.live.now,old.root,x.scope,base,x.baseScope,c.priorTrees⟩

def supports (c : Context) (r : Reader) (v : Verify) (h : History) (old : Header)
    (base policy : Digest) (cfg : Config) (p : Path) (file : Artifact) (job : Job) : Option Unit := do
  let rule ← RegeneratedCut.parse (← lookup cfg.generators job.generator)
  guard (rule.paths.any fun glob => ScopeGlob.glob glob p)
  let x := job.source
  let (s,receipt) ← CheckResolution.assess r v h (context c old base policy rule x)
    x.row x.qualification
  guard (RegeneratedCut.kind s.origin = true ∧ receipt.assurance = 1 ∧ receipt.root = old.root ∧
    (ScopeMaterial.path p,file) ∈ receipt.members)

def generated (c : Context) (v : Verify) (h : History) (e : Edit) (head : Header)
    (prior : Leaves) (jobs : List Job) : Option Unit := do
  let r := e.prior.before
  let d : Diff := ⟨prior,e.after⟩
  guard (e.header.base = head.base ∧ changed d ≠ [])
  let some policy ← BonsaiCommit.policy r head.root.alg prior prior | none
  let cfg ← PolicyConfiguration.read (← opened r policy 13)
  let base ← baseline e head
  guard ((changed d).all fun p =>
    (prior.lookup p).all (fun old => (plain old).isSome) &&
    (regular e.after p).any fun file =>
      jobs.any fun job => (supports c r v h head base policy cfg p file job).isSome)

def clean : Data → Bool
  | .array [.nat 3,_] => false
  | _ => true

def restacked (e : Edit) (head : Header) (prior : Leaves) : Option Unit := do
  guard e.header.base.isSome
  let old ← SubmitClosure.base e.prior head.base
  guard (e.after.all (fun file => clean file.2))
  guard (RestackTrees.all e.active ⟨old,prior,e.before,e.after⟩)

def verifyEdit (c : Context) (v : Verify) (h : History) (e : Edit) (jobs : List Job) :
    Option Unit := do
  let [d] := c.session.heads | none
  guard (e.header.parents = [d])
  let hdr ← previous e d
  guard (e.header.intent = hdr.intent ∧ e.header.description = hdr.description)
  let prior ← SubmitClosure.locate e.prior d
  match e.header.origin with
  | 3 => restacked e hdr prior
  | 5 => generated c v h e hdr prior jobs
  | _ => none

def admit (i : SubmitCatalog.Inputs) (c : Context) (v : Verify) (h : History)
    (jobs : List Job) (req raw : ByteArray) : Option Unit := do
  let e ← resolve i c req raw
  let (q,.autonomous) ← CallerGrant.check (SubmitJoin.caller c e) v raw | none
  guard (q.actor = e.header.actor ∧ q.sponsor = e.header.sponsor ∧ q.repo = e.header.repo)
  guard (WriterRevision.automatic c e)
  verifyEdit c v h e jobs

variable {v : Verify}

theorem credit (ok : admit i c v h jobs req raw = some ()) :
    WriterRevision.apply i c v req raw authors = some authors ∧
    ∃ e, resolve i c req raw = some e ∧ verifyEdit c v h e jobs = some () := by
  simp [admit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,found,q,p,read,tail⟩ := ok
  cases p <;> try contradiction
  simp [Option.bind_eq_some_iff] at tail
  obtain ⟨⟨a,b,d⟩,active,bound⟩ := tail
  exact ⟨by simp [WriterRevision.apply,guard,found,read,a,b,d,WriterRevision.record,active],e,found,bound⟩

theorem single (ok : verifyEdit c v h e jobs = some ()) :
    ∃ d hdr prior, c.session.heads = [d] ∧ e.header.parents = [d] ∧
      previous e d = some hdr ∧ e.header.intent = hdr.intent ∧ e.header.description = hdr.description ∧
      SubmitClosure.locate e.prior d = some prior ∧
      ((e.header.origin = 3 ∧ restacked e hdr prior = some ()) ∨
       (e.header.origin = 5 ∧ generated c v h e hdr prior jobs = some ())) := by
  unfold verifyEdit at ok
  split at ok
  next d eq =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨parents,head,old,⟨intent,desc⟩,before,found,kind⟩ := ok
    refine ⟨_,_,_,eq,parents,old,intent,desc,found,?_⟩
    split at kind <;> grind
  · contradiction

theorem repeats (ok : restacked e hdr prior = some ()) :
    e.header.base.isSome ∧ ∃ old, SubmitClosure.base e.prior hdr.base = some old ∧
      (∀ file ∈ e.after, clean file.2) ∧
      ∀ p, RestackTrees.atPath e.active ⟨old,prior,e.before,e.after⟩ p := by
  simp [restacked,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨x,old,read,cleaned,all⟩ := ok
  exact ⟨by cases eq : e.header.base <;> simp_all,old,read,fun z m => cleaned z.1 z.2 m,RestackTrees.total all⟩

theorem protectedJob (ok : supports c r v h old base policy cfg p file job = some ()) :
    ∃ raw rule s receipt,
      lookup cfg.generators job.generator = some raw ∧ RegeneratedCut.parse raw = some rule ∧
      (∃ g ∈ rule.paths, ScopeGlob.glob g p = true) ∧
      CheckResolution.assess r v h (context c old base policy rule job.source)
        job.source.row job.source.qualification = some (s,receipt) ∧
      RegeneratedCut.kind s.origin = true ∧ receipt.assurance = 1 ∧ receipt.root = old.root ∧
      (ScopeMaterial.path p,file) ∈ receipt.members := by
  simp [supports,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,found,rule,read,matchPath,s,a,issued,matchJob⟩ := ok
  exact ⟨_,_,_,_,found,read,matchPath,issued,matchJob⟩

theorem allFiles (ok : generated c v h e head prior jobs = some ()) :
    e.header.base = head.base ∧ changed ⟨prior,e.after⟩ ≠ [] ∧
    ∃ policy cfg base, BonsaiCommit.policy e.prior.before head.root.alg prior prior = some (some policy) ∧
      baseline e head = some base ∧
      (∃ bytes, opened e.prior.before policy 13 = some bytes ∧ PolicyConfiguration.read bytes = some cfg) ∧
      ∀ p ∈ changed ⟨prior,e.after⟩, ∃ file job, regular e.after p = some file ∧ job ∈ jobs ∧
        supports c e.prior.before v h head base policy cfg p file job = some () := by
  simp [generated,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨inputs,d,valid,tail⟩ := ok
  cases d with
  | none => contradiction
  | some policy =>
    simp [Option.bind_eq_some_iff,Option.any_eq_true,Option.isSome_iff_exists] at tail
    obtain ⟨raw,bs,cfg,read,base,bt,passed⟩ := tail
    refine ⟨inputs.1,inputs.2,policy,cfg,base,valid,bt,⟨raw,bs,read⟩,?_⟩
    intro p m
    obtain ⟨f,file,j,mem,⟨⟨⟩,yes⟩⟩ := (passed p m).2
    exact ⟨f,j,file,mem,yes⟩

#print axioms credit
#print axioms single
#print axioms repeats
#print axioms protectedJob
#print axioms allFiles

end Wvn.WriterPublication
