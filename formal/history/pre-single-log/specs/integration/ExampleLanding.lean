import ExampleControl
import QualificationCut
/- Contiguous, generation-one, single-Revision example. One root Check,
   no policy edit, no override, no consumer, empty previous Branch. The
   policy entry, complete role requirement and ready result are inputs.
   The scope and the eligible signer derive from the two verified prefixes. -/
namespace Wvn.ExampleLanding
open WireCbor WireSettlement EvidenceCut

structure Context where
  authority : ExampleControl.Cut
  verify : Verify
  store : List RawInventory.Pack
  digest : PrefixExample.Digest
  policyEntry : ByteArray
  approval : ByteArray
  approver : ByteArray
  lander : ByteArray
  ready : Bool

structure Item where
  repo : String
  branch : String
  change : String
  approvedAt : Nat
  decided : Nat
  revision : ByteArray
  tree : ByteArray
  reviewer : String
  sponsor : String
  actor : String
  root : String
  pins : Data

def parse (repo : String) (row : RepoEvent.Event) : Option Item := do
  let .array [_,.text branch,.text actor,.text root,.nat decided,.null,
    .array [.array [.text change,.bytes approved,.text reviewer,.text sponsor,.nat t,.bytes rev,
        .null,.bytes tree,_,.flag true]],pins,.null,.null,.array []] := row.payload | none
  guard (approved = rev ∧ t ≤ decided ∧ decided ≤ row.time)
  return ⟨repo,branch,change,t,decided,rev,tree,reviewer,sponsor,actor,root,pins⟩

def location (v : View) : TreeReader.Store :=
  ⟨v.digest,fun k => (lookup v 1 k).orElse (fun _ => lookup v 6 k)⟩

def grant (s : Context) (i : Item) (v : View) : ReviewGrant.Cut :=
  ⟨s.authority.db,[],location v,i.repo,i.change,[i.revision],s.ready,3,⟨true,true⟩,i.approvedAt⟩

def authorize (s : Context) (i : Item) : Option View := do
  let v ← openPins s.digest s.store i.pins
  let _ ← EvidenceCut.revision v i.repo i.revision i.tree
  let r ← ReviewGrant.issue (grant s i v) s.verify s.approver s.approval
  let c ← RootProjection.accept s.verify s.authority.db [] i.decided s.lander
  guard (s.authority.repo = i.repo ∧ s.authority.last ≤ i.approvedAt ∧ i.decided ≤ s.authority.ceiling ∧
    r.actor = i.reviewer ∧ r.sponsor = i.sponsor ∧ r.tree = i.tree ∧ r.base = none ∧
    c.repo = i.repo ∧ c.actor = i.actor ∧ c.sponsor = i.root ∧ TokenWire.grantsVerb c.verbs .land = true)
  return v

theorem reviewed (ok : authorize s i = some v) :
    openPins s.digest s.store i.pins = some v ∧
      (∃ h, EvidenceCut.revision v i.repo i.revision i.tree = some h) ∧
      (∃ r, ReviewGrant.issue (grant s i v) s.verify s.approver s.approval = some r ∧
        r.actor = i.reviewer ∧ r.sponsor = i.sponsor ∧ r.approved = i.revision ∧
        r.atTime = i.approvedAt ∧ r.tree = i.tree) ∧
      ∃ c, RootProjection.accept s.verify s.authority.db [] i.decided s.lander = some c ∧
        c.actor = i.actor ∧ c.sponsor = i.root ∧ TokenWire.grantsVerb c.verbs .land = true := by
  simp [authorize,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨v,read,header,r,issue,c,accept,⟨_,_,_,a,b,t,_,_,who,sp,perm⟩,rfl⟩ := ok
  obtain ⟨head,_,_,time,_⟩ := ReviewGrant.binding issue
  have eq : r.approved = i.revision := by simpa [grant] using (Eq.symm head)
  exact ⟨read,header,⟨r,issue,a,b,eq,time,t⟩,c,accept,who,sp,perm⟩

def cut (s : Context) (i : Item) (r : ReceiptWire.Receipt) : CheckProjection.Cut :=
  ⟨i.decided,s.authority.ceiling,0,0,i.tree,i.tree,r.scope,r.scope,[s.authority.signer],[],true⟩

def passed (s : Context) (i : Item) (spec : ByteArray) (r : ReceiptWire.Receipt) :=
  (CheckProjection.definition s.digest i.repo true spec s.policyEntry).any fun p =>
    !p.diffRelative && p.strict && CheckProjection.valid (cut s i r) &&
    CheckDecision.accepts p (CheckProjection.snapshot p (cut s i r)) (CheckProjection.row r)

theorem allEleven (ok : passed s i spec r = true) :
    ∃ p, CheckProjection.definition s.digest i.repo true spec s.policyEntry = some p ∧
      p.diffRelative = false ∧ p.strict = true ∧
      CheckDecision.Eligible p (CheckProjection.snapshot p (cut s i r)) (CheckProjection.row r) := by
  unfold passed at ok
  cases h : CheckProjection.definition s.digest i.repo true spec s.policyEntry with
  | none => simp [h] at ok
  | some p =>
    simp [h] at ok
    exact ⟨p,rfl,ok.1.1.1,ok.1.1.2,CheckDecision.correct.mp ok.2⟩

def qualification (s : Context) (c : QualificationCut.Context) (i : Item)
    (wire : ByteArray) : Option QualificationRecords.Triple := do
  let event ← RepoEvent.singleton i.repo 10 wire
  let .array [_,_,_,_,.bytes rev,_,_,_,_,_,_,_,_,_,_,_] := event.payload | none
  let opts : QualificationCut.Context := { c with cut := ⟨[s.authority.signer],[],0,0,0⟩ }
  let (_,q,x) ← QualificationCut.inspect s.digest s.store s.verify opts i.repo wire
  guard (event.time ≤ i.decided ∧ rev = i.revision ∧ q.tree = i.tree ∧
    ExampleControl.belongs s.authority x.strict = true ∧ ExampleControl.belongs s.authority x.parity = true ∧
    ExampleControl.assigned s.authority x.driver.origin = true ∧ passed s i c.spec x.strict = true)
  return x

theorem qualifies (ok : qualification s c i wire = some x) :
    ExampleControl.belongs s.authority x.strict = true ∧ ExampleControl.belongs s.authority x.parity = true ∧
    ExampleControl.assigned s.authority x.driver.origin = true ∧ passed s i c.spec x.strict = true ∧
    ∃ v q, QualificationCut.inspect s.digest s.store s.verify
      { c with cut := ⟨[s.authority.signer],[],0,0,0⟩ } i.repo wire = some (v,q,x) ∧ q.tree = i.tree := by
  simp [qualification,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,more⟩ := ok
  split at more
  · simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨v,q,read,_,_,tree,strict,parity,driver,ok⟩ := more
    exact ⟨strict,parity,driver,ok,v,q,read,tree⟩
  · contradiction

#print axioms reviewed
#print axioms allEleven
#print axioms qualifies
end Wvn.ExampleLanding
