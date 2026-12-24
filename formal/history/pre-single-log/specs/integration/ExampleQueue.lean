import ExampleLanding
/- A later queue failure cannot use the admission consumed by a Landing.
   The negative question about the published reports (DeliveryHistory)
   is independent of whether solo Landing needs a QueueEntry. -/
namespace Wvn.ExampleQueue
open WireCbor WireSettlement ExampleLanding

structure ProofInputs where
  header : ByteArray
  manifest : ByteArray
  approval : ByteArray
  failed : ByteArray
  recovery : ByteArray
  recoverJob : Origin

def allocation (s : Context) (wire : ByteArray) (value : Nat) : Option (Nat × String) := do
  let e ← RepoEvent.singleton s.authority.repo 4 wire
  let .array [.text "sys.queue_admissions",.text actor,.text idem,_,.nat id] := e.payload | none
  let c ← RootProjection.accept s.verify s.authority.db [] e.time s.lander
  guard (id = value ∧ c.repo = s.authority.repo ∧ c.actor = actor ∧
    TokenWire.grantsVerb c.verbs .seqAndLease = true ∧ TokenWire.grantsVerb c.verbs .queueManage = true)
  return (e.time,idem)

def stop (s : Context) (o : Origin) (input : ProofInputs) :=
  ExampleControl.assigned s.authority o && ExampleControl.assigned s.authority input.recoverJob &&
    decide (o.kind = 0 ∧ input.recoverJob.kind = 0 ∧ o.key = input.recoverJob.key ∧
      RecoverWire.key o ≠ RecoverWire.key input.recoverJob ∧
      RecoverWire.read s.verify input.recoverJob input.recovery = some .never)

theorem noReuse (ok : stop s o input = true) :
    o.attempt ≠ input.recoverJob.attempt ∧
      RecoverWire.read s.verify input.recoverJob input.recovery = some .never := by
  simp only [stop,ExampleControl.assigned,Bool.and_eq_true,decide_eq_true_eq,RecoverWire.key,
    ne_eq,RecoverWire.Attempt.mk.injEq] at ok
  grind

def second (s : Context) (i : Item) (v : EvidenceCut.View) (b : Binding) (input : ProofInputs) :
    Option ReviewGrant.Review := do
  let r ← ReviewGrant.parse input.approval
  let prev := location v
  let get := fun k => if k = b.expected then some input.header else
    if k = r.tree then some input.manifest else prev.get k
  let ctx : ReviewGrant.Cut := ⟨s.authority.db,[],⟨s.digest,get⟩,i.repo,b.change,
    [b.expected],s.ready,3,⟨true,true⟩,r.atTime⟩
  let next ← ReviewGrant.issue ctx s.verify s.approver input.approval
  guard (next.base = some i.tree ∧ b.expected ≠ i.revision ∧
    s.authority.last ≤ next.atTime ∧ next.tree ≠ i.tree)
  let .array [_,_,_,.bytes base,_,_,_,_,_,_,_,_] ← ProtocolCbor.read input.header | none
  guard (base = i.revision)
  return next

def admission (s : Context) (i : Item) (v : EvidenceCut.View)
    (q : QualificationRecords.Request) (a b : ByteArray) (input : ProofInputs) : Option Binding := do
  let (t,idem) ← allocation s a 1
  let (u,idem') ← allocation s b 2
  let (r,_,_) ← signed input.failed
  let key ← r.binding
  let next ← second s i v key input
  guard (i.approvedAt ≤ t ∧ t ≤ i.decided ∧ i.decided < u ∧ next.atTime ≤ u ∧ idem ≠ idem' ∧
    key.repo = i.repo ∧ key.admission = 2 ∧ key.branch = i.branch ∧ key.base = i.revision ∧
    key.change ≠ i.change ∧ key.check = q.check ∧ key.digest = q.spec ∧
    eligible s.verify key input.failed = true ∧ stop s r.origin input = true)
  return key

theorem distinct (ok : admission s i v q a b input = some key) :
    key.admission = 2 ∧ key.branch = i.branch ∧ key.base = i.revision ∧ key.change ≠ i.change ∧
    key.check = q.check ∧ key.digest = q.spec ∧ eligible s.verify key input.failed = true ∧
    ∃ t u firstId nextId, allocation s a 1 = some (t,firstId) ∧ allocation s b 2 = some (u,nextId) ∧
      firstId ≠ nextId ∧ t < u ∧
      ∃ r raw sig, signed input.failed = some (r,raw,sig) ∧ r.binding = some key ∧
        r.origin.attempt ≠ input.recoverJob.attempt := by
  simp [admission,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,id1,h1,u,id2,h2,r,⟨raw,sig,fail⟩,_,bind,_,_,good,rfl⟩ := ok
  obtain ⟨_,x,y,_,ne,_,adm,branch,base,change,check,spec,yes,halt⟩ := good
  exact ⟨adm,branch,base,change,check,spec,yes,t,u,id1,id2,h1,h2,ne,Nat.lt_of_le_of_lt x y,
    r,raw,sig,fail,bind,(noReuse halt).1⟩

#print axioms noReuse
#print axioms distinct
end Wvn.ExampleQueue
