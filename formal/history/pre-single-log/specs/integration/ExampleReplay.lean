import ExampleQueue
import BuildClosure
/- One shared pair of shard prefixes and one raw PackStore inventory.
   This checks connected necessary facts and the particular sufficient
   decisions in the example. It does not derive command schemas absent
   from sharded WIRE-TOK-02 or model policy compilation or runner behavior. -/
namespace Wvn.ExampleReplay
open WireCbor WireSettlement ExampleLanding

structure ProofInputs where
  control : List ByteArray
  commands : List ByteArray
  repo : List ByteArray
  store : List RawInventory.Pack
  policyEntry : ByteArray
  approval : ByteArray
  approver : ByteArray
  lander : ByteArray
  ready : Bool
  qualification : QualificationCut.Context
  queue : ExampleQueue.ProofInputs

def context (d : PrefixExample.Digest) (verify : Verify) (input : ProofInputs)
    (auth : ExampleControl.Cut) : Context :=
  ⟨auth,verify,input.store,d,input.policyEntry,input.approval,input.approver,input.lander,input.ready⟩

def fresh (r : ByteArray) :=
  (PrefixExample.narrow r).any fun x => match x with
    | .array [_,_,_,_,.nat 1,_,_] => true
    | _ => false

def release (s : Context) (i : Item) (dispatch settle pub : ByteArray) : Option ByteArray := do
  let e ← RepoEvent.singleton i.repo 8 dispatch
  let .array [j,_] := e.payload | none
  let o ← origin j
  let p ← RepoEvent.singleton i.repo 12 pub
  let .array [_,_,_,_,_,_,_,_,_,.array [],_,.text actor,.text sponsor,_,_] := p.payload | none
  let c ← RootProjection.accept s.verify s.authority.db [] p.time s.lander
  let (out,_) ← BuildClosure.replay s.digest s.store s.verify i.repo i.revision i.tree dispatch settle pub
  guard (c.actor = actor ∧ c.sponsor = sponsor ∧ c.repo = i.repo ∧
    TokenWire.grantsVerb c.verbs .releaseBuild = true ∧
    ExampleControl.assigned s.authority o = true ∧ ExampleControl.belongs s.authority out.receipt = true)
  return out.key

theorem retained (ok : release s i dispatch settle pub = some key) :
    ∃ out v, BuildClosure.replay s.digest s.store s.verify i.repo i.revision i.tree dispatch settle pub =
      some (out,v) ∧ out.key = key ∧ ExampleControl.belongs s.authority out.receipt = true := by
  simp [release,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,more⟩ := ok
  split at more <;> try contradiction
  simp [Option.bind_eq_some_iff] at more
  obtain ⟨_,_,_,_,rest⟩ := more
  split at rest <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨_,_,out,⟨v,proof⟩,⟨_,_,_,_,_,yes⟩,eq⟩ := rest
  exact ⟨out,v,proof,eq,yes⟩

structure Result where
  revision : ByteArray
  buildId : ByteArray
  binding : Binding

def replay (d : PrefixExample.Digest) (verify : Verify) (x : ProofInputs) : Option Result := do
  let auth ← ExampleControl.project d verify x.control x.commands
  let s := context d verify x auth
  guard (PrefixExample.check d (some auth.repo) 0 none x.repo && x.repo.all fresh)
  let [qual,admit,land,dispatch,settle,pub,later] := x.repo | none
  let event ← RepoEvent.singleton auth.repo 2 land
  let i ← ExampleLanding.parse auth.repo event
  let view ← authorize s i
  let _ ← qualification s x.qualification i qual
  let buildId ← release s i dispatch settle pub
  let entry ← RepoEvent.singleton auth.repo 10 qual
  let q ← QualificationRecords.fields auth.repo entry.payload
  let b ← ExampleQueue.admission s i view q admit later x.queue
  return ⟨i.revision,buildId,b⟩

theorem chain (ok : replay d verify x = some y) :
    ∃ auth, ExampleControl.project d verify x.control x.commands = some auth ∧
      PrefixExample.Chain d (some auth.repo) 0 none x.repo ∧
      ∀ row ∈ x.repo, fresh row = true := by
  simp [replay,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨a,project,⟨repo,all⟩,_⟩ := ok
  exact ⟨a,project,PrefixExample.contiguous.mp repo,all⟩

theorem combined (ok : replay d verify x = some y) :
    ∃ auth, ExampleControl.project d verify x.control x.commands = some auth ∧
    let s := context d verify x auth
    ∃ qual admit land dispatch settle pub later e i view q,
      x.repo = [qual,admit,land,dispatch,settle,pub,later] ∧
      RepoEvent.singleton auth.repo 2 land = some e ∧ ExampleLanding.parse auth.repo e = some i ∧
      authorize s i = some view ∧ i.revision = y.revision ∧
      (∃ t, qualification s x.qualification i qual = some t) ∧
      release s i dispatch settle pub = some y.buildId ∧
      ExampleQueue.admission s i view q admit later x.queue = some y.binding := by
  simp [replay,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨a,project,_,more⟩ := ok
  refine ⟨a,project,?_⟩
  split at more <;> try contradiction
  rename_i eq
  simp [Option.bind_eq_some_iff] at more
  obtain ⟨_,event,_,item,_,auth,qualified,_,published,_,_,_,_,_,queue,rfl⟩ := more
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,eq,event,item,auth,rfl,qualified,published,queue⟩

#print axioms retained
#print axioms chain
#print axioms combined
end Wvn.ExampleReplay
