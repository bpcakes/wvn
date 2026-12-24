import RootProjection
import PolicyWire
import Sponsor
import SubmitTree
/- sharded MUT-POL-01. Approval in one Repository at the authority cut
   that grants the approver role. The selected role is held by the actor.
   Ready checks and a direct, clean Revision are required separately. -/
namespace Wvn.ReviewGrant
open WireCbor WireAtoms Capabilities

structure Person where
  actor : String
  kind : PrincipalKind
  sponsor : String
  runtime : Option Agent
  thread : String

def person : Data → Option Person
  | .array [.text a,.nat k,.text s,r,_,.text t,_,_] => do
    return ⟨a,← TokenWire.principal k,s,← TokenWire.runtime r,t⟩
  | _ => none

def holder (c : TokenWire.Claims) : Person := ⟨c.actor,c.kind,c.sponsor,c.agent,c.thread⟩

def record (p : Person) : Provenance :=
  ⟨name p.actor,name p.sponsor,p.runtime,none,name p.thread,0,none⟩

def verified (auth : TokenWire.Live) (rule : Sponsor.Rules) (p : Person) :=
  auth.sponsored p.actor p.sponsor &&
    decide (auth.registry (name p.sponsor) = some p.kind ∧
      (p.runtime = none → p.kind = .Human ∧ p.actor = p.sponsor) ∧
      (rule.humanOnly = true → p.kind = .Human))

def independent (auth : TokenWire.Live) (rule : Sponsor.Rules) (a b : Person) :=
  verified auth rule a && verified auth rule b &&
    decide (a.actor ≠ b.actor ∧ a.thread ≠ b.thread ∧
      (rule.independent = true → a.sponsor ≠ b.sponsor))

theorem eligible (ok : verified auth rule p = true) :
    Sponsor.eligible auth.registry rule (record p) := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨⟨_,ok.2.1,fun h => ⟨(ok.2.2.1 h).1,congrArg name (ok.2.2.1 h).2⟩⟩,
    fun h => (ok.2.2.2 h) ▸ ok.2.1⟩

theorem separate (ok : independent auth rule a b = true) :
    Sponsor.IndependentReview auth.registry rule (record a) (record b) := by
  simp only [independent,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨eligible ok.1.1,eligible ok.1.2,
    fun same => ok.2.2.1 (names _ _ same.symm),fun same => ok.2.1 (names _ _ same.symm),
    fun required same => ok.2.2.2 required (names _ _ same.symm)⟩

structure Cut where
  db : RootProjection.State
  denied : List Revocation.Subject
  store : TreeReader.Store
  repo : String
  change : String
  heads : List ByteArray
  ready : Bool
  requiredRole : Nat
  rule : Sponsor.Rules
  now : Nat

def auth (s : Cut) := RootProjection.live s.db s.denied

def role (s : Cut) (p : Person) :=
  decide (s.requiredRole < 6 ∧
    ((if s.requiredRole = 0 then none else some (name s.repo)),name p.actor,s.requiredRole) ∈ s.db.roles)

structure Review where
  repo : String
  change : String
  approved : ByteArray
  tree : ByteArray
  base : Option ByteArray
  actor : String
  sponsor : String
  kind : PrincipalKind
  thread : String
  atTime : Nat

def parse (raw : ByteArray) : Option Review := do
  let d ← ProtocolCbor.read raw
  guard (PolicyWire.approval d)
  let .array [_,.text repo,.text change,.bytes rev,.bytes t,b,.text a,.text root,.nat k,
    .text thread,.nat now] := d | none
  return ⟨repo,change,rev,t,← CommitWire.parent b,a,root,← TokenWire.principal k,thread,now⟩

def expected (s : Cut) (r : Review) (c : TokenWire.Claims) :=
  s.ready && role s (holder c) && TokenWire.grantsVerb c.verbs .approve &&
    decide (s.heads = [r.approved] ∧ s.change = r.change ∧ s.repo = r.repo ∧ r.atTime = s.now ∧
      c.repo = r.repo ∧ c.actor = r.actor ∧ c.thread = r.thread ∧
      c.sponsor = r.sponsor ∧ c.kind = r.kind)

def baseTree (s : Cut) : Data → Option (Option ByteArray)
  | .null => some none
  | .bytes rev => some <$> SubmitTree.rootOf s.store s.repo rev
  | _ => none

def author (s : Cut) (r : Review) : Option Person := do
  let raw ← s.store.get r.approved
  guard (RevisionWire.binds s.store.digest r.repo r.approved raw)
  let .array [_,_,.text change,b,_,_,.bytes tree,_,_,_,p,.nat created] ← ProtocolCbor.read raw | none
  guard (change = r.change ∧ tree = r.tree ∧ created ≤ r.atTime ∧ baseTree s b = some r.base)
  let full ← TreeReader.read s.store tree
  guard (!full.node.conflict)
  person p

def issue (s : Cut) (verify : TokenWire.Verify) (token approval : ByteArray) : Option Review := do
  let c ← RootProjection.accept verify s.db s.denied s.now token
  let r ← parse approval
  guard (expected s r c)
  let p ← author s r
  guard (independent (auth s) s.rule p (holder c))
  return r

theorem admission (ok : issue s verify token raw = some r) :
    parse raw = some r ∧ ∃ c a,
      RootProjection.accept verify s.db s.denied s.now token = some c ∧
      expected s r c = true ∧ author s r = some a ∧
      Sponsor.IndependentReview (auth s).registry s.rule (record a) (record (holder c)) := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,granted,_,approved,good,p,known,checked,rfl⟩ := ok
  exact ⟨approved,_,_,granted,good,known,separate checked⟩

theorem binding (ok : issue s verify token raw = some r) :
    s.heads = [r.approved] ∧ s.change = r.change ∧ s.repo = r.repo ∧ r.atTime = s.now ∧
    s.ready = true ∧ ∃ c, RootProjection.accept verify s.db s.denied s.now token = some c ∧
      role s (holder c) = true ∧ TokenWire.grantsVerb c.verbs .approve = true ∧
      c.repo = r.repo ∧ c.actor = r.actor ∧ c.thread = r.thread ∧
      c.sponsor = r.sponsor ∧ c.kind = r.kind := by
  obtain ⟨_,c,_,granted,facts,_⟩ := admission ok
  simp only [expected,Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨⟨⟨ready,h⟩,verb⟩,head,change,repo,time,rest⟩ := facts
  exact ⟨head,change,repo,time,ready,_,granted,h,verb,rest⟩

theorem clean (approved : issue s verify token raw = some r) :
    ∃ header view, s.store.get r.approved = some header ∧
      RevisionWire.binds s.store.digest r.repo r.approved header = true ∧
      TreeReader.read s.store r.tree = some view ∧ view.node.conflict = false := by
  obtain ⟨_,_,p,_,_,found,_⟩ := admission approved
  simp [author,guard,Option.bind_eq_some_iff] at found
  obtain ⟨header,h,b,d,_,tail⟩ := found
  split at tail <;> try contradiction
  simp [Option.bind_eq_some_iff] at tail
  obtain ⟨⟨_,eq,_,_⟩,view,tree,noconflict,_⟩ := tail
  exact ⟨header,view,h,b,eq ▸ tree,noconflict⟩

-- LandedRevisionItem retains the actor, Sponsor and timestamp. It has
-- no field for the approver thread. Equality of those retained fields
-- cannot recover the independent-thread predicate after an install.
def retained (r : Review) :=
  (r.repo,r.change,r.approved,r.tree,r.base,r.actor,r.sponsor,r.kind,r.atTime)

theorem threadGap (r : Review) (other : String) (different : other ≠ r.thread) :
    retained r = retained {r with thread := other} ∧
    ¬∃ f : _ → String, ∀ rev : Review, f (retained rev) = rev.thread := by
  refine ⟨rfl,?_⟩
  rintro ⟨f,ok⟩
  have wrong := ok {r with thread := other}
  exact different (wrong.symm.trans (ok r))

#print axioms eligible
#print axioms separate
#print axioms admission
#print axioms binding
#print axioms clean
#print axioms threadGap
end Wvn.ReviewGrant
