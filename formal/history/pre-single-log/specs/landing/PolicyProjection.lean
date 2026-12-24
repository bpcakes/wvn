import PolicyDecision
import PolicyWire
import WireAtoms
/- sharded WIRE-POL-02 and sharded MUT-POL-02. Compute the PolicyDecision
   projection from fully assigned fields. The three resolved branch
   lists are explicit, pending a BranchPolicyEntry wire schema.
   Do not assume a digest uniquely describes a policy delta. -/
namespace Wvn.PolicyProjection
open WireCbor WireAtoms PolicyDecision

structure Rule where
  check : String
  entry : ByteArray
  withoutAge : ByteArray
  age : Option Nat

def rule : Data × Data → Option Rule
  | (.text key,.array [spec,platform,tier,variants,envs,age,minimum]) => do
    let d := Data.array [spec,platform,tier,variants,envs,age,minimum]
    let facts ← PolicyWire.entry d
    let normalized := Data.array [spec,platform,tier,variants,envs,.null,minimum]
    return ⟨key,← encodeAt 16 d,← encodeAt 16 normalized,facts.age⟩
  | _ => none

def projectRule (r : Rule) : Definition :=
  ⟨name r.check,octets r.withoutAge,r.age⟩

theorem sameBody (ok : (projectRule x).id = (projectRule y).id)
    (same : (projectRule x).body = (projectRule y).body) :
    x.check = y.check ∧ x.withoutAge = y.withoutAge :=
  ⟨names _ _ ok,bytes _ _ same⟩

structure Policy where
  raw : ByteArray
  other : ByteArray
  roles : List Nat
  threshold : Nat
  checks : List Rule

def read (raw : ByteArray) : Option Policy := do
  let d ← ProtocolCbor.read raw
  guard (PolicyWire.config d = .complete)
  let .array [.nat 1,roles,.nat threshold,c,p,.map entries,g,b,t,e,r,x] := d | none
  let other ← encodeAt 16 (.array [.nat 1,roles,.nat threshold,c,p,.map [],g,b,t,e,r,x])
  return ⟨raw,other,← PolicyWire.listOf PolicyWire.integer roles,threshold,← entries.mapM rule⟩

theorem assigned (ok : read raw = some p) :
    ∃ d, ProtocolCbor.Canonical raw d ∧ PolicyWire.config d = .complete := by
  unfold read at ok
  cases h : ProtocolCbor.read raw with
  | none => simp [h] at ok
  | some d =>
    refine ⟨d,ProtocolCbor.exact.mp h,?_⟩
    by_cases valid : PolicyWire.config d = .complete
    · exact valid
    · simp [valid,h,guard,failure] at ok

structure Lists where
  ready : List String
  landing : List String
  advisory : List String
  deriving DecidableEq

def find (p : Policy) (k : String) := p.checks.find? fun r => decide (r.check = k)

theorem selected (ok : find p k = some r) : r ∈ p.checks ∧ r.check = k := by
  unfold find at ok
  have found := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok,of_decide_eq_true found⟩

def resolve (p : Policy) (xs : List String) : Option (List Definition) := do
  guard (xs.Pairwise (fun a b => a.toUTF8.toList < b.toUTF8.toList))
  return (← xs.mapM (find p)).map projectRule

def view (p : Policy) (xs : Lists) (driver : ByteArray) : Option Config := do
  return ⟨p.roles,p.threshold,octets driver,octets p.other,p.checks.map projectRule,
    ← resolve p xs.ready,← resolve p xs.landing,← resolve p xs.advisory⟩

structure Input where
  policy : ByteArray
  lists : Lists
  driver : ByteArray

def config (x : Input) : Option Config := do view (← read x.policy) x.lists x.driver

def changed (a b : Input) :=
  decide (a.policy ≠ b.policy ∨ a.lists ≠ b.lists ∨ a.driver ≠ b.driver)

def authorize (a b : Input) (window : Nat) (owner : Bool) : Option Bool := do
  let old ← config a
  let now ← config b
  return decide (0 < window ∧ window ≤ 64) && (!changed a b || decide (window = 1)) &&
    (allowed old now || owner)

theorem guarded (ok : authorize a b n owner = some true) :
    0 < n ∧ n ≤ 64 ∧ (changed a b = true → n = 1) ∧
    ∃ x y, config a = some x ∧ config b = some y ∧
      (PolicyCut.noWeaker (policy x) (policy y) ∨ owner = true) := by
  simp [authorize,Option.bind_eq_some_iff,exactPolicy] at ok
  obtain ⟨x,old,y,newer,⟨⟨pos,cap⟩,solo⟩,yes⟩ := ok
  refine ⟨pos,cap,?_,x,y,old,newer,yes⟩
  intro diff
  simpa [diff] using solo

theorem ownerRequired (ok : authorize a b n owner = some true)
    (left : config a = some x) (right : config b = some y)
    (bad : allowed x y = false) : owner = true := by
  obtain ⟨_,_,_,x',y',one,two,rule⟩ := guarded ok
  cases Option.some.inj (one.symm.trans left)
  cases Option.some.inj (two.symm.trans right)
  exact rule.resolve_left (fun h => Bool.false_ne_true (bad.symm.trans ((exactPolicy _ _).mpr h)))

#print axioms sameBody
#print axioms assigned
#print axioms selected
#print axioms guarded
#print axioms ownerRequired
end Wvn.PolicyProjection
