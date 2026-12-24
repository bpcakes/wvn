import FiniteGraph
import DelegationCut
import CallerEvidence

/- PS-PROJ-03. Independent Safe successor relation. Each edge carries
   the action number in Work order and the full destination state. -/
namespace Wvn.IdentityTokenGraph
open FiniteGraph

structure State where
  alice : Nat
  bob : Nat
  activeKey : Nat
  parentKnown : Nat
  revoked : Nat
  runner : Nat
  delayed : Nat
  child : Nat
  receipt : Nat
  attenuated : Nat
  issuerLive : Nat

def encode (s : State) : Row :=
  [s.alice, s.bob, s.activeKey, s.parentKnown, s.revoked, s.runner, s.delayed, s.child, s.receipt, s.attenuated, s.issuerLive]

def decode : Row → Option State
  | [alice, bob, activeKey, parentKnown, revoked, runner, delayed, child, receipt, attenuated, issuerLive] => some ⟨alice, bob, activeKey, parentKnown, revoked, runner, delayed, child, receipt, attenuated, issuerLive⟩
  | _ => none

theorem roundtrip (s : State) : decode (encode s) = some s := rfl

theorem injective (eq : encode a = encode b) : a = b := by
  have h := congrArg decode eq
  simpa only [roundtrip, Option.some.injEq] using h

def edge (n : Nat) (s : State) : Row := n :: encode s

def start (known tight : Nat) : State := ⟨1,0,1,known,0,1,0,0,0,tight,1⟩
def initial : Rows := [encode (start 0 0), encode (start 1 0),encode (start 0 1),encode (start 1 1)]

def authorize (s : State) :=
  let resolve := if s.parentKnown == 1 then GrantAncestry.lookup else fun _ => none
  let denials := if s.revoked == 1 then [GrantAncestry.root.id] else []
  let grants := if s.attenuated == 1 then [["src","file"]] else [[]]
  s.issuerLive == 1 && DelegationCut.below grants [["src"]] && GrantAncestry.permit resolve denials 100 "acme" GrantAncestry.middle

def bobRotation := PrincipalKeys.rotate ⟨2,.human,[1]⟩ ⟨2,2,some 2,some 1,true⟩ [] [1]

theorem active : bobRotation = some (⟨2,.human,[2]⟩,[2,1]) := by decide

def coframe :=
  CallerEvidence.pair (CallerEvidence.access (fun _ => some "issuer") [CallerEvidence.grant 1])

theorem disjoint : coframe = false := CallerEvidence.ownerOmission.2

def moves (s : State) : Rows :=
  let approved := s.activeKey == 1 && s.bob == 1
  (if s.alice == 1 then
    if s.bob == 0 then [edge 0 {s with bob := 1}]
    else [edge 1 {s with alice := 0}] else []) ++
  (if s.activeKey == 1 && bobRotation.isSome then [edge 2 {s with activeKey := 2}] else []) ++
  (if s.runner == 1 then [edge 3 {s with runner := 0}] else []) ++
  (if s.revoked == 0 then [edge 4 {s with revoked := 1}] else []) ++
  (if s.delayed == 0 then
    if approved then [edge 5 {s with delayed := 1}] else [edge 6 {s with delayed := 2}] else []) ++
  (if s.child == 0 then
    if authorize s then [edge 7 {s with child := 1}] else [edge 8 {s with child := 2}] else []) ++
  (if s.receipt == 0 then [edge 9 {s with receipt := 2-s.runner}] else []) ++
  (if s.issuerLive == 1 then [edge 10 {s with issuerLive := 0, child := if coframe && s.child == 0 && authorize s then 3 else s.child}] else [])

def model : Model := ⟨initial, fun row => (decode row).map moves⟩

theorem onState (s : State) : model.next (encode s) = some (moves s) := rfl

#print axioms roundtrip
#print axioms injective
#print axioms active
#print axioms disjoint
#print axioms onState

end Wvn.IdentityTokenGraph
