import FrameKeys
import TokenWire
/- sharded MUT-COORD-01. The first result omits CallerGrantReads as a
   regression control. The second uses the selected Repository keys. -/
namespace Wvn.GrantFootprint
open WireCbor Footprints FrameKeys WireAtoms

structure Grant where
  sponsor : Nat
  token : Nat
  issuer : Nat

def subjects (g : Grant) := [Revocation.Subject.sponsor g.sponsor,.token g.token,.issuer g.issuer]
def key (s : Subject) : Key := .repo (.denial s)
def withGrant (g : Grant) (p : SetPair) : SetPair :=
  ⟨(subjects g).map key ++ p.reads,p.writes⟩

theorem fenced (uses : s ∈ subjects g) :
    ¬Independent (sync s) (withGrant g p) :=
  relied (k := key s) (by simp [key,sync]) (by
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s,uses,rfl⟩))

theorem sponsor (g : Grant) (p : SetPair) :
    unrelated (sync (.sponsor g.sponsor)) (withGrant g p) = false :=
  Bool.eq_false_iff.mpr fun ok => fenced (by simp [subjects]) (of_decide_eq_true ok)

theorem omission (a task event idem p : Nat) :
    unrelated (sync (.sponsor p)) (claim a task event idem).pair = true := by
  simp [unrelated,Independent,Avoid,touches,sync,claim,build,selector,clash,covers]

theorem issue (a seq idem p : Nat) :
    unrelated (sync (.sponsor p)) (sequence a seq idem).pair = true := by
  simp [unrelated,Independent,Avoid,touches,sync,sequence,build,selector,clash,covers]

theorem conflict (a task event idem : Nat) (g : Grant) :
    unrelated (sync (.sponsor g.sponsor)) (claim a task event idem).pair = true ∧
    unrelated (sync (.sponsor g.sponsor)) (withGrant g (claim a task event idem).pair) = false :=
  ⟨omission _ _ _ _ _,sponsor _ _⟩

-- A decision using a denied Sponsor and the corresponding denial
-- do not commute. Prefix checks in isolation are insufficient.
structure State where
  live : Bool
  taken : Bool
  deriving DecidableEq

def applyDenial (s : State) := {s with live := false}
def applyClaim (s : State) := {s with taken := s.taken || s.live}

theorem orderMatters :
    applyClaim (applyDenial ⟨true,false⟩) ≠ applyDenial (applyClaim ⟨true,false⟩) := by decide

def declaredSponsor : Nat → Data → Option String
  | 5,.array (_::_::.text s::_)
  | 7,.array (_::_::.text s::_) => some s
  | _,_ => none

def checkPair (caller : TokenWire.Claims) (raw : ByteArray) : Option (Bool × Bool) := do
  let v ← ProtocolCbor.read raw
  guard (FrameWire.frame v = true)
  let .array [_,.array [.nat 1,.text repo],_,_,_,_,.array
    [.array [.nat 0,.array [_,_,subjectValue]],.array [.nat t,body]]] := v | none
  let sub ← subject subjectValue
  let op ← coordinate t body
  guard (4 ≤ t ∧ t ≤ 7 ∧ caller.repo = repo)
  let .array (_::.text actor::_) := body | none
  let cmd : TokenWire.Command := if t = 4 then .seqAndLease else if t = 7 then .claimForce else .taskMutate
  guard (actor = caller.actor ∧ TokenWire.grantsVerb caller.verbs cmd = true)
  guard ((declaredSponsor t body).all (fun s => decide (s = caller.sponsor)) = true)
  let g : Grant := ⟨name caller.sponsor,octets caller.token,octets caller.issuer⟩
  let y ← repository t body (.caller ⟨name caller.actor,g.sponsor,g.token,g.issuer⟩)
  return (unrelated (sync sub) op.pair,unrelated (sync sub) y.pair)

theorem shape (ok : checkPair caller raw = some result) : FrameWire.accept raw = true := by
  unfold checkPair at ok
  obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  by_cases f : FrameWire.frame v = true
  · exact FrameWire.canonical.mpr ⟨v,ProtocolCbor.exact.mp h,f⟩
  · simp [guard,f,failure] at rest

#print axioms fenced
#print axioms sponsor
#print axioms omission
#print axioms issue
#print axioms conflict
#print axioms orderMatters
#print axioms shape
end Wvn.GrantFootprint
