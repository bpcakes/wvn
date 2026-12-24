import CompanionRecords
import PublicationCut
import TrainOracle

/- PS-MUT-LOG-02, PS-MUT-PUB-01, PS-MUT-GC-01. The resolver, external
   verification results, affected path set and histories are test inputs.
   These functions check the proposed state rules on those inputs. -/
namespace Wvn.ContentOracle
open OracleArgs OracleCbor
open GrantAncestry

def tokenId (v : Value) : Option TokenId := do
  let bs ← bytes v
  guard (bs.size = 16)
  return bs.data.toList

def text (v : Value) := do WireCbor.utf8 (← bytes v)
def path (v : Value) := do RepoPath.normalized (← bytes v)
def rule (v : Value) : Option (List String) := do
  return (← optional path v).getD []

def token : Value → Option Token
  | .array [id,parent,.flag verified,.nat start,.nat ends,repos,.flag canRead] =>
    return ⟨← tokenId id,← optional tokenId parent,"",.human,[],verified,start,ends,
      ← vector text repos,canRead⟩
  | _ => none

def resolve (xs : List Token) : Resolver :=
  fun i => xs.find? (fun t => t.id == i)

def change : Value → Option PublicationHeads.Offer
  | .array [e,p,.nat r,.flag reconcile] => return ⟨← numbers e,← numbers p,r,reconcile⟩
  | _ => none

def event : Value → Option (Nat × PackLifecycle.Event)
  | .array [.nat t,.nat 0,.nat expiry] => some (t,.reserve expiry)
  | .array [.nat t,.nat 1] => some (t,.put)
  | .array [.nat t,.nat 2] => some (t,.publish)
  | .array [.nat t,.nat 3,.nat epoch] => some (t,.retire epoch)
  | .array [.nat t,.nat 4,.nat a,pin] => return (t,.writeIntent a (← optional nat pin))
  | .array [.nat t,.nat 5,.nat a,.nat b] => some (t,.provider a b)
  | .array [.nat t,.nat 6] => some (t,.crash)
  | _ => none

def phase : PackLifecycle.Phase → Value
  | .fresh => .nat 0
  | .reserved .. => .nat 1
  | .staged .. => .nat 2
  | .active => .nat 3
  | .retired .. => .nat 4
  | .deleting .. => .nat 5
  | .done .. => .nat 6

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 227,[.nat k,.bytes raw] => return .flag (← CompanionRecords.probe k raw)
  | 228,[claims,prior,revoked,.nat now,repo] => do
    let x ← token claims
    let xs ← vector token prior
    let denied ← vector tokenId revoked
    let r ← text repo
    let distinct := decide ((x::xs).map Token.id).Nodup
    return .flag (distinct && permit (resolve xs) denied now r x)
  | 229,[allows,denies,edited] => do
    let lanes : RepositoryAccess.Lanes := ⟨← vector rule allows,← vector rule denies⟩
    return .flag (RepositoryAccess.mutates (← vector path edited) lanes)
  | 230,[xs] => do
    let some v := LogReplay.replay PublicationHeads.step PublicationHeads.initial
      (← vector change xs) | return .null
    return .array [TrainOracle.natList v.heads,TrainOracle.natList v.evolog]
  | 231,[.nat p,active,.nat signer,add,revoke,.flag ok,admins,history] => do
    let k : PrincipalKeys.Principal := ⟨p,.human,← numbers active⟩
    let r : PrincipalKeys.Rotation := ⟨p,signer,← optional nat add,← optional nat revoke,ok⟩
    let a ← numbers admins
    let h ← numbers history
    guard (PrincipalKeys.good k ∧ k.active ⊆ h)
    let some (result,h') := PrincipalKeys.rotate k r a h | return .null
    return .array [TrainOracle.natList result.active, TrainOracle.natList h']
  | 232,[live,votes] => return .flag (PrincipalKeys.quorum (← numbers live) (← numbers votes))
  | 233,[events] => do
    let xs ← vector event events
    return ((LogReplay.replay PackLifecycle.step .fresh xs).map phase).getD .null
  | _,_ => none

theorem typed (ok : compute 227 [.nat k,.bytes raw] = some (.flag true)) :
    CompanionRecords.probe k raw = some true := by
  simp [compute,Option.bind_eq_some_iff] at ok
  exact ok

theorem stopped : compute 233 [.array [.array [.nat 1,.nat 2]]] = some .null := by rfl
theorem doubleSeat : compute 232 [.array [.nat 1,.nat 2],.array [.nat 1,.nat 1]] =
    some (.flag false) := by rfl

#print axioms typed
#print axioms stopped
#print axioms doubleSeat

end Wvn.ContentOracle
