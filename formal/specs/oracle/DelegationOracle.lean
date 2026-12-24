import DelegationCut
import EvidenceOracle
import ContentOracle
/- Root-first signed ancestor evidence. The input state is the
   authenticated view at the decision prefix, including the live issuers.
   A permission check alone never counts as a delegated signature. -/
namespace Wvn.DelegationOracle
open OracleArgs OracleCbor
open DelegationCut

def grant (x : Value) : Option DelegatedGrant.Grant := do
  let r ← EvidenceOracle.request x
  let g ← DelegatedGrant.read (MixedOracle.primitive [r.primitive]) (EvidenceOracle.verify r.call)
    r.vk r.sig r.body
  guard (g.issuer = r.kid)
  return g

def root : Value → Option (String × Nat)
  | .array [s,.nat kind] => do return (← ContentOracle.text s,kind)
  | _ => none

def setting : Value → Option (String × ByteArray × Nat)
  | .array [s,.bytes bs,.nat alg] => do
    guard (bs.size = 32 ∧ 1 ≤ alg ∧ alg ≤ 3)
    return (← ContentOracle.text s,bs,alg)
  | _ => none

def attach (rows : List Value) (bs : ByteArray) : Option (List DelegatedGrant.Grant) := do
  let .array xs ← RecordCbor.decode bs | none
  let gs ← rows.mapM grant
  DelegatedGrant.attach gs xs

def principal : Value → Option (String × Nat × String)
  | .array [who,.nat kind,owner] => do
    guard (kind ≤ 2)
    return (← ContentOracle.text who,kind,← ContentOracle.text owner)
  | _ => none

def cut : Value → Option Snapshot
  | .array [.nat now,issuers,sponsors,revoked,holders,seeds,points,registry,denied] => do
    let keys ← vector setting seeds
    let obs ← vector MixedOracle.observation points
    guard (MixedOracle.coherent obs ∧ (keys.map Prod.fst).Nodup)
    guard (now < LogBounds.M)
    let enrolled ← vector principal registry
    let live ← vector root sponsors
    let names ← vector ContentOracle.text denied
    guard ((enrolled.map Prod.fst).Nodup ∧ live.all (fun a => decide ((a.1,a.2,a.1) ∈ enrolled)))
    return ⟨now,← vector LookupOracle.target issuers,live,← vector ContentOracle.tokenId revoked,
      ← vector LookupOracle.target holders,keys,MixedOracle.primitive obs,enrolled,names⟩
  | _ => none

def action : Value → Option Request
  | .array [a,s,.nat kind,.nat i,repo,paths] => do
    return ⟨← ContentOracle.text a,← ContentOracle.text s,kind,i,
      ← ContentOracle.text repo,← vector ContentOracle.path paths⟩
  | _ => none

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 239,[prefixView,request,.array rows,.bytes rules] => do
    let s ← cut prefixView
    let q ← action request
    return .flag (decide (rows.length ≤ 9) && (attach rows rules).any (approve s q))
  | _,_ => none

theorem observed (ok : grant request = some g) :
    ∃ r, EvidenceOracle.request request = some r ∧ g.issuer = r.kid ∧
      DelegatedGrant.read (MixedOracle.primitive [r.primitive]) (EvidenceOracle.verify r.call)
        r.vk r.sig r.body = some g := by
  simp [grant,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨r,read,verified,link⟩ := ok
  exact ⟨r,read,link,verified⟩

theorem typed (ok : compute 239 [prefixView,request,.array rows,.bytes rules] = some (.flag true)) :
    ∃ s q chain, cut prefixView = some s ∧ action request = some q ∧
      attach rows rules = some chain ∧ approve s q chain = true := by
  simp [compute,Option.bind_eq_some_iff,Option.any_eq_true] at ok
  obtain ⟨s,a,q,b,_,gs,c,d⟩ := ok
  exact ⟨s,q,gs,a,b,c,d⟩

#print axioms observed
#print axioms typed

end Wvn.DelegationOracle
