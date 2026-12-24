import FrameAdmission
/- sharded PROJ-01. The auxiliary view uses a test-only CBOR schema.
   It is supplied separately and never concatenated with frame bytes. -/
namespace Wvn.FrameArgs
open WireCbor WireAtoms FrameAdmission FrameKeys

def identifier : Data → Option Nat
  | .text id => if WireFields.scopedName id then some (name id) else none
  | _ => none

def repositoryId : Data → Option Nat
  | .text r => if WireFields.identifier true r then some (name r) else none
  | _ => none

def digest : Data → Option Nat
  | .bytes bs => if bs.size = 32 then some (octets bs) else none
  | _ => none

def qualify : Data → Option (Nat × Nat × Nat × Nat)
  | .array [id,spec,platform,.nat tier] => do
    guard (tier ≤ 1)
    return (← identifier id,← digest spec,← repositoryId platform,tier)
  | _ => none

def caller : Data → Option Caller
  | .array [a,s,.bytes t,i] => do
    guard (t.size = 16)
    return ⟨← repositoryId a,← repositoryId s,octets t,← digest i⟩
  | _ => none

def optionalCaller : Data → Option (Option Caller)
  | .null => some none
  | x => return some (← caller x)

def context : Data → Option Context
  | .array [.nat 3,g] => return .caller (← caller g)
  | .array [.nat 4,.flag active] => some (.beginSponsor active)
  | .array [.nat 5,g,d] => return .dispatch (← optionalCaller g) (← digest d)
  | .array [.nat 6,g] => return .settle (← optionalCaller g)
  | .array [.nat 7,g,a,b,c,d,e] => do
    return .qualify (← caller g) (← digest a) (← digest b) (← digest c) (← digest d) (← digest e)
  | .array [.nat 8,g,k] => return .publish (← caller g) (← digest k)
  | .null => some .plain
  | .array [.nat 0] => some .repoAdmin
  | .array [.nat 1,r] => return .signerRepo (← repositoryId r)
  | .array [.nat 2,.array sponsors,.array signers,.array scopes,.array quals,.bytes tok,iss] => do
    guard (0 < sponsors.length ∧ tok.size = 16)
    return .landing (← sponsors.mapM repositoryId) (← signers.mapM digest)
      (← scopes.mapM digest) (← quals.mapM qualify) (octets tok) (← digest iss)
  | _ => none

def evidence : Data → Option FrameAdmission.Evidence
  | .array [.nat checked,.flag qualified,e] => return ⟨checked,qualified,← context e⟩
  | _ => none

def history : Data → Option Extra
  | .array [.nat 0,id] => return .globalId (← repositoryId id)
  | .array [.nat 1,k] => return .globalKey (← digest k)
  | .array [.nat 2,.nat n] => if WireFields.positive n then some (.op n) else none
  | .array [.nat 3,a,.text i] => return .reply (← repositoryId a) (name i)
  | .array [.nat 5,.text e,.nat n] => do
    guard (0 < e.toUTF8.size ∧ e.toUTF8.size ≤ 256 ∧ WireFields.positive n = true)
    return .format1 (name e) n
  | .array [.nat 6,.text r] => if WireFields.ulid r then some (.release (name r)) else none
  | .array [.nat 4,a,.text i] => return .admin (← repositoryId a) (name i)
  | _ => none

def decode : Data → Option (View × List FrameAdmission.Evidence)
  | .array [.array roster,.nat cursor,.nat current,.nat floor,.nat ceiling,.flag recovery,
        .nat pending,.array hints,previous,.array ledger,.flag offline] => do
    let ids ← roster.mapM repositoryId
    guard (ids.Nodup ∧ hints.length ≤ 32 ∧ FrameWire.previous cursor previous = true)
    let last := match previous with | .bytes bs => some bs | _ => none
    return (⟨ids,cursor,current,floor,ceiling,recovery,pending,last,← ledger.mapM history,offline⟩,← hints.mapM evidence)
  | _ => none

def run (raw aux : ByteArray) : Option (Bool × Bool) := do
  let (view,hints) ← decode (← ProtocolCbor.read aux)
  decideFrame view hints raw

theorem accepted (ok : run raw aux = some (literal,true)) :
    FrameWire.accept raw = true ∧ literal = true := by
  simp [run,Option.bind_eq_some_iff] at ok
  obtain ⟨d,_,v,xs,_,result⟩ := ok
  exact ⟨(stronger result).2.1,(stronger result).1⟩

theorem missingAuth : context (.array [.nat 2,.array [],.array a,.array b,.array c,.bytes token,issuer]) = none := by
  simp [context,guard]

#print axioms accepted
#print axioms missingAuth
end Wvn.FrameArgs
