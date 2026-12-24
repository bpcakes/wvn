import FootprintWire
import ApprovalAuthority

/- PS-MUT-00, PS-WIRE-TOK-01..02. This selector runs after wire
   validation and authorization. It reads the actual CallerAuth or
   SignedApproval, using the pre-frame identity registry. CallerAuth and approval
   read the roles from the permission matrix at the relevant cut. -/
namespace Wvn.SlotAuthority
open FrameIndependence (Key Access)
open FootprintWire (Compact)
open WireCbor (Data)
open SequenceWire (Digest)
open CallerEvidence (actorReads)

structure Admission where
  repo : String
  branch : String
  change : String
  group : Option String
  sponsor : Option String
  credentials : List Key
  deriving DecidableEq

structure Index where
  admissions : List Admission := []
  writer : Option String := none
  qualifications : List ((String × Key) × List Key) := []
  issuers : List (Digest × String) := []
  receipts : List ((String × Compact) × List Key) := []
  origins : List ((String × Compact) × List Key) := []
  tracks : List ((String × String) × String) := []
  external : List ((String × String × Nat) × Compact) := []

def owners (s : Index) : CallerEvidence.Registry := fun d => s.issuers.lookup d

structure Step where
  uses : Access
  effect : Index → Index := id

def plain (r w : List Key) : Step := { uses := ⟨r,w⟩ }

def add (a b : Step) : Step :=
  ⟨⟨a.uses.reads ++ b.uses.reads,a.uses.writes ++ b.uses.writes⟩,b.effect ∘ a.effect⟩

def hexId (d : Data) : Option Compact := (Digest.read d).map CheckedFrame.key

def roleReads (r : Option String) (p : String) : List Key :=
  .role none p 0 :: match r with
    | none => []
    | some repo => [0,1,2,3,4,5].map (Key.role (some repo) p)

def authority (r : Option String) (p : String) := actorReads p ++ roleReads r p

def grant : Data → Option DelegatedGrant.Grant
  | .array [.bytes raw,_] => DelegatedGrant.extract raw
  | _ => none

def chain (s : Index) (rows : List Data) : Option (List Key) := do
  let gs ← rows.mapM grant
  return CallerEvidence.access (owners s) gs

def keyReads (s : Index) (r : String) (op : Nat) (a sponsor : String) : Data → Option (List Key)
  | .array [.nat 0,.array [k,_]] => return RoleMatrix.reads r a op ++ CallerEvidence.direct a (← Digest.read k)
  | .array [.nat 1,.array [.array xs,_,_]] => return RoleMatrix.reads r sponsor op ++ actorReads sponsor ++ (← chain s xs)
  | .array [.nat 2,.array []] => some []
  | _ => none

def client (s : Index) (r : String) (op : Nat) (fields : List Data) : Option Step := do
  let [auth,_,.text token,.text sponsor,.text actor] := fields.reverse.take 5 | none
  return plain (← keyReads s r op actor sponsor auth) [.idem (some r) actor token]

def signerKeys (s : Index) : Data → Option (List Key)
  | .array [.nat 0,k] => return [.globalKey (← hexId k)]
  | .array [.nat 1,.array [.array xs,_]] => chain s xs
  | _ => none

def approval (s : Index) (r : String) (op : Nat) : Data → Option (ApprovalAuthority.Record × List Key)
  | .array [.bytes raw,auth,_] => do
    let a ← ApprovalAuthority.parse (← RecordCbor.decode raw)
    guard (a.repo = r)
    return (a,(actorReads a.sponsor ++ RoleMatrix.reads r a.sponsor op) ++ (← signerKeys s auth))
  | _ => none

def command (r : Option String) (tag : Nat) : Data → Option (Step × Data)
  | .array [.bytes raw,k,_] => do
    let .array [_,_,.text p,.text token,_,_,.array [.nat t,payload]] ← RecordCbor.decode raw
      | none
    guard (t = tag)
    let reads := .globalKey (← hexId k) :: authority r p
    return (plain reads [.idem r p token],payload)
  | _ => none

theorem roleDependency (range : n ∈ RoleMatrix.required op) :
    Key.role (some r) p n ∈ actorReads p ++ RoleMatrix.reads r p op :=
  List.mem_append_right _ (RoleMatrix.localRole range)

theorem approvalReads (parsed : approval s r op row = some (a,ks))
    (range : n ∈ RoleMatrix.required op) : Key.role (some r) a.sponsor n ∈ ks := by
  unfold approval at parsed
  split at parsed
  · simp [guard,Option.bind_eq_some_iff] at parsed
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := parsed
    exact List.mem_append_right _ (List.mem_append_left _ (RoleMatrix.localRole range))
  · contradiction

theorem noCoGrant (parsed : approval s r op row = some (a,ks)) (range : n ∈ RoleMatrix.required op)
    (present : ∀ k ∈ ks, k ∈ x.reads)
    (grantWrite : Key.role (some r) a.sponsor n ∈ y.writes) :
    FrameIndependence.admit [y,x] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact FrameIndependence.pairConflict ok grantWrite (Or.inl (present _ (approvalReads parsed range)))

theorem issuerRead (parsed : chain s xs = some ks) (here : row ∈ xs)
    (good : grant row = some g) (resolved : owners s g.issuer = some who) :
    Key.keyOwner 1 who ∈ ks := by
  simp only [chain,bind,pure,Option.bind_eq_some_iff] at parsed
  obtain ⟨gs,read,result⟩ := parsed
  cases Option.some.inj result
  obtain ⟨v,m,e⟩ := EvidenceClosure.allInputs read here
  rw [good] at e
  cases e
  exact CallerEvidence.included m (Or.inr (by simp [CallerEvidence.ownerReads,resolved]))

theorem called (hs : client s r op fields = some step) :
    ∃ actor sponsor tok auth req, fields.reverse.take 5 =
      [auth,req,.text tok,.text sponsor,.text actor] ∧
      keyReads s r op actor sponsor auth = some step.uses.reads ∧
      step.uses.writes = [.idem (some r) actor tok] := by
  unfold client at hs
  split at hs
  · rename_i auth req tok sponsor actor form
    simp [Option.bind_eq_some_iff] at hs
    obtain ⟨ks,parsed,rfl⟩ := hs
    exact ⟨actor,sponsor,tok,auth,req,form,parsed,rfl⟩
  · contradiction

#print axioms roleDependency
#print axioms approvalReads
#print axioms noCoGrant
#print axioms issuerRead
#print axioms called

end Wvn.SlotAuthority
