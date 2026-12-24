import RpcWire
/- sharded WIRE-CHK-04, sharded WIRE-REP-09..10, sharded WIRE-REL-01.
   Retention is a requirement of the consumer. It cannot be inferred
   from the Check's strictness or repeatability. -/
namespace Wvn.AsyncDispatch
open WireCbor WireSettlement

inductive Rule where
  | published
  | retainFirst
  deriving DecidableEq

def skip (rule : Rule) (required pureJob : Bool) :=
  pureJob && !(rule == .retainFirst && required)

def lease (rule : Rule) (required pureJob : Bool) (atIndex : Nat) :=
  if skip rule required pureJob then Data.null else .nat atIndex

def retained (o : Origin) (n : Nat) (settlement : Data) : Data → Bool
  | .nat i => JobEntryWire.closes o i n settlement && match settlement with
    | .array [_,.nat 0,record] => JobEntryWire.retained record
    | _ => false
  | _ => false

theorem preceding (saved : retained o after s dispatch = true) :
    ∃ n r, dispatch = .nat n ∧ n < after ∧ s = .array [o.wire,.nat 0,r] ∧
      JobEntryWire.retained r = true := by
  unfold retained at saved
  split at saved
  · obtain ⟨closes,ok⟩ := Bool.and_eq_true_iff.mp saved
    split at ok
    · obtain ⟨earlier,eq,_⟩ := JobEntryWire.exactOrigin closes
      exact ⟨_,_,rfl,earlier,by rw [eq],ok⟩
    · contradiction
  · contradiction

theorem excludes (ok : RpcWire.bundle (.array [.nat 1,j,d,t,b,p,scope,spec,taint,expires,e]) = true)
    (bound : origin j = some o) (pureJob : CheckWire.pureCheck o.kind spec = true)
    (after : Nat) (settlement : Data) : retained o after settlement d = false := by
  obtain ⟨x,parsed,_,_,ord⟩ := RpcWire.dispatch ok
  have eq := Option.some.inj (parsed.symm.trans bound)
  subst x
  rw [ord.mpr pureJob]
  rfl

-- Even perfect receipts cannot promote an otherwise healthy one-Check
-- release using the null dispatch ordinal.
def promote (required : List Nat) (saved satisfied : Nat → Bool) :=
  required.all (fun c => saved c && satisfied c)

theorem stuck (hit : check ∈ checks) (noneSaved : saved check = false) :
    promote checks saved satisfied = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have h := List.all_eq_true.mp yes _ hit
  simp [noneSaved] at h

theorem literal (o : Origin) (idx after : Nat) (s : Data) :
    retained o after s (lease .published true true idx) = false := by rfl

theorem ordinary (pureJob : Bool) (n : Nat) :
    lease .retainFirst false pureJob n = lease .published false pureJob n := by
  simp [lease,skip]

theorem mandatory (k : Bool) (i : Nat) : lease .retainFirst true k i = .nat i := by
  simp [lease,skip]

theorem repair (matchOrigin : JobEntryWire.closes o before after (.array [job,.nat 0,record]) = true)
    (assets : JobEntryWire.retained record = true) (pureJob : Bool) :
    retained o after (.array [job,.nat 0,record]) (lease .retainFirst true pureJob before) = true := by
  simp [mandatory,retained,matchOrigin,assets]

def compare (required : Bool) (before after : Nat) (job spec s : Data) : Option (List Bool) := do
  let o ← origin job
  guard (o.valid && CheckWire.spec spec)
  let pureJob := CheckWire.pureCheck o.kind spec
  let eval := fun r => retained o after s (lease r required pureJob before)
  return [pureJob,eval .published,eval .retainFirst]

#print axioms preceding
#print axioms excludes
#print axioms stuck
#print axioms literal
#print axioms ordinary
#print axioms mandatory
#print axioms repair
end Wvn.AsyncDispatch
