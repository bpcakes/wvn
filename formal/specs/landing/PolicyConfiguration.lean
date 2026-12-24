import ReceiptRule
import RecordEquality

/- PS-WIRE-POL-02. All other fields stay byte-equivalent during one
   monotone edit. A branch duty, a tighter age and no change are
   separate cases. Compiled policies are never inferred from
   a passing Receipt. This pass consumes the actual canonical CBOR. -/
namespace Wvn.PolicyConfiguration
open WireCbor (Data)
open SequenceWire (Digest)
open ReceiptRule (Policy)
open EvidenceClosure (Reader opened)

abbrev MapRows := List (Data × Data)

structure Check where
  id : String
  spec : Digest
  platform : String
  assurance : Nat
  variants : List String
  approved : List Digest
  age : Option Nat
  minimum : Option Nat
  deriving DecidableEq

structure Config where
  others : Data
  checks : List Check
  generators : MapRows
  branches : MapRows
  tracks : MapRows
  roles : List Nat
  quorum : Nat

def str : Data → Option String
  | .text n => some n
  | _ => none

def number : Data → Option Nat
  | .nat n => some n
  | _ => none

def opt : Data → Option (Option Nat)
  | .nat n => some (some n)
  | .null => some none
  | _ => none

def check : Data × Data → Option Check
  | (.text id,.array [spec,.text p,.nat a,.array vs,.array es,age,min]) =>
    return ⟨id,← Digest.read spec,p,a,← vs.mapM str,← es.mapM Digest.read,← opt age,← opt min⟩
  | _ => none

def parse : Data → Option Config
  | .array [v,.array os,.nat n,p,l,.map cs,.map gs,.map bs,.map rs,ds,ex] => do
    let checks ← cs.mapM check
    guard ((checks.map Check.id).Nodup)
    return ⟨.array [v,.array os,.nat n,p,l,.map gs,.map rs,ds,ex],checks,
      gs,bs,rs,← os.mapM number,n⟩
  | _ => none

def read (raw : ByteArray) : Option Config := do
  let value ← RecordCbor.decode raw
  guard (CompanionRecords.policy value)
  parse value

def choose (c : Config) (id : String) := c.checks.find? fun a => a.id == id

def lookup (xs : MapRows) (id : String) : Option Data :=
  (xs.find? fun pair => decide (str pair.1 = some id)).map Prod.snd

def branchChecks : Data → Option (List String)
  | .array [_,_,_,_,_,_,_,_,.array ready,.array landing,_] => (ready ++ landing).mapM str
  | _ => none

def trackChecks : Data → Option (List String)
  | .array [_,.text build,.array ids,_] => return build :: (← ids.mapM str)
  | _ => none

def generatorChecks : Data → Option (List String)
  | .array [_,.text id,_,_] => some [id]
  | _ => none

def refs (xs : MapRows) (f : Data → Option (List String)) : Option (List String) := do
  let rows ← xs.mapM fun pair => f pair.2
  return rows.flatten

def obligations (c : Config) : Option (List String) := do
  return (← refs c.branches branchChecks) ++ (← refs c.tracks trackChecks) ++
    (← refs c.generators generatorChecks)

def linked (c : Config) :=
  (obligations c).any fun names => names.all fun name => (choose c name).isSome

def ofCheck (repo : String) (k : Check) (bs : ByteArray) : Policy :=
  ⟨⟨repo,k.id,k.spec,k.platform,k.assurance⟩,bs,k.variants,k.approved,k.minimum,k.age⟩

def policyAt (r : Reader) (repo : String) (policy : Digest) (id : String) :
    Option Policy := do
  let cfg ← read (← opened r policy 13)
  let k ← choose cfg id
  let spec ← opened r k.spec 11
  let p := ofCheck repo k spec
  let _ ← ReceiptRule.configured r.hash p
  return p

def tighter (a b : Check) :=
  decide ({a with age := b.age} = b) &&
    b.age.any fun n => a.age.all (n < ·)

def keep (a b : List Check) := a.all (fun c => decide (c ∈ b))
def changed (a b : List Check) := a.filter (fun c => decide (c ∉ b))

def edit (a b : List Check) :=
  if a.length+1 = b.length then keep a b
  else if a.length = b.length then
    match changed a b, changed b a with
    | [],[] => true
    | [x],[y] => tighter x y
    | _,_ => false
  else false

structure Branch where
  fixedFields : Data
  ready : List String
  landing : List String

def branch : Data → Option Branch
  | .array [e,l,n,m,k,roles,hr,isep,.array ready,.array required,carry] => do
    return ⟨.array [e,l,n,m,k,roles,hr,isep,carry],← ready.mapM str,← required.mapM str⟩
  | _ => none

def grown (old new : List String) :=
  decide (old.length ≤ new.length ∧ new.length ≤ old.length+1) &&
    old.all (fun s => decide (s ∈ new))

def extra (old new : List String) := new.filter (fun s => decide (s ∉ old))

def newNames (a b : Branch) := extra a.ready b.ready ++ extra a.landing b.landing

def inserted (a b : Branch) : Option String := do
  guard (RecordEquality.same 32 a.fixedFields b.fixedFields)
  guard (grown a.ready b.ready && grown a.landing b.landing)
  let name ← (newNames a b).head?
  guard ((newNames a b).all fun s => decide (name = s))
  return name

def compareOne (pair : (Data × Data) × (Data × Data)) : Option (Option String) := do
  let ((key,before),(newKey,after)) := pair
  guard (RecordEquality.same 32 key newKey)
  if RecordEquality.same 32 before after then return none
  let a ← branch before
  let b ← branch after
  return some (← inserted a b)

-- Both input maps are in canonical CBOR order with unique keys.
def updates (a b : Config) : Option (List String) := do
  guard (a.branches.length = b.branches.length)
  return (← (a.branches.zip b.branches).mapM compareOne).filterMap id

def branchRule (a b : Config) : Bool :=
  match updates a b with
  | some [] => a.checks.length == b.checks.length
  | some [name] =>
    keep a.checks b.checks && (choose b name).isSome &&
      (changed b.checks a.checks).all fun c => c.id == name
  | _ => false

-- Equality needs no owner vote. A new definition alone cannot earn the
-- exception. Its ID must be the one newly required on the changed branch.
def exception (a b : Config) :=
  RecordEquality.same 32 a.others b.others && (edit a.checks b.checks && branchRule a b)

theorem decoded (ok : read bs = some c) :
    ∃ x, RecordCbor.decode bs = some x ∧ CompanionRecords.policy x = true ∧ parse x = some c := by
  simpa [read,guard,Option.bind_eq_some_iff] using ok

variable {id : String}
theorem exactName (ok : choose c id = some a) : a ∈ c.checks ∧ a.id = id :=
  ⟨List.mem_of_find?_eq_some ok, by simpa [choose] using List.find?_some ok⟩

theorem resolved (ok : linked c = true) (h : obligations c = some ids) (m : k ∈ ids) :
    ∃ a ∈ c.checks, a.id = k := by
  simp only [linked,h,Option.any_some,List.all_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨x,hit⟩ := ok k m
  exact ⟨x,exactName hit⟩

theorem bound (ok : policyAt r repo d id = some p) :
    ∃ raw cfg k bs, opened r d 13 = some raw ∧ read raw = some cfg ∧
      choose cfg id = some k ∧ opened r k.spec 11 = some bs ∧ p = ofCheck repo k bs ∧
      p.key.repo = repo ∧ p.key.checkId = id ∧ (ReceiptRule.configured r.hash p).isSome := by
  simp [policyAt,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,src,cfg,read,k,selected,bs,opened,loaded,rfl⟩ := ok
  exact ⟨_,_,_,_,src,read,selected,opened,rfl,rfl,(exactName selected).2,
    Option.isSome_iff_exists.mpr loaded⟩

theorem oneField (ok : tighter a b = true) :
    {a with age := b.age} = b ∧ ∃ n, b.age = some n ∧ ∀ prior, a.age = some prior → n < prior := by
  simp [tighter,Option.any_eq_true,Option.all_eq_true] at ok
  exact ok

theorem outside (ok : exception a b = true) : a.others = b.others :=
  RecordEquality.equal (Bool.and_eq_true_iff.mp ok).1

theorem add (ok : edit xs ys = true) (more : xs.length < ys.length) :
    xs.length+1 = ys.length ∧ ∀ c ∈ xs, c ∈ ys := by
  unfold edit at ok
  split at ok
  · simp [keep] at ok
    exact ⟨by assumption,ok⟩
  · rw [if_neg (by omega)] at ok
    contradiction

theorem stable (ok : edit xs ys = true) (old : c ∈ xs) (missing : c ∉ ys) :
    changed xs ys = [c] ∧ ∃ d, changed ys xs = [d] ∧ tighter c d = true := by
  have membership : c ∈ changed xs ys := by simp [changed,old,missing]
  unfold edit at ok
  split at ok
  · have inBoth := of_decide_eq_true (List.all_eq_true.mp ok c old)
    contradiction
  split at ok
  · split at ok
    · simp_all
    · rename_i x y left right
      rw [left] at membership
      obtain rfl := List.mem_singleton.mp membership
      exact ⟨left,y,right,ok⟩
    · contradiction
  · contradiction

#print axioms decoded
#print axioms exactName
#print axioms resolved
#print axioms bound
#print axioms oneField
#print axioms outside
#print axioms add
#print axioms stable

end Wvn.PolicyConfiguration
