import ReceiptCut

/- PS-MUT-CHK-01 condition 3. Exact membership is still sufficient.
   For a different fingerprint, compare one complete approved row with
   this receipt, both opened on the same live pack cut. The map order
   is canonical CBOR. Only the two erase salts are deliberately ignored. -/
namespace Wvn.EnvironmentMatch
open EvidenceClosure (Reader opened)
open WireCbor (Data)
open SequenceWire (Digest)
open RecordCbor (decode)

structure Profile where
  argv : List String
  toolchain : Digest
  sandbox : Digest
  fixtures : List (String × Digest)
  deriving DecidableEq

structure Fields where
  profile : Profile
  variables : List (String × String)
  deriving DecidableEq

def text : Data → Option String
  | .text t => some t
  | _ => none

def fixture : Data → Option (String × Digest)
  | .array [.text name,d] => return (name,← Digest.read d)
  | _ => none

def variables (r : Reader) (key : Digest) : Option (List (String × String)) := do
  guard (ReceiptCut.envMap r key)
  let .array [_,_,.map pairs] ← decode (← opened r key 3) | none
  pairs.mapM (fun (k,v) => return (← text k,← text v))

def descriptor (raw : ByteArray) : Option (Profile × Digest) := do
  let value ← decode raw
  guard (SignedRecords.environment value)
  let .array [_,.array args,ref,tool,image,.array tests] := value | none
  return (⟨← args.mapM text,← Digest.read tool,← Digest.read image,
    ← tests.mapM fixture⟩,← Digest.read ref)

def extract (r : Reader) (raw : ByteArray) : Option Fields := do
  let (profile,key) ← descriptor raw
  return ⟨profile,← variables r key⟩

def expand (r : Reader) (id : Digest) : Option Fields :=
  (opened r id 12).bind (extract r)

def accepted (r : Reader) (allowed : List Digest) (id : Digest) :=
  decide (id ∈ allowed) || (expand r id).any fun got =>
    allowed.any fun key => decide (key.alg = id.alg ∧ expand r key = some got)

variable {id : Digest}

theorem iffApproved : accepted r allowed id = true ↔ id ∈ allowed ∨
    ∃ got, expand r id = some got ∧
      ∃ key ∈ allowed, key.alg = id.alg ∧ expand r key = some got := by
  simp [accepted,Option.any_eq_true]

theorem sameRecord (ok : accepted r allowed id = true) (different : id ∉ allowed) :
    ∃ key ∈ allowed, ∃ actual approved, opened r id 12 = some actual ∧
      opened r key 12 = some approved ∧ key.alg = id.alg ∧
      ∃ fields, extract r actual = some fields ∧ extract r approved = some fields := by
  obtain ⟨f,a,k,m,alg,b⟩ := (iffApproved.mp ok).resolve_left different
  obtain ⟨v,x,y⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨u,i,j⟩ := Option.bind_eq_some_iff.mp b
  exact ⟨k,m,v,u,x,i,alg,f,y,j⟩

theorem clear (ok : variables r key = some env) :
    key ∉ r.removed ∧ ∃ raw version salt pairs,
      opened r key 3 = some raw ∧ decode raw = some (.array [version,salt,.map pairs]) ∧
      pairs ≠ [] ∧ pairs.mapM (fun (k,v) => return (← text k,← text v)) = some env := by
  simp [variables,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨clean,bs,read,v,parse,mapped⟩ := ok
  obtain ⟨raw,version,salt,rows,open',_,decode',_,ne,_⟩ := ReceiptCut.authorizedMap clean
  rw [read] at open'
  cases open'
  rw [parse] at decode'
  cases decode'
  refine ⟨?_,bs,_,_,_,read,parse,ne,mapped⟩
  simp [opened,EvidenceClosure.footprint,guard,Option.bind_eq_some_iff] at read
  grind

theorem mapRequired (ok : expand r d = some fields) :
    ∃ key, key ∉ r.removed ∧ variables r key = some fields.variables := by
  obtain ⟨raw,_,out⟩ := Option.bind_eq_some_iff.mp ok
  simp [extract,Option.bind_eq_some_iff] at out
  obtain ⟨_,k,_,_,read,rfl⟩ := out
  exact ⟨k,(clear read).1,read⟩

theorem redacted (absent : ∀ k, variables r k = none) (different : id ∉ allowed) :
    accepted r allowed id = false := by
  rw [Bool.eq_false_iff]
  intro ok
  obtain ⟨_,hit,_⟩ := (iffApproved.mp ok).resolve_left different
  obtain ⟨k,_,h⟩ := mapRequired hit
  rw [absent k] at h
  contradiction

#print axioms iffApproved
#print axioms sameRecord
#print axioms clear
#print axioms mapRequired
#print axioms redacted

end Wvn.EnvironmentMatch
