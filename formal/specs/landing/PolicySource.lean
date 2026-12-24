import BonsaiCommit
/- PS-WIRE-POL-02. At Submit the trusted TOML front end returns all
   explicitly declared Check and branch fields in their typed wire form,
   together with its compiled bytes. Neither parser nor compiler executes
   on cold replay. Check the declarations independently of their compiler. -/
namespace Wvn.PolicySource
open WireCbor (Data)
open PolicyConfiguration (lookup)
open EvidenceClosure (Reader opened)
open SequenceWire (Digest)
open TreeSplice (Leaves)

def checks : List String := ["check_spec_digest","platform","assurance","variants",
  "approved_env_fingerprints","max_age_ms","min_discovered_tests"]

def branches : List String := ["auto_enqueue","auto_land","max_batch_size",
  "max_parallel_lanes","assurance","approver_roles","require_human_sponsor",
  "independent_sponsor_approval","ready_checks","landing_checks","carry_forward"]

def atField (doc : Data) (k : Nat) (id field : String) : Option Data := do
  let .array parts := doc | none
  let (col,names) ← match k with
    | 0 => some (5,checks)
    | 1 => some (7,branches)
    | _ => none
  let .map rows ← parts[col]? | none
  let .array fs ← lookup rows id | none
  guard (field ∈ names)
  return ← fs[names.idxOf field]?

def agreesOne (doc : Data) : Data → Bool
  | .array [.nat k,.text id,.text field,v] =>
    (atField doc k id field).any (RecordEquality.same 32 v)
  | _ => false

def agrees (raw : ByteArray) (settings : List Data) : Bool :=
  (PolicyConfiguration.read raw).any fun cfg =>
    PolicyConfiguration.linked cfg && (RecordCbor.decode raw).any fun doc =>
      settings.all (agreesOne doc)

def row (k : Nat) (id field : String) (v : Data) : Data :=
  .array [.nat k,.text id,.text field,v]

variable {id : String}

theorem exactField (ok : agrees raw settings = true)
    (parsed : RecordCbor.decode raw = some doc)
    (declared : row k id field value ∈ settings) : atField doc k id field = some value := by
  simp [agrees,parsed,Option.any_eq_true] at ok
  obtain ⟨_,_,_,all⟩ := ok
  have good := all _ declared
  simp [row,agreesOne,Option.any_eq_true] at good
  obtain ⟨x,hit,eq⟩ := good
  exact (RecordEquality.equal eq).symm ▸ hit

theorem rejects (parsed : RecordCbor.decode raw = some doc)
    (declared : row k id field value ∈ settings)
    (different : atField doc k id field ≠ some value) : agrees raw settings = false := by
  exact Bool.eq_false_iff.mpr (fun ok => different (exactField ok parsed declared))

theorem unique (ok : agrees raw settings = true)
    (x : row k id field a ∈ settings) (y : row k id field b ∈ settings) : a = b := by
  have h := ok
  simp only [agrees,Option.any_eq_true] at h
  obtain ⟨cfg,rd,_⟩ := h
  obtain ⟨_,parsed,_⟩ := PolicyConfiguration.decoded rd
  exact Option.some.inj ((exactField ok parsed x).symm.trans (exactField ok parsed y))

structure FrontEnd where
  source : Digest → Option ByteArray
  compile : ByteArray → Option (List Data × ByteArray)

-- Apply only to the nonempty source case. Absent source and BootstrapPolicy
-- are handled by BonsaiCommit.policy without invoking the front end.
def submit (f : FrontEnd) (r : Reader) (alg : Nat) (before after : Leaves) :
    Option Digest := do
  let some p ← BonsaiCommit.policy r alg before after | none
  let (some src,some _) ← BonsaiCommit.ids after | none
  let (settings,out) ← f.compile (← f.source src)
  guard (agrees out settings)
  guard (opened r p 13 = some out)
  return p

theorem installed (ok : submit f r alg before after = some p) :
    ∃ src d text settings bytes doc,
      BonsaiCommit.ids after = some (some src,some d) ∧ f.source src = some text ∧
      f.compile text = some (settings,bytes) ∧ opened r d 3 = some bytes ∧
      opened r p 13 = some bytes ∧ RecordCbor.decode bytes = some doc ∧
      ∀ k id name v, row k id name v ∈ settings → atField doc k id name = some v := by
  simp [submit,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨k,admitted,tail⟩ := ok
  cases k with
  | none => contradiction
  | some d =>
    obtain ⟨t,key,_,bs,cfg,paths,_,tree,idx,_,_,_,_,_,read,_⟩ :=
      BonsaiCommit.indexed admitted
    cases t with
    | none => simp [paths] at tail
    | some src =>
      simp [paths,idx,Option.bind_eq_some_iff] at tail
      obtain ⟨text,source,ds,out,compiled,yes,rfl,rfl⟩ := tail
      obtain ⟨doc,parsed,_⟩ := PolicyConfiguration.decoded read
      exact ⟨_,_,_,_,_,_,paths,source,compiled,tree,idx,parsed,
        fun _ _ _ _ h => exactField yes parsed h⟩

#print axioms exactField
#print axioms rejects
#print axioms unique
#print axioms installed

end Wvn.PolicySource
