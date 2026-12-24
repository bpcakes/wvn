import EnvironmentMatch
import CheckDecision

/- PS-MUT-CHK-01. Concrete candidate for the eleven conditions. The
   first includes ReceiptCut's two signatures, both Packs and the
   canonical success flags. The historical prefix supplies the live
   signer grants, qualification set, policy constraints and scope roots.
   Do not derive those facts from the record that requests reuse. -/
namespace Wvn.ReceiptRule
open WireCbor (Data)
open ReceiptBytes (Claim Slot)
open EvidenceClosure (Reader)
open ReceiptCut (Entry)
open SequenceWire (Digest)
open SignatureBinding (Verify)
open EntryMerkle (Hash evaluate)
open LogBounds (M counterSum)

structure Identity where
  repo : String
  checkId : String
  spec : Digest
  platform : String
  assurance : Nat
  deriving DecidableEq

structure Enrollment where
  repo : String
  runner : String
  signer : Digest
  platform : String
  assurance : Nat
  deriving DecidableEq

structure Policy where
  key : Identity
  specBytes : ByteArray
  variants : List String
  environments : List Digest
  minimum : Option Nat
  age : Option Nat

structure Snapshot where
  now : Nat
  candidate : Digest
  scope : Digest
  base : Digest
  baseScope : Digest
  repoGen : Nat
  scopeGen : Nat
  live : List Enrollment
  qualified : List Identity

structure Spec where
  name : String
  strict : Bool
  relative : Bool
  minimum : Nat

def minimum : Data → Option Nat
  | .null => some 0
  | .nat n => some n
  | _ => none

def parse : Data → Option Spec
  | .array [_,.text name,_,.flag strict,.flag rel,_,_,_,_,n,_] =>
    return ⟨name,strict,rel,← minimum n⟩
  | _ => none

def configured (hash : Hash) (p : Policy) : Option Spec := do
  let value ← RecordCbor.decode p.specBytes
  guard (SignedRecords.spec value)
  let spec ← parse value
  guard (spec.name = p.key.checkId ∧
    evaluate hash p.key.spec.alg (MemberInput.message "wvn-check-spec-v1" p.specBytes) = some p.key.spec)
  return spec

def environment (hash : Hash) (c : Claim) (env : ByteArray) :=
  (RecordCbor.decode env).any SignedRecords.environment &&
    decide (evaluate hash c.env.alg (MemberInput.message "wvn-env-fp-v1" env) = some c.env)

def base (spec : Spec) (cut : Snapshot) :=
  if spec.relative then some (if cut.candidate = cut.base then cut.scope else cut.baseScope) else none

def enrolled (item : Slot) (c : Claim) : Enrollment :=
  ⟨c.repo,item.runner,c.signer,c.platform,c.assurance⟩

def factorsFor (expected : Option Digest) (r : Reader) (p : Policy) (s : Snapshot) (spec : Spec)
    (env : ByteArray) (item : Slot) (c : Claim) : List Bool :=
  [decide (max spec.minimum (p.minimum.getD 0) ≤ c.discovered),
   decide (enrolled item c ∈ s.live),
   decide (c.repo = p.key.repo ∧ c.checkId = p.key.checkId ∧ c.spec = p.key.spec ∧ c.upstream = expected),
   decide (c.assurance = p.key.assurance ∧ c.platform = p.key.platform ∧ c.variant ∈ p.variants),
   decide (c.strict = spec.strict),
   decide (c.scope = s.scope),
   decide (c.base = base spec s),
   decide (counterSum s.repoGen s.scopeGen = some c.generation),
   EnvironmentMatch.accepted r p.environments c.env && environment r.hash c env,
   decide (c.settled ≤ s.now) && CheckDecision.under (s.now - c.settled) p.age,
   decide (c.root = s.candidate ∨ (spec.strict = true ∧ p.key ∈ s.qualified))]

def EligibleFor (expected : Option Digest) (r : Reader) (p : Policy) (s : Snapshot) (spec : Spec)
    (env : ByteArray) (item : Slot) (c : Claim) :=
  max spec.minimum (p.minimum.getD 0) ≤ c.discovered ∧
  enrolled item c ∈ s.live ∧
  (c.repo = p.key.repo ∧ c.checkId = p.key.checkId ∧ c.spec = p.key.spec ∧ c.upstream = expected) ∧
  (c.assurance = p.key.assurance ∧ c.platform = p.key.platform ∧ c.variant ∈ p.variants) ∧
  c.strict = spec.strict ∧ c.scope = s.scope ∧ c.base = base spec s ∧
  (s.repoGen + s.scopeGen < M ∧ c.generation = s.repoGen + s.scopeGen) ∧
  (EnvironmentMatch.accepted r p.environments c.env = true ∧ environment r.hash c env = true) ∧
  (c.settled ≤ s.now ∧ ∀ cap, p.age = some cap → s.now - c.settled ≤ cap) ∧
  (c.root = s.candidate ∨ (spec.strict = true ∧ p.key ∈ s.qualified))

abbrev factors := factorsFor none
abbrev Eligible := EligibleFor none

def permits (r : Reader) (p : Policy) (s : Snapshot) (env : ByteArray)
    (item : Slot) (c : Claim) :=
  (configured r.hash p).any fun spec => (factors r p s spec env item c).all id

def reuse (r : Reader) (verify : Verify) (p : Policy) (s : Snapshot) (env : ByteArray)
    (e : Entry) :=
  decide (e.recorded ≤ s.now ∧ s.now < M) &&
    (ReceiptCut.checked r verify e).any (fun row => permits r p s env row.1 row.2)

variable {hash : Hash} {verify : Verify}

theorem count : (factors r p s spec env item c).length = 11 := rfl

theorem boundEleven :
    (factorsFor u r p s spec env item c).all id = true ↔
      EligibleFor u r p s spec env item c := by
  simp only [factorsFor,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,id_eq,
    decide_eq_true_eq,LogBounds.taintExact,CheckDecision.underIff,EligibleFor]

theorem eleven : (factors r p s spec env item c).all id = true ↔
    Eligible r p s spec env item c := boundEleven

theorem sameRow :
    reuse r verify p s env e = true ↔
    (e.recorded ≤ s.now ∧ s.now < M) ∧ ∃ item c spec,
      ReceiptCut.checked r verify e = some (item,c) ∧ configured r.hash p = some spec ∧
      Eligible r p s spec env item c := by
  simp only [reuse,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,permits,eleven,
    Prod.exists]
  grind

theorem binding (hit : configured hash p = some spec) :
    spec.name = p.key.checkId ∧
    hash p.key.spec.alg (MemberInput.message "wvn-check-spec-v1" p.specBytes) = some p.key.spec.bytes ∧
    ∃ value, RecordCbor.decode p.specBytes = some value ∧ SignedRecords.spec value = true ∧
      parse value = some spec := by
  simp [configured,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨value,decoded,shape,parsed,name,auth⟩ := hit
  exact ⟨name,(EntryMerkle.observed auth).2.1,_,decoded,shape,parsed⟩

theorem ownCheck (ok : Eligible r p s spec env item c) :
    c.upstream = none := ok.2.2.1.2.2.2

theorem crossTree (ok : Eligible r p s spec env item c) (other : c.root ≠ s.candidate) :
    c.strict = true ∧ p.key ∈ s.qualified ∧ c.scope = s.scope ∧ c.base = base spec s := by
  obtain ⟨_,_,_,_,strict,scope,b,_,_,_,same⟩ := ok
  obtain ⟨yes,live⟩ := same.resolve_left other
  exact ⟨strict.trans yes,live,scope,b⟩

theorem taintBound (ok : Eligible r p s spec env item c) :
    c.generation = s.repoGen + s.scopeGen ∧ c.generation < M := by
  obtain ⟨_,_,_,_,_,_,_,⟨lim,eq⟩,_⟩ := ok
  exact ⟨eq,eq.symm ▸ lim⟩

theorem revoke (absent : ∀ a ∈ s.live, a.signer ≠ c.signer) :
    ¬ Eligible r p s spec env item c := fun ok => absent _ ok.2.1 rfl

-- Includes all configured drivers, even for an otherwise valid signed
-- Receipt. A supplied hash or a previous qualification cannot override
-- path separation and Unicode spelling in this CheckSpec.
theorem safeDrivers (yes : reuse r verify p s env e = true)
    (bytes : RecordCbor.decode p.specBytes =
      some (.array [v,k,a,strict,relative,git,dup,.map drivers,rules,n,f])) :
    ∃ keys ps, drivers.mapM (SignedRecords.mapRow SignedRecords.driver) = some keys ∧
      (SignedRecords.rawKeys keys).Pairwise (fun a b => a.toList < b.toList) ∧
      (SignedRecords.rawKeys keys).mapM RepoPath.normalized = some ps ∧
      RepoPath.safeSet ps ∧ (SignedRecords.rawKeys keys).Perm keys := by
  obtain ⟨_,_,_,_,_,configuredHere,_⟩ := sameRow.mp yes
  obtain ⟨_,_,_,decoded,shape,_⟩ := binding configuredHere
  cases Option.some.inj (bytes.symm.trans decoded)
  exact SignedRecords.acceptedMap (SignedRecords.drivers shape)

#print axioms count
#print axioms boundEleven
#print axioms eleven
#print axioms sameRow
#print axioms binding
#print axioms ownCheck
#print axioms crossTree
#print axioms taintBound
#print axioms revoke
#print axioms safeDrivers

end Wvn.ReceiptRule
