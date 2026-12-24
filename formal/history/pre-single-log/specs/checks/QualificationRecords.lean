import CheckProjection
import JobEntryWire
/- sharded WIRE-REP-11 and sharded MUT-CHK-04. Decode the three independent
   outcomes, check their IDs, and bind the negative fixture to a
   separately retained execution. Pack custody is checked separately.
   All three signers are re-evaluated at the decision cut. -/
namespace Wvn.QualificationRecords
open WireCbor WireSettlement ReceiptWire

structure Request where
  repo : String
  check : String
  spec : ByteArray
  platform : String
  tier : Nat
  tree : ByteArray
  strictId : ByteArray
  parityId : ByteArray
  negativeId : ByteArray
  fixture : ByteArray
  diagnostic : String

def fields (repo : String) (d : Data) : Option Request := do
  guard (JobEntryWire.payload 10 d)
  let .array [.text check,.bytes spec,.text platform,.nat tier,_,.bytes tree,.bytes strict,
              .bytes parity,.bytes negative,.bytes fixture,.text diagnostic,_,_,_,_,_] := d | none
  return ⟨repo,check,spec,platform,tier,tree,strict,parity,negative,fixture,diagnostic⟩

abbrev Digest := CheckProjection.Digest

def positive (d : Digest) (v : Verify) (id wire : ByteArray) : Option Receipt := do
  let doc ← ProtocolCbor.read wire
  let .array [.bytes raw,_] := doc | none
  guard (d (preimage .receipt raw) = id)
  ReceiptWire.signed v doc

theorem positiveBound {id : ByteArray} (yes : positive d v id wire = some r) :
    ∃ raw sig, ProtocolCbor.Canonical wire (envelope raw sig) ∧ ReceiptWire.read raw = some r ∧
      id = d (preimage .receipt raw) ∧ v r.signer (preimage .receipt raw) sig = true := by
  simp [positive,Option.bind_eq_some_iff] at yes
  obtain ⟨value,read,ok⟩ := yes
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨h,inner⟩ := ok
    obtain ⟨raw,sig,exact,body,_,proof⟩ := signedExact.mp inner
    cases exact
    exact ⟨_,_,ProtocolCbor.exact.mp read,body,h.symm,proof⟩
  · contradiction

def negative (d : Digest) (v : Verify) (id wire : ByteArray) : Option Report := do
  let (r,raw,sig) ← WireSettlement.signed wire
  guard (d (preimage .settlement raw) = id ∧ v r.origin.signer (preimage .settlement raw) sig = true ∧
    r.clean = true ∧ r.complete = true ∧ r.failureClass = 0)
  return r

theorem negativeBound {id : ByteArray} (yes : negative d v id wire = some r) :
    0 < r.exitCode ∧ r.clean = true ∧ r.complete = true ∧ r.failureClass = 0 ∧
    ∃ raw sig, ProtocolCbor.Canonical wire (envelope raw sig) ∧ parse raw = some r ∧
      id = d (preimage .settlement raw) ∧ v r.origin.signer (preimage .settlement raw) sig = true := by
  simp [negative,Option.bind_eq_some_iff,guard] at yes
  obtain ⟨r,raw,sig,outer,⟨hash,proof,clean,complete,kind⟩,rfl⟩ := yes
  obtain ⟨valid,_,body⟩ := unwrap.mp outer
  exact ⟨(fieldsOf body).2.2.1,clean,complete,kind,raw,sig,ProtocolCbor.exact.mp valid,body,hash.symm,proof⟩

structure Issuance where
  negativeJob : Origin
  spec : ByteArray
  fixture : ByteArray

structure Triple where
  strict : Receipt
  parity : Receipt
  driver : Report

def belongs (q : Request) (r : Receipt) :=
  decide (r.repo = q.repo ∧ r.check = q.check ∧ r.spec = q.spec ∧ r.platform = q.platform ∧
    r.assurance = q.tier ∧ r.tree = q.tree)

def contains (needle input : List Char) : Bool :=
  (List.range (input.length+1)).any fun i => needle.isPrefixOf (input.drop i)

theorem found (ok : contains n x = true) : ∃ a b, x = a ++ n ++ b := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨b,h⟩ := List.isPrefixOf_iff_prefix.mp hit
  exact ⟨x.take i,b,by rw [List.append_assoc,h,List.take_append_drop]⟩

def evidence (q : Request) (issued : Issuance) (minimum : Nat) (tests : Bool) (x : Triple) :=
  belongs q x.strict && belongs q x.parity &&
  decide (x.strict.strict = true ∧ x.parity.strict = false ∧ minimum ≤ x.strict.tests ∧
    (tests = true → 0 < x.strict.tests) ∧ x.driver.origin = issued.negativeJob ∧
    x.driver.origin.kind = 0 ∧ x.driver.origin.key = q.check ∧ x.driver.origin.repo = q.repo ∧
    issued.fixture = q.fixture ∧ issued.spec = q.spec) &&
  contains q.diagnostic.toList x.driver.diagnostic.toList

theorem sameTree (ok : evidence q i n t x = true) :
    x.strict.tree = x.parity.tree ∧ x.parity.tree = q.tree ∧ x.strict.spec = x.parity.spec ∧
    x.strict.strict = true ∧ x.parity.strict = false ∧ n ≤ x.strict.tests ∧
    (t = true → 0 < x.strict.tests) ∧ x.driver.origin = i.negativeJob ∧
    i.fixture = q.fixture ∧ i.spec = q.spec ∧ contains q.diagnostic.toList x.driver.diagnostic.toList = true := by
  simp only [evidence,belongs,Bool.and_eq_true,decide_eq_true_eq] at ok
  grind

structure Cut where
  enrolled : List ByteArray
  denied : List ByteArray
  epoch : Nat
  strictGen : Nat
  parityGen : Nat

def signers (x : Triple) := [x.strict.signer,x.parity.signer,x.driver.origin.signer]

def active (s : Cut) (x : Triple) :=
  (signers x).all (fun k => decide (WireAtoms.octets k ∈ s.enrolled.map WireAtoms.octets ∧
    WireAtoms.octets k ∉ s.denied.map WireAtoms.octets)) &&
  decide (s.epoch < JournalFrame.maxSQL ∧ s.strictGen < JournalFrame.maxSQL-s.epoch ∧
    s.parityGen < JournalFrame.maxSQL-s.epoch ∧ x.strict.taint = s.epoch+s.strictGen ∧
    x.parity.taint = s.epoch+s.parityGen)

theorem revoke (member : k ∈ signers x) (no : k ∈ s.denied) :
    active s x = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  exact (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp allowed).1 k member)).2 (List.mem_map_of_mem no)

theorem retraction (before : active s x = true)
    (changed : s.epoch+s.strictGen < u.epoch+u.strictGen ∨
      s.epoch+s.parityGen < u.epoch+u.parityGen) :
    active u x = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [active,Bool.and_eq_true,decide_eq_true_eq] at before yes
  omega

def collect (d : Digest) (v1 v2 vn : Verify) (q : Request)
    (strict parity neg : ByteArray) : Option Triple :=
  return ⟨← positive d v1 q.strictId strict,← positive d v2 q.parityId parity,
    ← negative d vn q.negativeId neg⟩

theorem required (ok : collect d u v z q a b c = some x) :
    positive d u q.strictId a = some x.strict ∧ positive d v q.parityId b = some x.parity ∧
    negative d z q.negativeId c = some x.driver := by
  simp [collect,Option.bind_eq_some_iff] at ok
  obtain ⟨_,strict,_,parity,_,driver,rfl⟩ := ok
  exact ⟨strict,parity,driver⟩

#print axioms positiveBound
#print axioms negativeBound
#print axioms found
#print axioms sameTree
#print axioms revoke
#print axioms retraction
#print axioms required
end Wvn.QualificationRecords
