import QueueBook
import WorkAccess

/- PS-WIRE-LOG-05. The privacy boundary is one Repository. An admission
   opens just this member's nonce, plus the count and commitment. -/
namespace Wvn.QueueProjection
open WireCbor (Data)
open SequenceWire (Digest)

structure Group where
  id : String
  nonce : ByteArray
  count : Nat
  commit : Digest
  deriving DecidableEq

structure Row where
  repo : String
  branch : String
  change : String
  number : Nat
  expected : Digest
  parent : Option String
  group : Option Group
  deriving DecidableEq

def read (b : ByteArray) : Option Data := do
  let e ← RecordCbor.decode b
  let _ ← LogSchemas.inspect e
  return e

def groupSpec (alg : Nat) : Data → Option (Option Group)
  | .null => some none
  | .array [.text g,.bytes salt,.nat n,h] => do
    let d ← Digest.read h
    guard (salt.size = 32 ∧ 2 ≤ n ∧ n ≤ 16 ∧ d.alg = alg)
    return some ⟨g,salt,n,d⟩
  | _ => none

def enqueued (b : ByteArray) : Option Row := do
  let .array [.text r,.nat 16,.array (op::args)] ← read b | none
  let .array [.nat 0,.array [.nat n,.text br,.text c,d,p,g]] := op | none
  guard (QueueBook.callerOnly op args)
  let rev ← Digest.read d
  return ⟨r,br,c,n,rev,← SequenceWire.readString p,← groupSpec rev.alg g⟩

def localRows (r : String) (q : List Row) := q.filter (fun x => x.repo == r)
def binding (x : Row) := x.group.map Group.id
def occupied (q : List Row) (r g : String) :=
  q.any (fun x => x.repo == r && binding x == some g)
def same (x : Row) (r b c : String) :=
  x.repo == r && x.branch == b && x.change == c

def available (spent : List String) (q : List Row) (x : Row) :=
  (binding x).all (fun g => !spent.contains g && !occupied q x.repo g)

theorem dimensions (ok : groupSpec alg raw = some (some g)) :
    g.nonce.size = 32 ∧ 2 ≤ g.count ∧ g.count ≤ 16 ∧ g.commit.alg = alg := by
  unfold groupSpec at ok
  split at ok
  · cases ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,parts,rfl⟩ := ok
    exact parts
  · contradiction

theorem unspent (ok : available spent q x = true) (opened : binding x = some g) :
    g ∉ spent ∧ occupied q x.repo g = false := by
  simpa [available,opened] using ok

theorem unique (ok : available spent q x = true) (opened : binding x = some g)
    (m : y ∈ q) (sameId : binding y = some g) : y.repo ≠ x.repo := by
  intro eq
  have yes : occupied q x.repo g = true := List.any_eq_true.mpr ⟨y,m,by simp [eq,sameId]⟩
  exact Bool.false_ne_true ((unspent ok opened).2.symm.trans yes)

theorem localTest :
    occupied (localRows r q) r g = occupied q r g := by
  simp [occupied,localRows,List.any_filter]

#print axioms dimensions
#print axioms unspent
#print axioms unique
#print axioms localTest
end Wvn.QueueProjection
