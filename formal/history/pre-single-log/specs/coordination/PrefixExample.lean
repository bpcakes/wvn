import FrameWire
import WireSettlement
/- Necessary admission facts for sharded WIRE-VEC-01. The four-frame prefix
   is a closed example. Neither a queue row nor an enrolled Runner can
   be supplied by an unmentioned fifth frame. No signing assumption. -/
namespace Wvn.PrefixExample
open WireCbor WireSettlement

structure Facts where
  generation : Nat
  high : Nat
  signers : List (String × List UInt8)

def necessary (s : Facts) (o : Origin) (q : Binding) :=
  decide (q.admission ≤ s.high ∧ o.generation ≤ s.generation ∧ (o.runner,o.signer.toList) ∈ s.signers)

def publication : Facts := ⟨1,1,[]⟩

theorem prefixMismatch {q : Binding} {o : Origin} (id : q.admission = 7) (gen : o.generation = 3) :
    publication.high < q.admission ∧ publication.generation < o.generation ∧
    (o.runner,o.signer.toList) ∉ publication.signers ∧ necessary publication o q = false := by
  simp [necessary,publication,id,gen]

theorem bounds (yes : necessary s o q = true) :
    q.admission ≤ s.high ∧ o.generation ≤ s.generation ∧ (o.runner,o.signer.toList) ∈ s.signers :=
  of_decide_eq_true yes

-- Reconstruct the stated prefix from the exact records. An enrichment
-- beyond these four singleton operations needs separate replay rules.
def derive (genesis create sealFrame issue : Data) : Option Facts := do
  let .array [_,.array [.nat 0,_],.nat 0,_,.nat g,_,.array [.array [.nat 0,_]]] := genesis | none
  let .array [_,.array [.nat 0,_],.nat 1,_,.nat g1,_,
              .array [.array [.nat 1,.array [.text repo,_]]]] := create | none
  let .array [_,.array [.nat 0,_],.nat 2,_,.nat g2,_,.array [.array [.nat 9,_]]] := sealFrame | none
  let .array [_,.array [.nat 1,.text r],.nat 0,_,.nat g3,_,
              .array [.array [.nat 4,.array [.text "sys.queue_admissions",_,_,_,.nat n]]]] := issue | none
  guard (g1 = g ∧ g2 = g ∧ g3 = g ∧ r = repo ∧ n = 1)
  return ⟨g,n,[]⟩

def narrow (bytes : ByteArray) : Option Data :=
  (ProtocolCbor.read bytes).filter FrameWire.frame

def compare (g c s i payload : ByteArray) : Option (List Bool) := do
  let state ← derive (← narrow g) (← narrow c) (← narrow s) (← narrow i)
  let report ← parse payload
  let q ← report.binding
  return [decide (q.admission ≤ state.high),decide (report.origin.generation ≤ state.generation),
    decide ((report.origin.runner,report.origin.signer.toList) ∈ state.signers)]

theorem structural (yes : narrow raw = some x) :
    ProtocolCbor.Canonical raw x ∧ FrameWire.frame x = true := by
  simpa [narrow,Option.filter_eq_some_iff,ProtocolCbor.exact] using yes

abbrev Digest := ByteArray → ByteArray

def link (digest : Digest) (prev : Option ByteArray) (d : Data) : Bool :=
  match prev,d with
  | none,.null => true
  | some raw,.bytes carried => decide (carried = digest (preimage .frame raw))
  | _,_ => false

def shard : Data → Option (Option String)
  | .array [.nat 0,.array []] => some none
  | .array [.nat 1,.text r] => some (some r)
  | _ => none

def extendsAt (digest : Digest) (r : Option String) (n : Nat) (prev : Option ByteArray)
    (raw : ByteArray) : Bool :=
  (narrow raw).any fun x => match x with
    | .array [_,s,.nat o,p,_,_,_] => decide (o = n ∧ shard s = some r) && link digest prev p
    | _ => false

def check (digest : Digest) (r : Option String) : Nat → Option ByteArray → List ByteArray → Bool
  | _,_,[] => true
  | n,last,b::rest => extendsAt digest r n last b && check digest r (n+1) (some b) rest

inductive Chain (digest : Digest) (r : Option String) :
    Nat → Option ByteArray → List ByteArray → Prop where
  | nil : Chain digest r n prev []
  | next (ok : extendsAt digest r n prev b = true)
      (rest : Chain digest r (n+1) (some b) bs) : Chain digest r n prev (b::bs)

theorem contiguous : check digest r n prev rows = true ↔ Chain digest r n prev rows := by
  induction rows generalizing n prev with
  | nil => exact iff_of_true rfl .nil
  | cons raw tail ih =>
    rw [check,Bool.and_eq_true,ih]
    constructor
    · exact fun h => .next h.1 h.2
    · intro ok; cases ok with | next a b => exact ⟨a,b⟩

theorem noSkip (ok : Chain digest r n prev rows) (before : i < rows.length) :
    ∃ prior, extendsAt digest r (n+i) prior rows[i] = true := by
  induction ok generalizing i with
  | nil => simp at before
  | next h _ ih =>
    cases i with
    | zero => exact ⟨_,h⟩
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i := i) (by simpa using before)

theorem binds (ok : link digest (some earlier) (.bytes present) = true) :
    present = digest (preimage .frame earlier) := by simpa [link] using ok

#print axioms prefixMismatch
#print axioms bounds
#print axioms structural
#print axioms contiguous
#print axioms noSkip
#print axioms binds
end Wvn.PrefixExample
