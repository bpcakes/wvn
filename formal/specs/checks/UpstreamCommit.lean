import CheckHistory

/- PS-WIRE-LOG-02, PS-WIRE-LOG-04..05 and PS-WIRE-CHK-01.
   The downstream algorithm is public. The off-log opening supplies
   a fresh nonce and four identifiers. No upstream Repository credential
   or seed is an input to the runner computation. -/
namespace Wvn.UpstreamCommit
open WireCbor (Data)
open ReceiptBytes (Upstream)
open CheckHistory (History Block)
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)

def value (x : Upstream) : Data :=
  .array [.text x.1,.text x.2.1,x.2.2.1.wire,x.2.2.2.wire]

abbrev Opening := Upstream × ByteArray

def parse : Data → Option Opening
  | .array [.text r,.text b,v,t,.bytes nonce] => do
    guard (nonce.size = 32)
    guard (RecordCbor.segment (.text r) && RecordCbor.slash (.text b) &&
      RecordCbor.digest v && RecordCbor.digest t)
    return ((r,b,← Digest.read v,← Digest.read t),nonce)
  | _ => none

def created (repo : String) : Data → Option (Nat × ByteArray)
  | .array [.text r,.nat 2,.array [cmd]] => do
    let [.text name,.nat alg,.bytes seed] ← EntryLinks.payload cmd | none
    guard (repo = r ∧ name = r ∧ seed.size = 32 ∧ 1 ≤ alg ∧ alg ≤ 3)
    return (alg,seed)
  | _ => none

def registered (h : History) (r : String) : Option (Nat × ByteArray) :=
  match (h.flatMap Block.slots).filterMap (created r) with
  | [row] => some row
  | _ => none

def message (nonce encoded : ByteArray) :=
  "wvn-upstream-bind-v1".toUTF8.push 0 ++ nonce ++ encoded

def derive (hash : Hash) (alg : Nat) (x : Opening) : Option Digest := do
  guard (x.2.size = 32)
  let raw ← JournalCbor.encodeAt 32 (value x.1)
  evaluate hash alg (message x.2 raw)

def calculate (hash : Hash) (h : History) (down : String) (x : Opening) : Option Digest := do
  let (alg,_) ← registered h down
  derive hash alg x

variable {hash : Hash}

theorem enrolled (ok : registered h r = some row) :
    (h.flatMap Block.slots).filterMap (created r) = [row] := by
  unfold registered at ok
  split at ok
  · cases Option.some.inj ok
    assumption
  · contradiction

theorem exactInput (ok : calculate hash h down x = some d) :
    ∃ b raw,
      (h.flatMap Block.slots).filterMap (created down) = [(d.alg,b)] ∧
      x.2.size = 32 ∧ JournalCbor.encodeAt 32 (value x.1) = some raw ∧
      hash d.alg (message x.2 raw) = some d.bytes ∧ RecordCbor.digest d.wire = true := by
  simp [calculate,derive,evaluate,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨alg,⟨b,dst⟩,width,raw,encoded,_,used,good,rfl⟩ := ok
  exact ⟨b,raw,enrolled dst,width,encoded,used,good⟩

theorem runner (downstream : registered h r = some (alg,s)) :
    calculate hash h r x = derive hash alg x := by simp [calculate,downstream]

theorem independent (first : registered a r = some (alg,s))
    (second : registered b r = some (alg,t)) :
    calculate hash a r x = calculate hash b r x := by rw [runner first, runner second]

theorem badLength {x : Opening} (wrong : x.2.size ≠ 32) : derive hash alg x = none := by
  simp [derive,guard,wrong]

#print axioms enrolled
#print axioms exactInput
#print axioms runner
#print axioms independent
#print axioms badLength

end Wvn.UpstreamCommit
