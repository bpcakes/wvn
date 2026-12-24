import RootProjection
/- sharded WIRE-TOK-02. The generic envelope has ten assigned command tags.
   Only tag 20 gives its full command body in that table. The acceptance
   example also supplies tag 4's body. Other bodies remain opaque here. -/
namespace Wvn.OperatorWire
open WireCbor WireFields WireSettlement

structure Command where
  generation : Nat
  sponsor : String
  idem : String
  issued : Nat
  expires : Nat
  tag : Nat
  body : Data

def assigned (t : Nat) := decide (1 ≤ t ∧ t ≤ 7 ∨ t = 10 ∨ t = 20 ∨ t = 21)

def read (raw : ByteArray) : Option Command := do
  guard (1 ≤ raw.size ∧ raw.size ≤ 16384)
  let .array [.nat 1,.nat g,.text a,.text i,.nat start,.nat stop,.array [.nat k,b]]
    ← ProtocolCbor.read raw | none
  guard (positive g && identifier true a && text 1 256 (.text i) &&
    decide (start < stop) && bounded stop && assigned k)
  return ⟨g,a,i,start,stop,k,b⟩

def Command.wire (c : Command) : Data := .array [.nat 1,.nat c.generation,.text c.sponsor,
  .text c.idem,.nat c.issued,.nat c.expires,.array [.nat c.tag,c.body]]

theorem decoded (ok : read raw = some c) :
    ProtocolCbor.Canonical raw c.wire ∧ c.issued < c.expires ∧
    c.expires < JournalFrame.maxSQL ∧ assigned c.tag = true := by
  simp [read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,doc,more⟩ := ok
  split at more
  · simp [bounded,Option.bind_eq_some_iff] at more
    obtain ⟨⟨_,_,_,order,stop,tag⟩,rfl⟩ := more
    exact ⟨ProtocolCbor.exact.mp doc,order,stop,tag⟩
  · contradiction

def authenticate (verify : Verify) (lookup : String → Option ByteArray)
    (current now : Nat) (wire : ByteArray) : Option (Command × ByteArray) := do
  let .array [.bytes raw,.bytes sig] ← ProtocolCbor.read wire | none
  let c ← read raw
  let pk ← lookup c.sponsor
  let msg := preimage .operator raw
  guard (c.generation = current ∧ c.issued ≤ now ∧ now < c.expires ∧
    pk.size = 32 ∧ sig.size = 64 ∧ verify pk msg sig = true)
  return (c,msg)

theorem binding (ok : authenticate verify lookup g now wire = some (c,msg)) :
    ∃ raw sig pk, ProtocolCbor.Canonical wire (envelope raw sig) ∧ read raw = some c ∧
      lookup c.sponsor = some pk ∧ msg = preimage .operator raw ∧
      (c.generation = g ∧ c.issued ≤ now ∧ now < c.expires ∧ pk.size = 32 ∧
       sig.size = 64 ∧ verify pk msg sig = true) := by
  simp [authenticate,Option.bind_eq_some_iff] at ok
  obtain ⟨_,env,v⟩ := ok
  split at v
  · simp [guard,Option.bind_eq_some_iff] at v
    obtain ⟨_,body,pk,live,proof,rfl,rfl⟩ := v
    exact ⟨_,_,pk,ProtocolCbor.exact.mp env,body,live,rfl,proof⟩
  · contradiction

-- Expected tag 4 entry bytes, with no supplied copy of the metadata.
def enroll (c : Command) (h : ByteArray) : Option Data := do
  guard (c.tag = 4)
  let .array fields := c.body | none
  let p := Data.array (fields ++ [.text c.sponsor,.text c.idem,.bytes h])
  guard (FrameWire.control 1 0 4 p = true)
  return .array [.nat 4,p]

def waiver : Data → Bool
  | .array [repo,branch,tip,basePolicy,candPolicy,revision,checks,reason] =>
    repoId repo && slashId branch && opt (octets 32) tip && octets 32 basePolicy &&
      octets 32 candPolicy && octets 32 revision && many 1 128 scopedId checks && text 1 4096 reason
  | _ => false

def fieldsAtEnd (p : Data) : Option ByteArray := do
  let .array [.nat 4,.array xs] := p | none
  let some (.bytes h) := xs.getLast? | none
  return h

theorem hashBound (ok : enroll c h = some p) : fieldsAtEnd p = some h := by
  simp [enroll,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,yes⟩ := ok
  split at yes
  · simp [Option.bind_eq_some_iff] at yes
    obtain ⟨_,rfl⟩ := yes
    simp [fieldsAtEnd]
  · contradiction

def matched (c : Command) (h : ByteArray) (raw : ByteArray) : Option Bool := do
  let expected ← encodeAt 16 (← enroll c h)
  let .array [.nat 1,.array [.nat 0,.array []],_,_,.nat g,.nat when,.array [p]]
    ← ProtocolCbor.read raw | none
  guard (FrameWire.accept raw = true ∧ g = c.generation ∧ c.issued ≤ when ∧ when < c.expires)
  let last ← fieldsAtEnd p
  let stored ← encodeAt 16 p
  return decide (last = h ∧ expected = stored)

theorem mismatch (ok : enroll c h = some p) (observed : fieldsAtEnd p = some other) : h = other :=
  Option.some.inj ((hashBound ok).symm.trans observed)

-- Remove all command-only coordinates while retaining the specified
-- CreateRepository payload or the persisted PolicyOverrideRecord.
def createProjection (repo : String) (c : Command) : Data :=
  .array [.nat 1,.array [.text repo,.text c.sponsor]]

def overrideProjection (checks reason sig : Data) (c : Command) : Data :=
  .array [checks,.array [.text c.sponsor],.array [sig],reason]

theorem createKeyLost (c : Command) (other : String) (diff : c.idem ≠ other) :
    let d := {c with idem := other}
    c.idem ≠ d.idem ∧ createProjection repo c = createProjection repo d := ⟨diff,rfl⟩

theorem expiryLost (c : Command) (different : c.expires ≤ now) (later : now < stop) :
    let d := {c with expires := stop}
    overrideProjection cs why sig c = overrideProjection cs why sig d ∧
    ¬now < c.expires ∧ now < d.expires := ⟨rfl,Nat.not_lt.mpr different,later⟩

#print axioms decoded
#print axioms binding
#print axioms hashBound
#print axioms mismatch
#print axioms createKeyLost
#print axioms expiryLost
end Wvn.OperatorWire
