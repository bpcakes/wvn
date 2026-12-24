import CorePack
import EntryLinks
import SequenceWire
import LogOrder

/- PS-WIRE-JF-01 and PS-WIRE-LOG-01..06. Shape checks cover encoded headers,
   signatures, every scoped entry and all nested signed payloads.
   Authentication and the eligibility of the writer use the prefix. -/
namespace Wvn.LogSchemas
open WireCbor (Data)
open RecordCbor SignedRecords

def notPresent : Test
  | .null => true
  | _ => false

def retiredRef := fields [segment,counted 1 65536,num 1 2,num 1 3,digest]

theorem referenceShape (ok : retiredRef x = true) :
    ∃ xs, x = .array xs ∧ xs.length = 5 := shape ok

def redaction := [many 1 256 digest,many 1 64 packMeta,many 1 256 retiredRef,num 0 3]
def subject := tagged [digest,segment,fields [segment,flag],identifier,segment,segment]
def waivedConsumers := many 0 128 (fields [segment,slash,scopeId])
def waiverCount (offset : Nat) : Test
  | .array args => match args.drop offset with
    | .array ids :: .array consumers :: _ =>
        decide (1 ≤ ids.length + consumers.length ∧ ids.length + consumers.length ≤ 128)
    | _ => false
  | _ => false

def commandBody : Nat → Test
  | 2 => fields [segment,num 1 3,bytes 32 32]
  | 3 => fields [segment,num 0 2,segment,optional publicPair]
  | 4 => fields [fields [num 0 3,segment],optional publicPair,maybe]
  | 5 => tagged [fields [segment,digest,verifyingKey],fields [segment,digest,verifyingKey]]
  | 6 => fields [segment,digest,verifyingKey,segment,bit]
  | 7 => tagged [fields [flag,optional segment,segment,num 0 5],fields [flag,segment,segment],fields [segment,slash]]
  | 8 => fields [subject,counted 1 1024]
  | 9 => fields [integer,counted 1 1024]
  | 17 => fun x => fields [segment,slash,maybe,digest,digest,digest,many 0 128 scopeId,
      waivedConsumers,counted 1 4096] x && waiverCount 6 x
  | 20 => fields (segment::redaction)
  | _ => fun _ => false

def command (tag : Nat) :=
  fields [version,positive,segment,idempotency,integer,integer,fields [num tag tag,commandBody tag]]
def operator (tag : Nat) := fields [embedded 262144 (command tag),digest,signature]
def reqHash := digest
def actor := [segment,segment,idempotency,reqHash,caller]
def evictReason := tagged [fields [digest],fields [scopeId,digest,digest,maybe,many 1 9 digest]]
def queueOp := tagged [fields [positive,slash,segment,digest,optional segment,optional (fields [ulid,SignedRecords.bytes 32 32,num 2 16,digest])],
  fields [slash,segment],fields [slash,segment,positive,evictReason]]
def landed := fields [segment,signedApproval,digest,maybe,digest,maybe,digest,positive,flag]
def exceptions (x : Data) := fields [many 0 128 scopeId,waivedConsumers,
    many 1 64 (operator 17),counted 1 4096] x && waiverCount 0 x
def retract := fields [digest,many 1 65536 digest,many 0 4096 digest,flag]
def window := fields [segment,slash,maybe,maybe,digest,many 1 64 landed,many 0 256 digest,
  many 0 256 (fields [segment,slash,digest,bytes 32 32]),many 0 64 (fields [segment,slash]),pins,optional exceptions,optional retract]

def release := fields [version,segment,ulid,segment,digest,digest,digest,digest,digest,
  pairs segment (counted 0 4096),provenance,pairs path artifact,many 0 128 scopeId]

def lifecycle := tagged [fields ([release,pins] ++ actor),fields [ulid,num 1 2,many 0 128 digest]]
def moduleAuth := optional (fields [chain,openings,signature])

def body (scope : Data) (n : Nat) : Test :=
  match n with
  | 0 => fields [segment,bit,digest,verifyingKey,segment,digest,verifyingKey,segment,digest,verifyingKey]
  | 1 => fields [positive,segment,counted 1 512]
  | 2|3|4|5|6|7|8 => fields [operator n]
  | 9 => fields [positive,digest,digest,digest,integer,many 0 64 (operator 9)]
  | 10 => fields ([segment,digest,digest,digest,many 0 16 digest,many 1 16 digest,
      num 0 2,many 1 256 packMeta] ++ actor)
  | 11 => fields ([segment,num 0 2] ++ actor)
  | 12 => fields [signedApproval,idempotency,reqHash]
  | 13 => fields [origin,leaseInputs]
  | 14 => fields [digest,origin,num 0 3,maybe,optional target,many 0 256 packMeta]
  | 15 => fields ([scopeId,digest,segment,bit,digest,digest,digest,digest,digest,digest,
      counted 1 1024,many 1 256 packMeta] ++ actor)
  | 16 => fields (queueOp::actor)
  | 17 => fields ([ulid,window] ++ actor)
  | 18 => lifecycle
  | 19 => fun b => (SequenceWire.parse (.array [scope,.nat n,b])).any SequenceWire.valid
  | 20 => fields (redaction ++ [many 1 64 (operator 20)])
  | 21 => fields [segment,num 0 65535,slash,bytes 0 65536,many 0 128 packMeta,
      many 0 256 retiredRef,idempotency,moduleAuth]
  | _ => fun _ => false

def scopeShape (tag : Nat) :=
  if tag ∈ [0,1,3,4,5,6,8,9] then notPresent
  else if tag ∈ [7,21] then optional segment
  else segment

def inspect : Data → Option Nat
  | .array [scope,.nat i,value] => do
    guard (i < 22 ∧ scopeShape i scope = true ∧ body scope i value = true ∧
      EntryLinks.linked scope i value = true)
    return i
  | _ => none

def header : Test := fields [version,num 0 (LogBounds.M-3),maybe,positive,segment,
  num 0 (LogBounds.M-100000001),num 1 64,digest]

structure Envelope where
  bytes : ByteArray
  kid : Data
  sig : Data
  entries : List Data

def envelope : Data → Option Envelope
  | .array [.bytes bs,k,s,.array es] => some ⟨bs,k,s,es⟩
  | _ => none

def Envelope.wire (e : Envelope) : Data := .array [.bytes e.bytes,e.kid,e.sig,.array e.entries]

def countOf : Data → Option Nat
  | .array [_,.nat n,prev,_,_,_,.nat count,_] =>
    if decide (n = 0) == notPresent prev then some count else none
  | _ => none

structure Parts extends Envelope where
  head : Data
  tags : List Nat

def overrideClock : Data → Bool
  | .array [_,.nat 9,.array [_,_,_,_,_,.array (_::_)]] => true
  | _ => false

def maxFrameBytes := 16777216

def parts (raw : ByteArray) : Option Parts := do
  guard (raw.size ≤ maxFrameBytes)
  let e ← envelope (← decode raw)
  let h ← decode e.bytes
  guard (0 < e.bytes.size ∧ e.bytes.size ≤ 4096 ∧ header h = true ∧
         digest e.kid = true ∧ signature e.sig = true ∧ countOf h = some e.entries.length)
  let codes ← e.entries.mapM inspect
  guard (codes.all fun k => decide (k = 0 ∨ k = 1 ∨ k = 20 → e.entries.length = 1))
  guard (e.entries.any overrideClock = true → e.entries.length = 1)
  return ⟨e,h,codes⟩

def tags (raw : ByteArray) := (parts raw).map Parts.tags

theorem outer (ok : envelope d = some e) : d = e.wire := by
  unfold envelope at ok
  split at ok
  · cases Option.some.inj ok
    rfl
  · contradiction

theorem decodedEnvelope (ok : parts raw = some p) :
    decode raw = some p.wire ∧ decode p.bytes = some p.head ∧
    (0 < p.bytes.size ∧ p.bytes.size ≤ 4096 ∧ header p.head = true ∧
     digest p.kid = true ∧ signature p.sig = true ∧ countOf p.head = some p.entries.length) ∧
    p.entries.mapM inspect = some p.tags := by
  simp [parts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,d,h,e,parsed,head,dh,valid,codes,hm,_,_,rfl⟩ := ok
  rw [outer parsed] at h
  exact ⟨h,dh,valid,hm⟩

theorem frameLimit (ok : parts raw = some p) : raw.size ≤ maxFrameBytes := by
  simp [parts,guard,Option.bind_eq_some_iff] at ok
  exact ok.1

theorem clockAlone (ok : parts raw = some p) (e : Data) (m : e ∈ p.entries)
    (votes : overrideClock e = true) : p.entries.length = 1 := by
  simp [parts,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,alone,rfl⟩ := ok
  exact alone e m votes

theorem decodedParts (ok : parts raw = some p) :
    decode raw = some p.wire ∧ header p.head = true ∧
    p.entries.mapM inspect = some p.tags := by
  obtain ⟨dec,_,⟨_,_,hh,_⟩,em⟩ := decodedEnvelope ok
  exact ⟨dec,hh,em⟩

theorem exactHeader (ok : parts raw = some p) :
    JournalCbor.encodeAt 32 p.head = some p.bytes ∧ p.bytes.size ≤ 4096 ∧
    signature p.sig = true ∧ digest p.kid = true := by
  obtain ⟨_,dec,⟨_,sz,_,k,sig,_⟩,_⟩ := decodedEnvelope ok
  exact ⟨(RecordCbor.canonical dec).1,sz,sig,k⟩

theorem entryIff : inspect (.array [scope,.nat i,v]) = some tag ↔
    i < 22 ∧ scopeShape i scope = true ∧ body scope i v = true ∧
      EntryLinks.linked scope i v = true ∧ i = tag := by
  simp [inspect,guard,bind,pure,failure,Option.bind_eq_some_iff,and_assoc]

theorem unknown (bound : 22 ≤ i) :
    inspect (.array [s,.nat i,v]) = none := by
  simp [inspect,guard,failure,Nat.not_lt_of_ge bound]

theorem missingReleaseTag :
    inspect (.array [s,.nat 18,.array [a,b,c,d,e,f]]) = none := by
  simp [inspect,guard,failure,body,lifecycle,tagged]

theorem sequence (ok : inspect (.array [s,.nat 19,v]) = some n) :
    n = 19 ∧ ∃ x, SequenceWire.parse (.array [s,.nat 19,v]) = some x ∧ SequenceWire.valid x = true := by
  obtain ⟨_,_,valid,_,eq⟩ := entryIff.mp ok
  refine ⟨eq.symm,?_⟩
  simpa only [body,Option.any_eq_true] using valid

theorem controlBinding (ok : command i (.array [v,ep,p,k,start,expiry,.array [.nat j,b]]) = true) :
    i = j := by
  simp only [command,fields,tuple,Bool.and_eq_true,num,decide_eq_true_eq] at ok
  omega

theorem queueBody : queueOp (.array [.nat 3,fields']) = false := by rfl

theorem publishedCount (ok : header (.array [v,o,prev,e,node,t,.nat n,r]) = true) :
    1 ≤ n ∧ n ≤ 64 := by
  simp only [header,fields,tuple,Bool.and_eq_true,num,decide_eq_true_eq] at ok
  omega

theorem singletonCheck {codes : List Nat} {count : Nat} (all : codes.all (fun k : Nat =>
    decide (k = 0 ∨ k = 1 ∨ k = 20 → count = 1)) = true)
    (m : k ∈ codes) (exclusive : k = 0 ∨ k = 1 ∨ k = 20) : count = 1 :=
  of_decide_eq_true (List.all_eq_true.mp all k m) exclusive

theorem codeCount {es : List Data} (ok : es.mapM inspect = some codes) : codes.length = es.length := by
  induction es generalizing codes with
  | nil => simp at ok; simp [←ok]
  | cons e es ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,tail,h,rfl⟩ := ok
    simp [ih h]

#print axioms referenceShape
#print axioms outer
#print axioms decodedEnvelope
#print axioms frameLimit
#print axioms clockAlone
#print axioms decodedParts
#print axioms exactHeader
#print axioms entryIff
#print axioms unknown
#print axioms missingReleaseTag
#print axioms sequence
#print axioms controlBinding
#print axioms queueBody
#print axioms publishedCount
#print axioms singletonCheck
#print axioms codeCount

end Wvn.LogSchemas
