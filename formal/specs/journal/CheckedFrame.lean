import EntryMerkle
import FrameProjection

/- PS-WIRE-JF-01 and PS-WIRE-LOG-01. Supply a frame algorithm per
   ordinal. The companion does not specify a stream-wide selection rule.
   Hash observations are indexed by exact algorithm and preimage.
   Entry signatures and domain-specific admission are separate obligations. -/
namespace Wvn.CheckedFrame
open WireCbor (Data)
open SequenceWire (Digest)
open LogSchemas (Parts parts)
open EntryMerkle (Hash entriesRoot frame)

structure Source where
  alg : Nat
  raw : ByteArray
  seeds : List (String × ByteArray)

structure Fields where
  ordinal : Nat
  previous : Option Digest
  epoch : Nat
  writer : String
  clock : Nat
  root : Digest

def extract : Data → Option Fields
  | .array [.nat 1,.nat n,previous,.nat epoch,.text writer,.nat clock,.nat _,root] => do
    return ⟨n,← SequenceWire.readDigest previous,epoch,writer,clock,← Digest.read root⟩
  | _ => none

def claim : List Data → Option Nat
  | [.array [.null,.nat 1,.array [.nat n,_,_]]] => some n
  | _ => none

def key (d : Digest) : LogOrder.Id := UInt8.ofNat d.alg :: d.bytes.data.toList

def header (f : Fields) (p : Parts) (id : Digest) : LogOrder.Header :=
  ⟨f.ordinal,f.previous.map key,f.epoch,f.clock,p.tags,claim p.entries,key id⟩

structure Verified where
  data : Parts
  fields : Fields
  id : Digest

def Verified.order (v : Verified) := header v.fields v.data v.id
def Verified.batch (v : Verified) := FrameProjection.events v.data

def read (hash : Hash) (src : Source) : Option Verified := do
  let p ← parts src.raw
  let f ← extract p.head
  guard (src.alg == f.root.alg)
  guard (entriesRoot hash ⟨f.ordinal,src.seeds⟩ f.root.alg p.entries = some f.root)
  let id ← frame hash src.alg p.head
  guard (FrameProjection.distinct (FrameProjection.events p))
  return ⟨p,f,id⟩

variable {hash : Hash}

theorem checked (ok : read hash src = some v) :
    parts src.raw = some v.data ∧ extract v.data.head = some v.fields ∧
    entriesRoot hash ⟨v.fields.ordinal,src.seeds⟩ v.fields.root.alg v.data.entries = some v.fields.root ∧
    frame hash src.alg v.data.head = some v.id ∧
    FrameProjection.distinct v.batch = true := by
  simp only [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨p,hp,f,hf,_,_,_,root,id,hi,_,sep,out⟩ := ok
  cases Option.some.inj out
  exact ⟨hp,hf,by split at root <;> first | assumption | contradiction,hi,
    by split at sep <;> first | assumption | contradiction⟩

theorem sameAlgorithm (ok : read hash src = some v) : src.alg = v.fields.root.alg := by
  simp only [read,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨p,_,f,_,_,a,_,_,_,_,_,_,out⟩ := ok
  cases Option.some.inj out
  split at a <;> first | exact beq_iff_eq.mp (by assumption) | contradiction

theorem allSlots (ok : read hash src = some v) :
    (v.batch.length = v.order.tags.count 19) ∧ v.batch.Pairwise SequenceOrder.separate ∧
      ∀ e ∈ v.batch, SequenceWire.valid e = true := by
  obtain ⟨p,_,_,_,sep⟩ := checked ok
  obtain ⟨_,count,valid⟩ := FrameProjection.complete p
  exact ⟨count,FrameProjection.isolated sep,valid⟩

theorem observed (ok : read hash src = some v) :
    v.id.alg = src.alg ∧ ∃ raw, JournalCbor.encodeAt 32 v.data.head = some raw ∧
      hash src.alg ("wvn-jframe-v1".toUTF8.push 0 ++ raw) = some v.id.bytes :=
  EntryMerkle.chainInput (checked ok).2.2.2.1

theorem fixedHeader (one : read hash a = some x) (two : read hash b = some y)
    (same : x.data.head = y.data.head) (alg : a.alg = b.alg) : x.id = y.id := by
  have p := (checked one).2.2.2.1
  rw [same,alg,(checked two).2.2.2.1] at p
  exact (Option.some.inj p).symm

theorem injectiveKey (a : x.alg < 256) (b : y.alg < 256)
    (eq : key x = key y) : x = y := by
  obtain ⟨alg,bytes⟩ := List.cons.inj eq
  have same := congrArg UInt8.toNat alg
  change x.alg % 256 = y.alg % 256 at same
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at same
  have bt : x.bytes = y.bytes := by apply ByteArray.ext; simpa using bytes
  cases x; cases y
  simp_all

theorem snapshot (ok : read hash src = some v) :
    (∃ t, SequenceFold.replay s v.batch = some t) ↔ ∀ e ∈ v.batch, SequenceOrder.allowed s e :=
  SequenceOrder.snapshot (allSlots ok).2.1

theorem anchored (first : read hash src = some v) (anchor : v.id = d)
    (head : LogOrder.step LogOrder.genesis v.order = some next) :
    next.len = 1 ∧ next.last = some (key d) ∧ v.id.alg = src.alg := by
  have h := LogOrder.onTip head
  exact ⟨h.2.2.1,h.2.2.2.2.1.trans (by simp [Verified.order,header,anchor]),(observed first).1⟩

#print axioms checked
#print axioms sameAlgorithm
#print axioms allSlots
#print axioms observed
#print axioms fixedHeader
#print axioms injectiveKey
#print axioms snapshot
#print axioms anchored

end Wvn.CheckedFrame
