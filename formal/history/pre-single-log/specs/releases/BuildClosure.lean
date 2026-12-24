import EvidenceCut
import QualificationRecords
import RepoEvent
/- sharded WIRE-REP-09/10/12. Replay minimal singleton BuildRelease histories.
   This sufficient test uses equal artifact maps, raw unchunked objects,
   no log attachment and an already landed Revision on the selected track.
   The two lists of physical pins are checked independently. -/
namespace Wvn.BuildClosure
open WireCbor WireSettlement EvidenceCut

open RepoEvent

structure Output where
  key : ByteArray
  view : View
  body : ByteArray
  receipt : ReceiptWire.Receipt
  ids : List ByteArray

def complete (v : View) (ids : List ByteArray) : Data → Bool
  | .array [.nat 0,.array [.bytes b,.bytes reprId,.flag c,.nat n,_,_]] =>
    (ids.any fun i => decide (i = b)) && whole v b reprId c n
  | .array [.nat 1,_] => true
  | _ => false

def allOutputs (v : View) (ids : List ByteArray) : Data → Bool
  | .map xs => xs.all fun item => complete v ids item.2
  | _ => false

theorem internal (ok : allOutputs v ids (.map xs) = true)
    (member : (p,.array [.nat 0,.array [.bytes b,.bytes reprId,.flag c,.nat n,k,m]]) ∈ xs) :
    b ∈ ids ∧ c = false ∧ reprId = b ∧ n ≤ 262144 ∧
      ∃ x ∈ v.rows, x.kind = 3 ∧ x.id = b ∧ x.raw.size = n := by
  have good := List.all_eq_true.mp ok _ member
  simp [complete,List.any_eq_true] at good
  exact ⟨good.1,stored good.2⟩

def retainedJob (kind : Nat) (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (verify : Verify) (job : Origin) (a b : Event) : Option Output := do
  guard (job.kind = kind ∧ JobEntryWire.closes job a.ordinal b.ordinal b.payload = true)
  let .array [_,.nat 0,.array [.bytes id,.array artifacts,pins]] := b.payload | none
  let v ← openPins d store pins
  let wire ← signed v .receipt id
  let receipt ← QualificationRecords.positive d verify id wire
  let ids ← artifacts.mapM WireSettlement.blob
  guard (ReceiptWire.matchesOrigin job receipt = true ∧ receipt.log = none ∧
    ids.length ≤ 4096 ∧ ids.all (fun i => (lookup v 3 i).isSome) = true ∧
    allOutputs v ids receipt.outputs = true)
  return ⟨id,v,wire,receipt,ids⟩

theorem checkedJob (ok : retainedJob kind d store verify job a b = some y) :
    job.kind = kind ∧ a.ordinal < b.ordinal ∧
    ∃ assets, b.payload = .array [job.wire,.nat 0,assets] ∧
      signed y.view .receipt y.key = some y.body ∧
      QualificationRecords.positive d verify y.key y.body = some y.receipt ∧
      y.receipt.signer = job.signer ∧ y.receipt.repo = job.repo ∧
      y.receipt.check = job.key ∧ allOutputs y.view y.ids y.receipt.outputs = true := by
  simp [retainedJob,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨kindEq,h⟩,more⟩ := ok
  split at more
  · rename_i eq
    rw [eq] at h
    obtain ⟨lt,jobOk,_⟩ := JobEntryWire.exactOrigin h
    simp [ReceiptWire.matchesOrigin,Option.bind_eq_some_iff] at more
    obtain ⟨v,_,raw,member,r,proof,ids,_,⟨x,l,k,_,_,_,outputs⟩,rfl⟩ := more
    exact ⟨kindEq,lt,_,by rw [eq,jobOk],member,proof,x,l,k,outputs⟩
  · contradiction

def recover := retainedJob 2

theorem settlement (ok : recover d store verify job a b = some y) :
    job.kind = 2 ∧ a.ordinal < b.ordinal ∧
    ∃ assets, b.payload = .array [job.wire,.nat 0,assets] ∧
      signed y.view .receipt y.key = some y.body ∧
      QualificationRecords.positive d verify y.key y.body = some y.receipt ∧
      y.receipt.signer = job.signer ∧ y.receipt.repo = job.repo ∧
      y.receipt.check = job.key ∧ allOutputs y.view y.ids y.receipt.outputs = true :=
  checkedJob ok

def publish (d : RawInventory.Hash) (store : List RawInventory.Pack)
    (repo : String) (rev tree : ByteArray) (y : Output) (p : Data) : Option View := do
  let .array [_,_,.bytes r,.bytes t,.bytes key,.bytes env,_,_,artifacts,_,pins,_,_,_,_] := p | none
  let v ← openPins d store pins
  let _ ← EvidenceCut.revision v repo r t
  let a ← encodeAt 16 artifacts
  let b ← encodeAt 16 y.receipt.outputs
  guard (JobEntryWire.payload 12 p = true ∧ r = rev ∧ t = tree ∧ y.receipt.repo = repo ∧
    key = y.key ∧ env = y.receipt.env ∧ t = y.receipt.tree ∧ a = b ∧
    signed v .receipt key = some y.body ∧ allOutputs v y.ids artifacts = true)
  return v

theorem publication (ok : publish d store repo rev tree y p = some v) :
    y.receipt.tree = tree ∧ y.receipt.repo = repo ∧ signed v .receipt y.key = some y.body ∧
      ∃ doc, EvidenceCut.revision v repo rev tree = some doc := by
  unfold publish at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,⟨doc,seen⟩,_,_,_,_,⟨_,rfl,rfl,r,rfl,_,t,_,s,_⟩,rfl⟩ := ok
    exact ⟨t.symm,r,s,doc,seen⟩
  · contradiction

def replay (d : RawInventory.Hash) (store : List RawInventory.Pack) (verify : Verify)
    (repo : String) (rev tree leased settled published : ByteArray) : Option (Output × View) := do
  let a ← singleton repo 8 leased
  let b ← singleton repo 9 settled
  let c ← singleton repo 12 published
  let .array [j,.null] := a.payload | none
  let job ← origin j
  let y ← recover d store verify job a b
  guard (b.ordinal < c.ordinal ∧ a.time ≤ y.receipt.started ∧
    y.receipt.settled ≤ b.time ∧ b.time ≤ c.time)
  return (y,← publish d store repo rev tree y c.payload)

theorem ordered (ok : replay d store verify repo rev tree leased settled published = some (y,v)) :
    ∃ a b c, ∃ job : Origin, singleton repo 8 leased = some a ∧ singleton repo 9 settled = some b ∧
      singleton repo 12 published = some c ∧ a.payload = .array [job.wire,.null] ∧
      a.ordinal < b.ordinal ∧ b.ordinal < c.ordinal ∧ a.time ≤ y.receipt.started ∧
      y.receipt.settled ≤ b.time ∧ recover d store verify job a b = some y ∧
      publish d store repo rev tree y c.payload = some v := by
  simp [replay,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨a,la,b,sb,c,pc,more⟩ := ok
  split at more
  · rename_i eq
    simp [Option.bind_eq_some_iff] at more
    obtain ⟨o,good,_,read,⟨lt,beginAt,settleAt,_⟩,out,rfl⟩ := more
    refine ⟨a,b,c,o,la,sb,pc,?_,(settlement read).2.1,lt,beginAt,settleAt,read,out⟩
    rw [eq,originInverse good]
  · contradiction

#print axioms internal
#print axioms checkedJob
#print axioms settlement
#print axioms publication
#print axioms ordered
end Wvn.BuildClosure
