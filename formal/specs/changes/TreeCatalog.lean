import TreeExpansion
import MemberInput
import LogReplay

/- PS-WIRE-TREE-01. Admission in child-first order. The catalogue here
   is an association list. The equations use one summary per distinct
   authenticated Tree and visit each direct child occurrence once.
   A memoized lookup implementation remains an implementation obligation. -/
namespace Wvn.TreeCatalog
open TreeExpansion
open SequenceWire (Digest)
open EntryMerkle (Hash evaluate)
open WireCbor (Data)

structure Summary where
  size : Size
  conflicts : Bool
  submodules : Bool
  deriving DecidableEq

abbrev Catalog := List (Digest × Summary)

def edge (known : Catalog) (name : String) : Data → Option Size
  | .array [.nat 2,.array [id,.flag c,.flag m]] => do
    let d ← Digest.read id
    let child ← known.lookup d
    guard (child.conflicts = c ∧ child.submodules = m ∧ 0 < child.size.files)
    return under name.utf8ByteSize child.size
  | .array [.nat 0,_] => some (leaf name.utf8ByteSize 80)
  | .array [.nat 1,.array [.bytes bs]] => some (leaf name.utf8ByteSize (bs.size+32))
  | .array [.nat 3,_] => some (leaf name.utf8ByteSize 64)
  | .array [.nat 4,b] => do
    let bs ← JournalCbor.encodeAt 32 b
    return leaf name.utf8ByteSize bs.size
  | _ => none

theorem inlineBytes (k : Catalog) (n : String) (payload : Data) (target raw : ByteArray)
    (enc : JournalCbor.encodeAt 32 payload = some raw) :
    edge k n (.array [.nat 0,payload]) = some (leaf n.utf8ByteSize 80) ∧
    edge k n (.array [.nat 1,.array [.bytes target]]) =
      some (leaf n.utf8ByteSize (target.size+32)) ∧
    edge k n (.array [.nat 3,payload]) = some (leaf n.utf8ByteSize 64) ∧
    edge k n (.array [.nat 4,payload]) = some (leaf n.utf8ByteSize raw.size) := by
  simp [edge,enc]

def contribution (known : Catalog) : Data → Option Size
  | .array [.text name,value] => edge known name value
  | _ => none

def measure (known : Catalog) : Data → Option Summary
  | .array [.nat 1,.flag c,.flag m,.array entries] => do
    let children ← entries.mapM (contribution known)
    return ⟨← fold root children,c,m⟩
  | _ => none

abbrev Source := Nat × ByteArray

def push (hash : Hash) (known : Catalog) (input : Source) : Option Catalog := do
  let d ← evaluate hash input.1 (MemberInput.message "wvn-tree-v1" input.2)
  guard ((known.lookup d).isNone)
  let t ← RecordCbor.decode input.2
  guard (CoreTree.tree t)
  let s ← measure known t
  return (d,s)::known

def build (hash : Hash) := LogReplay.replay (push hash) []

def result (hash : Hash) (xs : List Source) : Option Size := do
  let (_,s) ← (← build hash xs).head?
  return s.size

variable {hash : Hash}

theorem child {id : Data} (ok : edge k n (.array [.nat 2,.array [id,.flag c,.flag m]]) = some s) :
    ∃ d sub, Digest.read id = some d ∧ k.lookup d = some sub ∧ sub.conflicts = c ∧
      sub.submodules = m ∧ 0 < sub.size.files ∧ s = under n.utf8ByteSize sub.size := by
  simp [edge,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,h,x,y,⟨a,b,hpos⟩,rfl⟩ := ok
  exact ⟨d,x,h,y,a,b,by omega,rfl⟩

theorem pruned (hit : k.lookup d = some childSize) (empty : childSize.size.files = 0) :
    edge (k : Catalog) n (.array [.nat 2,.array [d.wire,.flag c,.flag m]]) = none := by
  simp [edge,SequenceWire.readKey,hit,empty,guard,failure]

theorem noMissing (d : Digest) (unknown : k.lookup d = none) :
    edge k n (.array [.nat 2,.array [d.wire,.flag c,.flag m]]) = none := by
  simp [edge,Digest.wire,Digest.read,unknown]

theorem node (ok : push hash known input = some out) :
    ∃ d tree s, out = (d,s)::known ∧ known.lookup d = none ∧
      MemberInput.identify hash input.1 1 input.2 = some d ∧
      RecordCbor.decode input.2 = some tree ∧ CoreTree.tree tree = true ∧
      measure known tree = some s := by
  simp [push,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,seen,fresh,t,read,wf,s,sz,rfl⟩ := ok
  exact ⟨d,t,s,rfl,by simp; rintro _ x hit rfl; exact fresh x hit,by simp [MemberInput.identify,MemberInput.preimage,
    MemberInput.encoded,read,wf,seen,guard],read,wf,sz⟩

theorem eachOccurrence (ok : measure known tree = some s) :
    ∃ es sizes, tree = .array [.nat 1,.flag s.conflicts,.flag s.submodules,.array es] ∧
      es.mapM (contribution known) = some sizes ∧
      s.size.files = (sizes.map Size.files).sum ∧ s.size.dirs = 1 + (sizes.map Size.dirs).sum ∧
      fits s.size := by
  unfold measure at ok
  split at ok
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨sizes,sources,numbers,computed,rfl⟩ := ok
    have totals := exactSummary computed
    exact ⟨_,_,rfl,sources,totals.1,totals.2.1,((counted _ _).mp computed).2⟩
  · contradiction

theorem bounded (ok : result hash xs = some size) : fits size := by
  have invariant : ∀ inputs (prior final : Catalog),
      (∀ item ∈ prior, fits item.2.size) →
      LogReplay.replay (push hash) prior inputs = some final →
      ∀ item ∈ final, fits item.2.size := by
    intro inputs
    induction inputs with
    | nil => intro p q inv same; cases same; exact inv
    | cons x xs ih =>
      intro p q inv hit
      obtain ⟨mid,left,right⟩ :=
        LogReplay.committedPrefixes (push hash) p q (before := [x]) (after := xs) hit
      apply ih mid q _ right
      have step : push hash p x = some mid := left
      obtain ⟨d,t,s,rfl,_,_,_,_,measured⟩ := node step
      obtain ⟨_,_,_,_,_,_,bound⟩ := eachOccurrence measured
      intro item mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact bound
      · exact inv item old
  simp only [result,build,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨rows,go,⟨id,s⟩,first,eq⟩ := ok
  have found := invariant xs [] rows (by simp) go (id,s) (List.mem_of_mem_head? first)
  cases eq
  exact found

#print axioms inlineBytes
#print axioms child
#print axioms pruned
#print axioms noMissing
#print axioms node
#print axioms eachOccurrence
#print axioms bounded

end Wvn.TreeCatalog
