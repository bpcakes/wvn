import VisibleTree
import ZstdHeader
/- sharded WIRE-PACK-01 and sharded MUT-READ-01. Two physical copies of one Tree
   need not have identical bytes. A commitment verifies the selected
   stream. Canonical choice across copies is a separate premise. -/
namespace Wvn.FrameSelection
open ProjectedStream

structure Copy where
  header : Header
  parts : List Part
  plain : ByteArray
  checksum : Bool

def frame (d : ByteArray → ByteArray) (path : String) (plain zstd : ByteArray)
    (decode : ByteArray → Option ByteArray) : Option Copy := do
  let z ← ZstdHeader.parse zstd.toList
  guard (ZstdHeader.beforeDecode ⟨0,zstd.size+3,plain.size,1⟩ z)
  guard (z.flag = 1 ∧ 64 < plain.size ∧ zstd.size < plain.size ∧ decode zstd = some plain)
  let raw := [1,1,1].append zstd.toList
  let h : Header := ⟨some path,true,raw.length,d ⟨raw.toArray⟩⟩
  guard (valid h)
  return ⟨h,publish h raw,plain,z.checksum⟩

theorem complete (ok : frame d path plain zstd decode = some c) :
    c.plain = plain ∧ decode zstd = some plain ∧
    finish (fun h xs => decide (d ⟨xs.toArray⟩ = h.digest)) maxPart c.header c.parts =
      some (1::1::1::zstd.toList) := by
  simp only [frame,guard,bind,pure,failure,Option.bind_eq_some_iff] at ok
  obtain ⟨z,_,_,_,_,packed,_,valid,same⟩ := ok
  cases Option.some.inj same
  split at packed <;> try contradiction
  rename_i facts
  split at valid <;> try contradiction
  rename_i h
  exact ⟨rfl,facts.2.2.2,roundtrip h rfl (by simp)⟩

theorem payload (ok : frame d path plain zstd decode = some c) :
    flatten c.parts = 1::1::1::zstd.toList :=
  (ProjectedStream.exact (complete ok).2.2).2.2.1.symm

theorem observable (one : frame d path plain z1 decode = some a)
    (two : frame d path plain z2 decode = some b) (different : z1.toList ≠ z2.toList) :
    a.plain = b.plain ∧ a.parts.map wire ≠ b.parts.map wire := by
  refine ⟨(complete one).1.trans (complete two).1.symm,?_⟩
  intro same
  have eq := congrArg (List.filterMap fields) same
  have parts : a.parts = b.parts := by simpa [List.filterMap_map,Function.comp_def,codec] using eq
  have h := payload one
  rw [parts,payload two] at h
  simp_all

theorem stable (one : frame d path plain z decode = some a)
    (two : frame d path plain z decode = some b) :
    a.parts.map wire = b.parts.map wire := by
  cases Option.some.inj (one.symm.trans two)
  rfl

def compare (s : TreeReader.Store) (c : TokenWire.Claims) (key : ByteArray) (path : String)
    (decode : ByteArray → Option ByteArray) (z1 z2 : ByteArray) : Option (List Nat) := do
  let p ← RepoPath.normalized path.toUTF8
  let (_,n,true) ← VisibleTree.query s key c p true | none
  let a ← frame s.digest path n.raw z1 decode
  let b ← frame s.digest path n.raw z2 decode
  return [a.header.total,b.header.total,a.checksum.toNat,b.checksum.toNat,
    (decide (flatten a.parts = flatten b.parts)).toNat]

#print axioms complete
#print axioms payload
#print axioms observable
#print axioms stable
end Wvn.FrameSelection
