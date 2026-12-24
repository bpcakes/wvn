import ScopeRoots
import ProjectedStream
import TreeWire
/- sharded WIRE-READ-02, sharded MUT-READ-01 and sharded WIRE-VEC-03.
   Transport authentication alone cannot authorize a direct frame.
   The proof about the root applies even when the Tree is compressed. -/
namespace Wvn.ProjectionContext
open ScopeRoots ProjectedStream WireCbor

def mode (g : Grant) (p : BonsaiWire.Path) (visible dict : Bool) :=
  ProjectionWire.eligible ⟨entire g p,visible,dict⟩

theorem sound (selected : mode g p visible dict = true) :
    visible = true ∧ dict = true ∧ ∀ q : BonsaiWire.Path, p <+: q → read g q = true := by
  simp [mode,ProjectionWire.eligible] at selected
  exact ⟨selected.1.2,selected.2,coverage.mp selected.1.1⟩

theorem noRoot {c : TokenWire.Claims} (parsed : policy c = some g)
    (restricted : c.full = false) (visible dict : Bool) :
    mode g [] visible dict = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have full := (rootMeaning parsed).mp (coverage.mpr (sound allowed).2.2)
  rw [restricted] at full
  contradiction

theorem empty (g : Grant) (p : BonsaiWire.Path) (dict : Bool) : mode g p false dict = false := by
  simp [mode,ProjectionWire.eligible]

def rootPath : Option String → Option BonsaiWire.Path
  | none => some []
  | some path => RepoPath.normalized path.toUTF8

-- This is a raw-frame probe. It reads has_visible from the transmitted
-- rows, without treating those rows as proof of the server projection.
def visibleRows (root : Bool) (bytes : Bytes) : Option Bool := do
  let 1::0::1::payload := bytes | none
  let tree ← ProtocolCbor.read ⟨payload.toArray⟩
  guard (TreeWire.valid root tree)
  let .array [_,_,_,.array rows] := tree | none
  return !rows.isEmpty

theorem vector (payload : Bytes)
    (bytes : ProtocolCbor.read ⟨payload.toArray⟩ = some
      (.array [.nat 1,.flag false,.flag false,.array []])) :
    visibleRows true (1::0::1::payload) = some false := by
  simp [visibleRows,bytes,TreeWire.emptyRoot,guard]

def checkMode (c : TokenWire.Claims) (h : Header) (visible dict : Bool) : Option (List Bool) := do
  let g ← policy c
  let p ← rootPath h.path
  let z := mode g p visible dict
  return [c.full,visible,z,decide (z = h.direct)]

theorem ineligible (parsed : policy c = some g) (restricted : c.full = false)
    (n : Nat) (digest : ByteArray) (visible dict : Bool) :
    checkMode c ⟨none,true,n,digest⟩ visible dict = some [false,visible,false,false] := by
  simp [checkMode,parsed,rootPath,noRoot parsed restricted,restricted]

theorem literal (parsed : policy c = some g) (digest : ByteArray) :
    checkMode c ⟨none,true,8,digest⟩ false true = some [c.full,false,false,false] := by
  simp [checkMode,parsed,rootPath,empty]

def probe (d : ByteArray → ByteArray) (c : TokenWire.Claims) (dict : Bool)
    (rs : List ByteArray) : Option (List Bool) := do
  guard (TokenWire.grantsVerb c.verbs .read)
  let ps ← rs.mapM parse
  let p ← ps.head?
  let result ← finish (fun h xs => decide (d ⟨xs.toArray⟩ = h.digest)) maxPart p.header ps
  let vis ← visibleRows p.header.path.isNone result
  checkMode c p.header vis dict

theorem uniqueBytes (r : ProjectionWire.Request) (s : ProjectionWire.Snapshot)
    (ok : ProjectionWire.eligible r = true) (compress : List Nat → Bytes) :
    ProjectionWire.render r compress a s = ProjectionWire.render r compress b s ↔ a = b := by
  simp [ProjectionWire.render,ok]

#print axioms sound
#print axioms noRoot
#print axioms empty
#print axioms vector
#print axioms ineligible
#print axioms literal
#print axioms uniqueBytes
end Wvn.ProjectionContext
