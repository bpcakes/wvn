import CatalogClosure
import TreeReader
/- Recover referenced data from exactly the selected physical inventory.
   Only the whole-Blob representation of a noncanonical LFS pointer
   is handled here. Return no result for unsupported pointer encodings. -/
namespace Wvn.CatalogTree
open WireCbor CatalogClosure

def term : Data → List File
  | .array [.nat 0,.array [.bytes b,.bytes r,.flag c,_,.nat n]] => [⟨b,r,c,n⟩]
  | _ => []

def references : Data → List File
  | .array [.nat 4,.array [base,.array sides]] => term base ++ sides.flatMap (term ∘ TreeWire.sideTerm)
  | d => term d

theorem eachSide (hit : side ∈ sides) (fileRef : f ∈ term (TreeWire.sideTerm side)) :
    f ∈ references (.array [.nat 4,.array [base,.array sides]]) := by
  simp only [references,List.mem_append,List.mem_flatMap]
  exact .inr ⟨side,hit,fileRef⟩

theorem baseSide (fileRef : f ∈ term base) :
    f ∈ references (.array [.nat 4,.array [base,.array sides]]) :=
  List.mem_append_left _ fileRef

def trees (v : MemberDecode.View) : TreeReader.Store := ⟨v.digest,MemberDecode.get v 1⟩

def all (v : MemberDecode.View) (g : FastCDC.Gear) (d : Data) :=
  (references d).all fun f => (file v g f).isSome

def read (v : MemberDecode.View) (g : FastCDC.Gear) (root : ByteArray) : Option TreeReader.View := do
  let t ← TreeReader.read (trees v) root
  guard (t.rows.all fun x => all v g x.2)
  return t

theorem coverage (ok : read v g root = some t)
    (visible : TreeReader.Resolves (trees v) t.node path value)
    (ref : f ∈ references value) :
    ∃ bytes, file v g f = some bytes ∧ v.digest bytes = f.blob ∧ bytes.size = f.size := by
  simp [read,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  have there := ((TreeReader.exact ok.1).2.2.2 _ _).mpr visible
  have h := List.all_eq_true.mp (ok.2 _ _ there) f ref
  obtain ⟨bytes,good⟩ := Option.isSome_iff_exists.mp h
  exact ⟨bytes,good,(content good).2.2,(content good).2.1⟩

def verifyEdit (v : MemberDecode.View) (g : FastCDC.Gear) (d : Data) :=
  let pointers := match d with
  | .array [.nat 0,.array [_,_,_,_,_,_,.bytes b]] => (MemberDecode.get v 3 b).isSome
  | _ => true
  pointers && (RevisionWire.content d).all (all v g)

def revision (v : MemberDecode.View) (g : FastCDC.Gear) (repo : String)
    (key root : ByteArray) : Option TreeReader.View := do
  let raw ← MemberDecode.get v 6 key
  guard (RevisionWire.binds v.digest repo key raw)
  let .array [_,_,_,_,_,.map edits,.bytes tree,_,_,_,_,_] ← ProtocolCbor.read raw | none
  guard (tree = root ∧ edits.all (fun e => verifyEdit v g e.2) = true)
  read v g root

theorem header (ok : revision v g repo key root = some t) :
    read v g root = some t ∧
    ∃ raw, MemberDecode.get v 6 key = some raw ∧ RevisionWire.binds v.digest repo key raw = true ∧
      ∃ edits a b c e f h i j k l, ProtocolCbor.Canonical raw
        (.array [a,b,c,e,f,.map edits,.bytes root,h,i,j,k,l]) ∧
          ∀ pair ∈ edits, verifyEdit v g pair.2 = true := by
  simp [revision,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨raw,hit,verified,_,doc,more⟩ := ok
  split at more
  · simp [Option.bind_eq_some_iff,List.all_eq_true] at more
    obtain ⟨⟨rfl,valid⟩,opened⟩ := more
    exact ⟨opened,raw,hit,verified,_,_,_,_,_,_,_,_,_,_,_,ProtocolCbor.exact.mp doc,fun pair h => valid pair.1 pair.2 h⟩
  · contradiction

#print axioms eachSide
#print axioms baseSide
#print axioms coverage
#print axioms header
end Wvn.CatalogTree
