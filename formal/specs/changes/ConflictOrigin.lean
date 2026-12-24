import SubmitJoin

/- PS-WIRE-TREE-01/02. Index the ordered positive occurrences. The
   origin travels with its own term even when two terms have identical
   file bytes or the same pair occurs at several positions. -/
namespace Wvn.ConflictOrigin
open WireCbor (Data)
open BonsaiProjection (Change)
open SubmitJoin (issue resolve)
open SubmitClosure (complete)

def value (base : Data) (xs : List Data) : Data := .array [.nat 4,.array [base,.array xs]]
def side (term origin : Data) : Data := .array [term,origin]
def edit (p : List String) (base : Data) (xs : List Data) : Change :=
  ⟨p,some (value base xs),none,none⟩

theorem submitted (ok : issue i c v req entry = some grants)
    (read : resolve i c req entry = some e) (changed : edit p base xs ∈ e.header.edits) :
    (p,value base xs) ∈ e.after :=
  (SubmitJoin.exactPost ok read _).mpr (BonsaiProjection.inserted changed rfl)

theorem origin (h : side term x = side term' y) : term = term' ∧ x = y := by
  simpa [side] using h

theorem unique (h : value b xs = value b' ys) : b = b' ∧ xs = ys := by
  simpa [value] using h

variable {i j : Nat}

theorem positions (h : value b xs = value b' ys)
    (left : xs[i]? = some (side term x)) (right : ys[i]? = some (side term' y)) :
    term = term' ∧ x = y := by
  cases (unique h).2
  exact origin (Option.some.inj (left.symm.trans right))

-- Equality of one term alone does not permit exchanging its origins.
theorem distinct (change : x ≠ y) (atX : xs[i]? = some (side term x))
    (atY : ys[i]? = some (side term y)) : value b xs ≠ value b' ys :=
  fun eq => change (positions eq atX atY).2

theorem multiplicity (h : value b xs = value b' ys)
    (a : xs[i]? = some row) (c : xs[j]? = some row) (neq : i ≠ j) :
    i ≠ j ∧ ys[i]? = some row ∧ ys[j]? = some row := by
  cases (unique h).2
  exact ⟨neq,a,c⟩

theorem canonicalBytes (a : RecordCbor.decode raw = some (value b xs))
    (c : RecordCbor.decode other = some (value b' ys))
    (change : x ≠ y) (atX : xs[i]? = some (side term x))
    (atY : ys[i]? = some (side term y)) : raw ≠ other := by
  intro eq
  cases eq
  exact distinct (b := b) (b' := b') change atX atY (Option.some.inj (a.symm.trans c))

theorem closed (ok : issue source c v req entry = some grants)
    (read : resolve source c req entry = some e) (changed : edit p base xs ∈ e.header.edits)
    (atFile : xs[j]? = some (side (.array [.nat 0,item]) author)) :
    ∃ slot cuts, SubmitCatalog.slot entry = some slot ∧ SubmitCatalog.cuts source slot = some cuts ∧
      SubmitClosure.file cuts.active item = true := by
  obtain ⟨s,cs,_,_,_,_,pos,cut,_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ := SubmitJoin.physical read
  have full := SubmitClosure.eachLeaf all (submitted ok read changed)
  exact ⟨s,cs,pos,cut,SubmitClosure.positive full (List.mem_of_getElem? atFile)⟩

#print axioms submitted
#print axioms origin
#print axioms unique
#print axioms positions
#print axioms distinct
#print axioms multiplicity
#print axioms canonicalBytes
#print axioms closed

end Wvn.ConflictOrigin
