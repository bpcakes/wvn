import DerivedBounds

/- PS-WIRE-DER-01. The path and name order uses their decoded UTF-8.
   Check the flat stream across segment boundaries. The cursor counts
   tuples, so two occurrences in one document can cross a segment. -/
namespace Wvn.SymbolPages
open WireCbor (Data)
open DerivedBounds (capacity representable)
abbrev Key := List UInt8 × Nat × Nat × Nat × List UInt8

def key : Data → Option Key
  | .array [.text path,.text name,.nat kind,.nat a,.nat b] => do
    guard (SignedRecords.path (.text path) && kind ≤ 7 && representable name.toUTF8.size a b)
    return (path.toUTF8.toList,a,b,kind,name.toUTF8.toList)
  | _ => none

def leKey : Key → Key → Bool
  | (x,a,b,k,n),(y,c,d,l,m) =>
    if x ≠ y then decide (x < y)
    else if a ≠ c then decide (a < c)
    else if b ≠ d then decide (b < d)
    else if k ≠ l then decide (k < l)
    else decide (n ≤ m)

def empty : Data → Bool | .null => true | _ => false

def after (p : Option Key) (x : Key) := p.all (fun y => leKey y x)

def ordered (p : Option Key) : List Key → Bool
  | [] => true
  | x :: xs => after p x && ordered (some x) xs

def page (start : Nat) (last : Data) : Data → Bool
  | segment@(.array [_,_,.nat i,.array xs]) =>
    CoreDerived.symbol segment &&
    decide (start = i * 65536 ∧ start + xs.length ≤ capacity ∧
      (start = 0 ↔ empty last = true)) &&
    (if start = 0 then true else (key last).isSome) &&
    (xs.mapM key).any (ordered (key last))
  | _ => false

theorem join (rows more : List Key) (p : Option Key) :
    ordered p (rows ++ more) = (ordered p rows && ordered (rows.getLast?.or p) more) := by
  induction rows generalizing p with
  | nil => simp [ordered]
  | cons x xs ih =>
    rw [List.cons_append,ordered,ordered,ih,Bool.and_assoc]
    cases xs with
    | nil => simp
    | cons y ys =>
      cases h : (y::ys).getLast? with
      | none => simp at h
      | some z => simp [h,Option.or]

theorem cut (ok : page start last (.array [v,d,.nat i,.array xs]) = true) :
    start = i * 65536 ∧ start + xs.length ≤ capacity ∧
      (start = 0 ↔ last = .null) ∧ (start ≠ 0 → (key last).isSome = true) ∧
      ∃ keys, xs.mapM key = some keys ∧ ordered (key last) keys = true := by
  simp only [page,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,⟨a,b,c⟩⟩,known⟩,bound⟩ := ok
  refine ⟨a,b,by cases last <;> simpa [empty] using c,fun h => by simpa [h] using known,?_⟩
  cases e : xs.mapM key with
  | none => simp [e] at bound
  | some ks => exact ⟨ks,rfl,by simpa [e] using bound⟩

theorem symbol (ok : key (.array [.text p,.text name,.nat k,.nat a,.nat b]) = some row) :
    name.toUTF8.size ≤ 1024 ∧ a ≤ b ∧ b < LogBounds.M ∧
    row = (p.toUTF8.toList,a,b,k,name.toUTF8.toList) := by
  simp [key,guard,representable,Option.bind_eq_some_iff] at ok
  simp
  grind

theorem noWrapping {row : Key} (beyond : LogBounds.M ≤ a) :
    key (.array [.text p,.text name,.nat k,.nat a,.nat b]) ≠ some row := by
  intro allowed
  have := symbol allowed
  omega

#print axioms join
#print axioms cut
#print axioms symbol
#print axioms noWrapping

end Wvn.SymbolPages
