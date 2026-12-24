import InventoryCut
import CheckedFrame

/- PS-WIRE-REL-01 and PS-PROJ-08. A separate inventory fold for admitted
   full frames. Resolve retirement against the pre-frame Pack, matching
   its complete five-field reference. The reference profile sorts active
   Pack keys and keeps journal order for the other two columns. -/
namespace Wvn.InventoryFold
open WireCbor (Data)
open InventoryCut (Rows Cut admitted selected schedule collect)
open ProjectionProduct (Filter)
open BundleInventory (Page)

abbrev Plans := List (Filter × List Page)
abbrev Entry := String × Data

def pack : Data → Option Entry
  | d@(.array (.text k::_)) => some (k,d)
  | _ => none

def ref : Data → Option Entry
  | d@(.array (_::.text k::_)) => some (k,d)
  | _ => none

def reference : Data → Option Data
  | .array [k,r,_,wid,kind,alg,_,_,_,_] => some (.array [r,k,kind,alg,wid])
  | _ => none

structure RowsAt where
  repos : List String := []
  packs : List Entry := []
  tombs : List Data := []
  refs : List Entry := []

def append (a b : RowsAt) : RowsAt :=
  ⟨a.repos ++ b.repos,a.packs ++ b.packs,a.tombs ++ b.tombs,a.refs ++ b.refs⟩

def additions (ps : List Data) : Option RowsAt := do
  return { packs := ← ps.mapM pack }

-- Separate physical inventory changes from the ordinal-bearing
-- redaction column. Both projections use the same validated slot.
def holdings : Data → Option RowsAt
  | .array [.text repo,.nat 2,_] => some { repos := [repo] }
  | .array [_,.nat 10,.array (_::_::_::_::_::_::_::.array ps::_)] => additions ps
  | .array [_,.nat 14,.array [_,_,_,_,_,.array ps]] => additions ps
  | .array [_,.nat 20,.array [.array _,.array ps,.array rs,_,_]] => do
    return { packs := ← ps.mapM pack, refs := ← rs.mapM ref }
  | .array [_,.nat 21,.array [.text ns,_,_,_,.array ps,.array rs,_,_]] => do
    guard (ns = "sys.packs" ∨ rs.isEmpty = true)
    return { packs := ← ps.mapM pack, refs := ← rs.mapM ref }
  | .array [_,.nat t,_] => if t ∈ [2,10,14,20,21] then none else some {}
  | _ => none

def tombstones (n : Nat) : Data → List Data
  | .array [r,.nat 20,.array [.array ids,.array _,.array _,_,_]] =>
    ids.map (fun d => .array [r,d,.nat n])
  | _ => []

def slot (n : Nat) (e : Data) : Option RowsAt := do
  let rows ← holdings e
  return {rows with tombs := tombstones n e}

-- Combine before consulting the pre-frame inventory. A sibling cannot
-- supply a Pack for a retirement in this frame.
def delta (n : Nat) (es : List Data) :=
  (es.mapM (slot n)).map fun xs => xs.foldr append {}

def retire (s : RowsAt) (r : Entry) :=
  ((s.packs.lookup r.1).bind reference).any (RecordEquality.same 32 r.2)

def unique (s d : RowsAt) := decide (
  (s.repos ++ d.repos).Nodup ∧ (d.refs.map Prod.fst).Nodup ∧
  ((s.refs ++ s.packs ++ d.packs).map Prod.fst).Nodup)

def apply (s d : RowsAt) : RowsAt :=
  let keys := d.refs.map Prod.fst
  ⟨s.repos ++ d.repos,
    s.packs.filter (fun p => decide (p.1 ∉ keys)) ++ d.packs,
    s.tombs ++ d.tombs, s.refs ++ d.refs⟩

def fold (s d : RowsAt) : Option RowsAt := do
  guard (unique s d && d.refs.all (retire s))
  return apply s d

def materialize (s : RowsAt) (ps : Plans) : Cut :=
  ⟨s.repos.mergeSort,⟨(s.packs.mergeSort fun a b => decide (a.1 ≤ b.1)).map Prod.snd,
    s.tombs,s.refs.map Prod.snd⟩,ps⟩

def propose (s : RowsAt) (n : Nat) (es : List Data) (plans : Plans) : Option RowsAt := do
  let d ← delta n es
  let t ← fold s d
  guard (admitted (materialize t plans))
  return t

theorem commit (ok : propose s n es ps = some t) :
    (∃ d, delta n es = some d ∧ fold s d = some t) ∧ admitted (materialize t ps) = true := by
  simp [propose,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,a,b,c⟩ := ok
  exact ⟨⟨d,a,b⟩,c⟩

theorem preFrame (ok : fold s d = some t) (m : r ∈ d.refs) :
    ∃ p, s.packs.lookup r.1 = some p ∧ reference p = some r.2 := by
  simp [fold,guard,Option.bind_eq_some_iff] at ok
  have found := ok.1.2 r.1 r.2 m
  simp [retire,Option.any_eq_true,Option.bind_eq_some_iff] at found
  obtain ⟨_,⟨p,h,e⟩,same⟩ := found
  rw [← RecordEquality.equal same] at e
  exact ⟨p,h,e⟩

theorem noReuse (ok : fold s d = some t) (m : p ∈ d.packs) :
    p.1 ∉ (s.refs ++ s.packs).map Prod.fst := by
  simp [fold,guard,Option.bind_eq_some_iff] at ok
  have nodup := (of_decide_eq_true ok.1.1).2.2
  rw [List.map_append,List.nodup_append] at nodup
  exact fun fresh => nodup.2.2 _ fresh _ (List.mem_map_of_mem m) rfl

theorem present (ok : fold s d = some t) :
    x ∈ t.packs ↔ (x ∈ s.packs ∧ x.1 ∉ d.refs.map Prod.fst) ∨ x ∈ d.packs := by
  simp [fold,guard,Option.bind_eq_some_iff] at ok
  rw [← ok.2]
  simp [apply]

theorem sorted (s : RowsAt) (ps : Plans) :
    r ∈ (materialize s ps).repos ↔ r ∈ s.repos := by
  simp [materialize]

theorem active (s : RowsAt) (ps : Plans) :
    p ∈ (materialize s ps).view.packs ↔ ∃ k, (k,p) ∈ s.packs := by
  simp [materialize]

theorem exact (ok : propose s n es ps = some t) (repo : r ∈ t.repos) :
    collect (schedule (materialize t ps) (some r)) =
      selected (materialize t ps).view (some r) :=
  (InventoryCut.one (commit ok).2 (f:=some r)
    (by simp [InventoryCut.scopes,ProjectionProduct.filters,sorted,repo])).1.symm

theorem historyOrder (ok : fold s d = some t) :
    t.tombs = s.tombs ++ d.tombs ∧ t.refs = s.refs ++ d.refs := by
  simp [fold,guard,Option.bind_eq_some_iff] at ok
  rw [← ok.2]
  exact ⟨rfl,rfl⟩

#print axioms commit
#print axioms preFrame
#print axioms noReuse
#print axioms present
#print axioms sorted
#print axioms active
#print axioms exact
#print axioms historyOrder

end Wvn.InventoryFold
