import ProjectionCapacity

/- PS-WIRE-REL-01 and PS-PROJ-08. A proposed admission decision
   independent of the manifest signer. Materialize all three ordered
   columns from the post-frame View. Verify that every page sequence,
   including the full one, is a greedy partition of the exact selected
   rows. The caller derives the roster and View from the same fold. -/
namespace Wvn.InventoryCut
open WireCbor (Data)
open ProjectionProduct (Filter filters bundle BundleInput)
open BundleInventory (Page costs planned)
open BundleStream (Block verifyMeta)
open MetaBudget (Costs)

structure Rows where
  packs : List Data
  redactions : List Data
  retired : List Data

def collect (ps : List Page) : Rows :=
  ⟨ps.flatMap Block.packs,ps.flatMap Block.erased,ps.flatMap Block.retired⟩

def sameList := RecordEquality.pairwise (RecordEquality.same 32)

def same (x y : Rows) : Bool :=
  sameList x.packs y.packs && sameList x.redactions y.redactions && sameList x.retired y.retired

theorem identical (ok : same x y = true) : x = y := by
  obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  have eq {xs ys} (test : sameList xs ys = true) : xs = ys :=
    RecordEquality.sameList (fun _ _ h => RecordEquality.equal h) test
  have p := eq a
  have e := eq b
  have r := eq c
  cases x; cases y
  simp_all only

def packOwner : Data → Option String
  | .array (_::.text r::_) => some r
  | _ => none

def owner : Data → Option String
  | .array (.text r::_) => some r
  | _ => none

def selected (x : Rows) : Filter → Rows
  | none => x
  | some r => ⟨x.packs.filter fun t => decide (packOwner t = some r),
    x.redactions.filter fun t => decide (owner t = some r),
    x.retired.filter fun t => decide (owner t = some r)⟩

theorem localRows (x : Rows) (r : String) :
    (∀ e, e ∈ (selected x (some r)).packs ↔ e ∈ x.packs ∧ packOwner e = some r) ∧
    (∀ e, e ∈ (selected x (some r)).redactions ↔ e ∈ x.redactions ∧ owner e = some r) ∧
    (∀ e, e ∈ (selected x (some r)).retired ↔ e ∈ x.retired ∧ owner e = some r) := by
  simp [selected]

def known (rs : List String) (rows : Rows) :=
  rows.packs.all (fun e => (packOwner e).any fun r => decide (r ∈ rs)) &&
    (rows.redactions ++ rows.retired).all fun e => (owner e).any fun r => decide (r ∈ rs)

def page (raw : ByteArray) : Option Page := do
  let d ← RecordCbor.decode raw
  guard (CompanionRecords.metaPage d)
  let .array [_,.nat i,.array ps,.array es,.array rs] := d | none
  return ⟨i,ps,es,rs,raw.size⟩

def source (raw : ByteArray) : Option Rows := do
  let .array [.array ps,.array es,.array rs] ← RecordCbor.decode raw | none
  return ⟨ps,es,rs⟩

-- Page arrays include their index, encoded sizes and empty columns.
structure Cut where
  repos : List String
  view : Rows
  plans : List (Filter × List Page)

def scopes (c : Cut) := filters Cut.repos c

def schedule (c : Cut) (f : Filter) := (c.plans.lookup f).getD []

def test (x : Rows) (ps : List Page) :=
  verifyMeta x.packs.length x.redactions.length x.retired.length ps &&
    planned ps && same x (collect ps)

def admitted (c : Cut) :=
  decide (c.repos.Nodup ∧ c.plans.map Prod.fst = scopes c) && known c.repos c.view &&
  (scopes c).all fun q => test (selected c.view q) (schedule c q)

theorem one (ok : admitted c = true) (key : f ∈ scopes c) :
    let x := selected c.view f
    let ps := schedule c f
    x = collect ps ∧ verifyMeta x.packs.length x.redactions.length x.retired.length ps = true ∧
      ∃ ns, ps.mapM costs = some ns ∧ InventoryPlan.accepted ns = true := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ key
  simp only [test,planned,Bool.and_eq_true,Option.any_eq_true] at checked
  exact ⟨identical checked.2,checked.1.1,checked.1.2⟩

theorem full (ok : admitted c = true) : collect (schedule c none) = c.view :=
  (one ok (f:=none) (by simp [scopes,filters])).1.symm

theorem projected (ok : admitted c = true) (repo : r ∈ c.repos) :
    collect (schedule c (some r)) = selected (collect (schedule c none)) (some r) := by
  rw [full ok]
  exact (one ok (f:=some r) (by simp [scopes,filters,repo])).1.symm

theorem included (ok : admitted c = true) (repo : r ∈ c.repos) :
    (∀ e, e ∈ (collect (schedule c (some r))).packs ↔ e ∈ c.view.packs ∧ packOwner e = some r) ∧
    (∀ e, e ∈ (collect (schedule c (some r))).redactions ↔
      e ∈ c.view.redactions ∧ owner e = some r) ∧
    (∀ e, e ∈ (collect (schedule c (some r))).retired ↔ e ∈ c.view.retired ∧ owner e = some r) := by
  rw [projected ok repo,full ok]
  exact localRows _ _

def shape (c : Cut) (f : Filter) : List Costs :=
  ((schedule c f).mapM costs).getD []

theorem allFilters (ok : admitted c = true) :
    InventoryPlan.allScopes c.repos (shape c) = true := by
  have checked : ∀ f ∈ scopes c, InventoryPlan.accepted (shape c f) = true := by
    intro f key
    obtain ⟨ns,measure,valid⟩ := (one ok key).2.2
    simpa [shape,measure] using valid
  apply InventoryPlan.required.mpr
  exact ⟨checked none (by simp [scopes,filters]),fun r hr =>
    checked (some r) (by simp [scopes,filters,hr])⟩

-- Reuse an already verified local partition if the selected rows
-- are unchanged. This fact includes ordering and duplicate positions.
theorem unchanged (valid : admitted c = true) (key : f ∈ scopes c)
    (eq : selected fresh f = selected c.view f) :
    test (selected fresh f) (schedule c f) = true := by
  rw [eq]
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 _ key

abbrev State := Option Cut
inductive Event
  | proposed (cut : Cut)
  | localStep

def step (s : State) : Event → Option State
  | .proposed c => if admitted c then some (some c) else none
  | .localStep => some s

def safe (s : State) := ∀ c, s = some c → admitted c = true

theorem preserved (before : safe s) (action : step s e = some t) : safe t := by
  cases e with
  | localStep => cases action; exact before
  | proposed c =>
    simp [step] at action
    obtain ⟨guarded,rfl⟩ := action
    simpa [safe] using guarded

theorem history (initial : safe s) (ok : LogReplay.replay step s es = some t) : safe t := by
  induction es generalizing s with
  | nil => cases ok; exact initial
  | cons e es ih =>
    obtain ⟨v,left,right⟩ := LogReplay.committedPrefixes _ s t (before:=[e]) (after:=es) ok
    exact ih (preserved initial left) right

theorem everyCut (ok : LogReplay.replay step none (before ++ after) = some t) :
    ∃ middle, LogReplay.replay step none before = some middle ∧ safe middle ∧
      LogReplay.replay step middle after = some t := by
  obtain ⟨m,left,right⟩ := LogReplay.committedPrefixes _ _ _ ok
  exact ⟨m,left,history (by simp [safe]) left,right⟩

theorem restart (bound : LogReplay.Valid step none es cp)
    (ok : LogReplay.restore step cp es = some (some c)) :
    InventoryPlan.allScopes c.repos (shape c) = true := by
  rw [LogReplay.checkpoint bound] at ok
  exact allFilters (history (by simp [safe]) ok c rfl)

theorem exported {s : BundleInput α σ Cut} (present : s.log.head? = some genesis)
    (ok : admitted s.view = true) (key : f ∈ scopes s.view) :
    (f,true) ∈ (bundle Cut.repos
      (ProjectionCapacity.evaluate (fun z => shape z.view)) s).getD [] :=
  (ProjectionCapacity.each Cut.repos (fun z => shape z.view) present (allFilters ok) f key).1

#print axioms identical
#print axioms localRows
#print axioms one
#print axioms full
#print axioms projected
#print axioms included
#print axioms allFilters
#print axioms unchanged
#print axioms preserved
#print axioms history
#print axioms everyCut
#print axioms restart
#print axioms exported

end Wvn.InventoryCut
