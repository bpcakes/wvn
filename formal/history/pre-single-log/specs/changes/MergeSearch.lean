import Projections
import Authority
/- §5. A restricted immutable map and an order-sensitive context. Host
   language interpretation is separate. A parser has to justify this
   projection, including import binding resolution and effect order. -/
namespace Wvn.MergeSearch
open Projection

inductive Construct where
  | json | toml | rustItem | rustUse | importSpecifier
  | importDeclaration | enumVariant | structField | matchArm | sequence | array | sql | other
  deriving DecidableEq

structure Site where
  category : Construct
  sameDeclaration : Prop
  existing : Prop
  uniqueBindings : Prop
  modifiersPreserved : Prop
  outsideMacro : Prop
  nonWildcard : Prop

def eligible (s : Site) :=
  match s.category with
  | .json | .toml => s.sameDeclaration ∧ s.uniqueBindings
  | .rustItem => s.outsideMacro ∧ s.modifiersPreserved ∧ s.uniqueBindings
  | .rustUse => s.nonWildcard ∧ s.uniqueBindings
  | .importSpecifier => s.existing ∧ s.sameDeclaration ∧ s.uniqueBindings ∧ s.modifiersPreserved
  | _ => False

structure Snapshot where
  bindings : Nat → Option Nat
  ordered : List Nat

open Classical in
noncomputable def edit (s : Snapshot) (next : Nat → Option Nat) (keys : Nat → Prop) :=
  {s with bindings := overlay s.bindings next keys}

open Classical in
noncomputable def merge (site : Site) (base : Snapshot) (l r : Nat → Option Nat) (a b : Nat → Prop) :=
  if eligible site ∧ (∀ k, a k → ¬ b k) then some (edit (edit base l a) r b) else none

variable {site : Site} {base out : Snapshot} {l r : Nat → Option Nat} {a b : Nat → Prop}

theorem orderSafe (pass : merge site base l r a b = some out) :
    eligible site ∧ out.ordered = base.ordered ∧ out = edit (edit base r b) l a ∧
    ∀ k, (a k → out.bindings k = l k) ∧ (b k → out.bindings k = r k) ∧
      (¬a k → ¬b k → out.bindings k = base.bindings k) := by
  unfold merge at pass
  split at pass
  · rename_i h
    cases Option.some.inj pass
    refine ⟨h.1,rfl,?_,?_⟩
    · simp [edit,commute _ _ _ _ _ (fun k ha hb => False.elim (h.2 k ha hb))]
    · intro k
      by_cases ha : a k
      · by_cases hb : b k
        · exact False.elim (h.2 k ha hb)
        · simp [edit,overlay,ha,hb]
      · by_cases hb : b k <;> simp [edit,overlay,ha,hb]
  · contradiction

theorem sameKey (left : a k) (right : b k) : merge site base l r a b = none := by
  apply if_neg
  exact fun h => h.2 k left right

theorem alwaysConflict (risk : site.category ∈ [Construct.importDeclaration,.enumVariant,.structField,
    .matchArm,.sequence,.array,.sql,.other]) : merge site base l r a b = none := by
  have wrong : ¬eligible site := by
    cases e : site.category <;> simp [e] at risk <;> simp [eligible,e]
  simp [merge,wrong]

theorem sameImport (pass : merge site base l r a b = some out)
    (specifier : site.category = .importSpecifier) :
    site.existing ∧ site.sameDeclaration ∧ site.uniqueBindings ∧ site.modifiersPreserved := by
  simpa [eligible,specifier] using (orderSafe pass).1

-- The symbol key is (file, resolved symbol), scoped to one Repository.
abbrev Symbol := Nat × Nat
abbrev Symbols := Symbol → Option Nat
def changed (a b : Symbols) (k : Symbol) := a k ≠ b k
def overlap (base a b : Symbols) := ∃ k, changed base a k ∧ changed base b k

theorem overlapExact (base a b : Symbols) :
    overlap base a b ↔ ∃ file symbol, base (file,symbol) ≠ a (file,symbol) ∧
      base (file,symbol) ≠ b (file,symbol) := by
  simp [overlap,changed,Prod.exists]

-- Require exact matching after a logically complete posting filter. A
-- match implies every search term, including short or empty queries.
variable {V T : Type}
def results (db : Authority.DB V) (post : T → Authority.Place → Prop)
    (allowed : Authority.Place → Prop) (terms : List T) (hit : V → Prop) (p : Authority.Place) :=
  allowed p ∧ (∀ t, t ∈ terms → post t p) ∧ ∃ v, db p = some v ∧ hit v

theorem exactSearch (tokens : V → T → Prop) (initial now : Authority.DB V)
    (delta : Authority.Place → Prop) (complete : ∀ p, ¬delta p → initial p = now p)
    (allowed : Authority.Place → Prop) (terms : List T) (hit : V → Prop)
    (necessary : ∀ v, hit v → ∀ t, t ∈ terms → tokens v t) (p : Authority.Place) :
    results now (postings (scan tokens initial) (scan tokens now) delta) allowed terms hit p ↔
    allowed p ∧ ∃ v, now p = some v ∧ hit v := by
  rw [indexMatchesScan tokens initial now delta complete]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨ok,v,file,found⟩
    exact ⟨ok,fun t inTerms => ⟨v,file,necessary _ found t inTerms⟩,v,file,found⟩

#print axioms orderSafe
#print axioms sameKey
#print axioms alwaysConflict
#print axioms sameImport
#print axioms overlapExact
#print axioms exactSearch
end Wvn.MergeSearch
