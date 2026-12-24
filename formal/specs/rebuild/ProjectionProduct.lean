import KernelEvent
import SequenceWire
import RecordEquality
import LogReplay
/- PS-PROJ-00..08. Each coordinate is a *value*, not a touched bit.
   Length occurs in both M1 and M2. A materializer must justify the
   footprint vector, verified checkpoints, recomputed fold equality,
   selected periods and the roster-indexed bundle results. A theorem
   about this product alone is not a proof of all eight Next relations. -/
namespace Wvn.ProjectionProduct
open SequenceWire (Digest)
abbrev Family := Fin 8

-- The numeric order is shared with the independent replay observer.
def indices : Family → List Nat
  | 0 => [0,1,2,3,4,5]
  | 1 => [0,6,7,8]
  | 2 => [9,10,11,12,13]
  | 3 => [14,15,16,17,18,19,20,21,22]
  | 4 => [23,24,25,26,27,28,29]
  | 5 => [30,31,32,33,34,35]
  | 6 => [36,37,38,39]
  | 7 => [40]

def families := List.finRange 8
variable {α β : Type}

abbrev Store (α : Type) := Nat → α
def project (s : Store α) (m : Family) := (indices m).map s

def localEq (s t : Store α) (m : Family) := ∀ i ∈ indices m, s i = t i

theorem bounded : ∀ m : Family, ∀ k ∈ indices m, k < 41 := by decide
theorem complete : families.flatMap indices =
    [0,1,2,3,4,5,0] ++ List.range' 6 35 := by decide
theorem index (bound : i < 41) : ∃ m : Family, i ∈ indices m := by
  have hit : i ∈ families.flatMap indices := by
    rw [complete,List.mem_append]
    by_cases h : i < 6
    · left; simp; omega
    · exact .inr (List.mem_range'.mpr ⟨i-6,by omega,by simp; omega⟩)
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hit
  exact ⟨_,h⟩

theorem between : project s m = project t m ↔ localEq s t m := by
  simp [project,List.map_inj_left,localEq]

def footprint (s t : Store α) (keys : List Nat) := ∀ k, s k ≠ t k → k ∈ keys

theorem disjoint (writes : footprint s t keys)
    (miss : ∀ k ∈ indices m, k ∉ keys) : project s m = project t m := by
  apply between.mpr
  exact fun k hit => Classical.byContradiction fun diff => miss k hit (writes k diff)

theorem lossless (same : ∀ m, project s m = project t m) (bound : i < 41) : s i = t i := by
  obtain ⟨m,hit⟩ := index bound
  exact between.mp (same m) i hit

theorem changed (diff : s i ≠ t i) (member : i ∈ indices m) :
    project s m ≠ project t m := fun e => diff (between.mp e i member)

theorem appendLength (increase : s 0 ≠ t 0) :
    project s 0 ≠ project t 0 ∧ project s 1 ≠ project t 1 :=
  ⟨changed increase (by decide),changed increase (by decide)⟩

-- The extra obligation on *changed* projections cannot be replaced by
-- a footprint test or by naming the corresponding TLA+ module.
abbrev Relations (α : Type) := Family → List α → List α → Prop
def simulates (next : Relations α) (s t : Store α) (m : Family) :=
  project s m = project t m ∨ next m (project s m) (project t m)

variable {step : Store α → β → Option (Store α)} {next : Relations α}

def LocalProof (step : Store α → β → Option (Store α)) (next : Relations α) :=
  ∀ s input t, step s input = some t → ∀ m, project s m ≠ project t m →
    next m (project s m) (project t m)

inductive Path (next : Relations α) (m : Family) : List α → List α → Prop where
  | empty : Path next m a a
  | advance : next m a b → Path next m b c → Path next m a c

theorem history (localStep : LocalProof step next) (ok : LogReplay.replay step s xs = some t)
    (m : Family) : Path next m (project s m) (project t m) := by
  induction xs generalizing s with
  | nil => cases ok; exact .empty
  | cons x xs ih =>
    obtain ⟨mid,hd,tl⟩ := LogReplay.committedPrefixes step s t (before := [x]) (after := xs) ok
    by_cases idle : project s m = project mid m
    · rw [idle]; exact ih tl
    exact .advance (localStep s x mid hd m idle) (ih tl)

def observe (xs : List Digest) : Store (Option Digest) := fun i => xs[i]?
def stutter (a b : List Digest) (m : Family) := decide (project (observe a) m = project (observe b) m)
def changes (a b : List Digest) := families.map (fun m => !stutter a b m)

theorem observed (a b : List Digest) : stutter a b m = true ↔
    ∀ k ∈ indices m, a[k]? = b[k]? := by
  simp [stutter,between,observe,localEq]

def accept (a b : List Digest) (xs : List Bool) :=
  decide (a.length = 41 ∧ b.length = 41 ∧ xs = changes a b)

theorem exactFrame (ok : accept a b xs = true) :
    a.length = 41 ∧ b.length = 41 ∧ xs.length = 8 ∧ xs = changes a b := by
  obtain ⟨l,r,rfl⟩ := of_decide_eq_true ok
  exact ⟨l,r,by simp [changes,families],rfl⟩

-- PS-PROJ-08 is a map on the *current* roster, including null. A
-- verifier can return an error at an individual key. Outer none means
-- there is no genesis. Pass the whole log and the current Store and
-- View so a suffix, a redaction or a missing Pack can change the result.
abbrev Filter := Option String
structure BundleInput (α σ γ : Type) where
  log : List α
  packs : σ
  view : γ

abbrev Verify (α σ γ β : Type) := α → BundleInput α σ γ → Filter → β
variable {σ γ : Type} (repos : γ → List String) (v : Verify α σ γ β)
def filters (view : γ) : List Filter := none :: (repos view).map some

def bundle (s : BundleInput α σ γ) :=
  s.log.head?.map fun first =>
    (filters repos s.view).map fun key => (key,v first s key)

def coordinate (s : List Digest) (m : Family) :=
  WireCbor.Data.array ((indices m).filterMap fun k => s[k]?.map Digest.wire)

def aligns (a b : List Digest) (m : Family) : WireCbor.Data → Bool
  | .array [_,_,_,.text name,.array [.nat k,_],_,_,
      .map [_,(_,post),(_,pre),_,_]] =>
      decide (a.length = 41 ∧ b.length = 41 ∧ KernelEvent.machines[m.val]? = some name ∧
        k = if stutter a b m then 1 else 0) &&
      RecordEquality.same 32 pre (coordinate a m) && RecordEquality.same 32 post (coordinate b m)
  | _ => false

def event (a b : List Digest) (m : Family) (obs : List KernelEvent.Query) (raw : ByteArray) :=
  (RecordCbor.decode raw).any fun value => KernelEvent.check obs value && aligns a b m value

theorem boundBytes (ok : event a b m obs bs = true) :
    ∃ d, JournalCbor.encodeAt 32 d = some bs ∧ KernelEvent.check obs d = true ∧
      aligns a b m d = true := by
  simp only [event,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨d,h,checked,exact⟩ := ok
  exact ⟨d,(RecordCbor.canonical h).1,checked,exact⟩

theorem empty (p : σ) (w : γ) : bundle repos v ⟨[],p,w⟩ = none := rfl

theorem noGenesis (s : BundleInput α σ γ) : bundle repos v s = none ↔ s.log = [] := by
  cases s with
  | mk l p w => cases l <;> simp [bundle]

theorem domain (p : σ) (w : γ) (first : α) (rest : List α) :
    (bundle repos v ⟨first::rest,p,w⟩).map (List.map Prod.fst) =
    some (none :: (repos w).map some) := by
  simp [bundle,filters,List.map_map,Function.comp_def]

theorem completeFilter {s : BundleInput α σ γ}
    (genesis : s.log.head? = some first) (member : k ∈ filters repos s.view) :
    (k,v first s k) ∈ (bundle repos v s).getD [] := by
  simp only [bundle,genesis,Option.map,Option.getD]
  exact List.mem_map.mpr ⟨_,member,rfl⟩

theorem exactlyOneResult {s : BundleInput α σ γ}
    (genesis : s.log.head? = some first) :
    (k,r) ∈ (bundle repos v s).getD [] ↔ k ∈ filters repos s.view ∧ r = v first s k := by
  simp only [bundle,genesis,Option.map,Option.getD,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,h,rfl,rfl⟩

theorem filterMatters {s t : BundleInput α σ γ}
    (sg : s.log.head? = some a) (tg : t.log.head? = some b)
    (member : k ∈ filters repos s.view) (varies : v a s k ≠ v b t k) :
    bundle repos v s ≠ bundle repos v t := by
  intro eq
  have observed := completeFilter repos v sg member
  rw [eq] at observed
  exact varies ((exactlyOneResult repos v tg).mp observed).2

theorem newRepository {s t : BundleInput α σ γ}
    (sg : s.log.head? = some a) (tg : t.log.head? = some b)
    (old : r ∉ repos s.view) (fresh : r ∈ repos t.view) :
    bundle repos v s ≠ bundle repos v t := by
  intro eq
  have h := completeFilter repos v tg (k := some r) (by simp [filters,fresh])
  rw [← eq] at h
  have := ((exactlyOneResult repos v sg).mp h).1
  simp [filters,old] at this

#print axioms bounded
#print axioms complete
#print axioms index
#print axioms between
#print axioms disjoint
#print axioms lossless
#print axioms changed
#print axioms appendLength
#print axioms history
#print axioms observed
#print axioms exactFrame
#print axioms boundBytes
#print axioms empty
#print axioms noGenesis
#print axioms domain
#print axioms completeFilter
#print axioms exactlyOneResult
#print axioms filterMatters
#print axioms newRepository

end Wvn.ProjectionProduct
