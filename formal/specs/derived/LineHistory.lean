import CoreDerived
import Closure
/- PS-WIRE-DER-01. Model an immutable, topologically numbered prefix.
   Names, lines, Revisions and metadata use equality-preserving indices.
   Alignment within a parent is a histogram-diff input. CopyInfo names
   a specific source file. Resolve ties across parents in the canonical
   base-first order, independent of the order of the input matches. -/
namespace Wvn.LineHistory
open Graph

structure Site where
  vertex : Nat
  path : Nat
  line : Nat
  deriving DecidableEq

structure Attribution where
  revision : Nat
  change : Nat
  intent : Nat
  task : Option Nat
  provenance : Nat
  deriving DecidableEq

structure Index where
  parents : Nat → List Nat
  copied : Nat → Nat → Option (Nat × Nat)
  align : Site → List Site
  content : Site → Option Nat
  source : Nat → Attribution

def follows (db : Index) (x y : Site) :=
  match db.copied x.vertex x.path with
  | none => decide (y.vertex ∈ db.parents x.vertex ∧ y.path = x.path)
  | some fromFile => decide ((y.vertex,y.path) = fromFile)

def eligible (db : Index) (x y : Site) :=
  decide (y.vertex < x.vertex) && follows db x y &&
    (db.content x).isSome && decide (db.content x = db.content y)

def inputs (db : Index) (x : Site) :=
  match db.copied x.vertex x.path with
  | none => db.parents x.vertex
  | some fromFile => [fromFile.1]

def byParent (db : Index) (x : Site) (v : Nat) :=
  (db.align x).filter (fun y => y.vertex == v)

def ordered (db : Index) (x : Site) :=
  (inputs db x).flatMap (byParent db x)

def step (db : Index) (x : Site) := (ordered db x).find? (eligible db x)

theorem parentFirst (eq : inputs db x = earlier ++ v::later)
    (miss : ∀ u ∈ earlier, ∀ z ∈ byParent db x u, eligible db x z = false)
    (found : (byParent db x v).find? (eligible db x) = some y) :
    step db x = some y ∧ y.vertex = v := by
  have skipped : (earlier.flatMap (byParent db x)).find? (eligible db x) = none := by
    apply List.find?_eq_none.mpr
    intro z h
    obtain ⟨parent,a,b⟩ := List.mem_flatMap.mp h
    rw [miss _ a _ b]
    simp
  have selected := List.mem_of_find?_eq_some found
  refine ⟨?_,beq_iff_eq.mp (List.mem_filter.mp selected).2⟩
  rw [step,ordered,eq,List.flatMap_append,List.flatMap_cons,
    List.find?_append,skipped,List.find?_append,found]
  rfl

def first (db : Index) : Nat → Site → Option Site
  | 0,x => if (step db x).isNone then some x else none
  | n+1,x => match step db x with
    | none => some x
    | some y => first db n y

def origin (db : Index) (x : Site) : Option Site :=
  if (db.content x).isSome then first db x.vertex x else none

def blame (db : Index) (x : Site) := (origin db x).map fun y => db.source y.vertex

def Link (db : Index) (x y : Site) := y ∈ db.align x ∧ eligible db x y = true

theorem priority (hit : step db x = some y) :
    Link db x y ∧ ∃ before after, ordered db x = before ++ y::after ∧
      ∀ z ∈ before, eligible db x z = false := by
  obtain ⟨ok,a,b,r,miss⟩ := List.find?_eq_some_iff_append.mp hit
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit)
  exact ⟨⟨(List.mem_filter.mp m).1,ok⟩,a,b,r,by simpa using miss⟩

theorem descends (h : Link db x y) :
    y.vertex < x.vertex ∧ follows db x y = true ∧
    (db.content x).isSome = true ∧ db.content x = db.content y := by
  simpa [eligible,and_assoc] using h.2

theorem copySource (h : Link db x y) (copy : db.copied x.vertex x.path = some f) :
    (y.vertex,y.path) = f := by
  simpa [follows,copy] using (descends h).2.1

theorem samePath (h : Link db x y) (localFile : db.copied x.vertex x.path = none) :
    y.vertex ∈ db.parents x.vertex ∧ y.path = x.path := by
  simpa [follows,localFile] using (descends h).2.1

theorem sufficient (db : Index) (x : Site) (fuel : Nat) (room : x.vertex ≤ fuel) :
    ∃ y, first db fuel x = some y := by
  induction fuel generalizing x with
  | zero =>
    cases h : step db x with
    | none => exact ⟨x,by simp [first,h]⟩
    | some y =>
      have := (descends (priority h).1).1
      omega
  | succ n ih =>
    cases h : step db x with
    | none => exact ⟨x,by simp [first,h]⟩
    | some y =>
      have := (descends (priority h).1).1
      obtain ⟨z,done⟩ := ih y (by omega)
      exact ⟨z,by simp [first,h,done]⟩

theorem chain (ok : first db fuel x = some y) :
    Reach (Link db) x y ∧ db.content x = db.content y ∧ ∀ z, ¬ Link db y z := by
  have terminal : ∀ a, step db a = none → ∀ z, ¬ Link db a z := by
    intro a fail z p
    have mentioned : z.vertex ∈ inputs db a := by
      cases src : db.copied a.vertex a.path with
      | none => simpa [inputs,src] using (samePath p src).1
      | some f =>
        have eq := copySource p src
        simp [inputs,src,← eq]
    have orderedHere : z ∈ ordered db a := List.mem_flatMap.mpr
      ⟨z.vertex,mentioned,List.mem_filter.mpr ⟨p.1,by simp⟩⟩
    exact List.find?_eq_none.mp fail z orderedHere p.2
  induction fuel generalizing x with
  | zero =>
    cases h : step db x with
    | none =>
      simp [first,h] at ok
      subst y
      exact ⟨.root,rfl,terminal _ h⟩
    | some z => simp [first,h] at ok
  | succ n ih =>
    cases h : step db x with
    | none =>
      simp [first,h] at ok
      subst y
      exact ⟨.root,rfl,terminal _ h⟩
    | some z =>
      have edge := (priority h).1
      obtain ⟨path,equal,last⟩ := ih (x:=z) (by simpa [first,h] using ok)
      exact ⟨Graph.trans (.edge .root edge) path,(descends edge).2.2.2.trans equal,last⟩

theorem existsIff : (origin db x).isSome = (db.content x).isSome := by
  obtain ⟨_,ok⟩ := sufficient db x x.vertex (Nat.le_refl _)
  cases h : db.content x <;> simp [origin,ok,h]

theorem linked (ok : blame db x = some a) :
    ∃ y, Reach (Link db) x y ∧ (db.content y).isSome = true ∧
      db.content x = db.content y ∧ (∀ z, ¬ Link db y z) ∧ a = db.source y.vertex := by
  obtain ⟨y,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold origin at h
  split at h
  · rename_i present
    obtain ⟨reach,same,stable⟩ := chain h
    exact ⟨y,reach,same ▸ present,same,stable,rfl⟩
  · contradiction

structure Agrees (d e : Index) (bound : Nat) : Prop where
  parents : ∀ i, i ≤ bound → d.parents i = e.parents i
  copied : ∀ i, i ≤ bound → d.copied i = e.copied i
  align : ∀ p : Site, p.vertex ≤ bound → d.align p = e.align p
  content : ∀ p : Site, p.vertex ≤ bound → d.content p = e.content p
  source : ∀ i, i ≤ bound → d.source i = e.source i

theorem sameStep (h : Agrees d e n) (old : x.vertex ≤ n) : step d x = step e x := by
  have predicate : eligible d x = eligible e x := by
    funext y
    by_cases earlier : y.vertex < x.vertex
    · simp [eligible,follows,h.content x old,h.content y (by omega),h.copied _ old,h.parents _ old]
    · simp [eligible,earlier]
  have same : inputs d x = inputs e x := by simp [inputs,h.copied _ old,h.parents _ old]
  have sameRows : byParent d x = byParent e x := by funext v; simp [byParent,h.align _ old]
  rw [step, step,ordered,ordered,same,sameRows,predicate]

theorem sameOrigin (h : Agrees d e n) (old : x.vertex ≤ n) (k : Nat) :
    first d k x = first e k x := by
  induction k generalizing x with
  | zero => simp [first,sameStep h old]
  | succ k ih =>
    cases ve : step e x with
    | none => simp [first,sameStep h old,ve]
    | some y =>
      have := (descends (priority ve).1).1
      simp [first,sameStep h old,ve,ih (x:=y) (by omega)]

theorem rebuild (h : Agrees d e n) (old : x.vertex ≤ n) : blame d x = blame e x := by
  unfold blame origin
  rw [h.content _ old,sameOrigin h old]
  split
  · obtain ⟨y,hit⟩ := sufficient e x x.vertex (Nat.le_refl _)
    have path := (chain hit).1
    have le : y.vertex ≤ n := by
      clear hit
      induction path with
      | root => exact old
      | edge _ ed ih => exact Nat.le_trans (Nat.le_of_lt (descends ed).1) ih
    simp [hit,h.source _ le]
  · rfl

/-- Two source Revisions hold identical bytes. Both satisfy byte and
    ancestry checks. The lower parent index wins in either input order. -/
def exampleDB (firstParent : Bool) : Index where
  parents := fun i => if i = 2 then [0,1] else []
  copied := fun _ _ => none
  align := fun s => if s.vertex = 2 then
    if firstParent then [⟨0,3,7⟩,⟨1,3,7⟩] else [⟨1,3,7⟩,⟨0,3,7⟩] else []
  content := fun _ => some 9
  source := fun i => ⟨i,i,i,some i,i⟩

theorem stableTie :
    Link (exampleDB true) ⟨2,3,7⟩ ⟨0,3,7⟩ ∧ Link (exampleDB true) ⟨2,3,7⟩ ⟨1,3,7⟩ ∧
    origin (exampleDB true) ⟨2,3,7⟩ = some ⟨0,3,7⟩ ∧
    origin (exampleDB false) ⟨2,3,7⟩ = some ⟨0,3,7⟩ ∧
    blame (exampleDB true) ⟨2,3,7⟩ = blame (exampleDB false) ⟨2,3,7⟩ := by
  simp [Link]
  decide

#print axioms parentFirst
#print axioms priority
#print axioms descends
#print axioms copySource
#print axioms samePath
#print axioms sufficient
#print axioms chain
#print axioms existsIff
#print axioms linked
#print axioms sameStep
#print axioms sameOrigin
#print axioms rebuild
#print axioms stableTie

end Wvn.LineHistory
