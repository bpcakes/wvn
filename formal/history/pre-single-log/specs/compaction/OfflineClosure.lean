import Maintenance
import DependencyWalk
import FrameWire
import WireAtoms
/- sharded MUT-GC-02. Validate a selection from the replacement catalog.
   Member rows are authenticated by the Pack reader before selection.
   Keep the obligation to retain old physical copies for original seals
   separate from the closure chosen for subsequent reads. -/
namespace Wvn.OfflineClosure
open WireAtoms WireCbor DependencyWalk

structure Plan where
  repo : String
  epoch : Nat
  added : List Nat
  retired : List Nat
  backups : List String

def text : Data → Option String
  | .text id => some id
  | _ => none

def read (d : Data) : Option Plan := do
  guard (FrameWire.frame d)
  let .array [_,.array [.nat 1,.text repo],_,_,_,_,.array [.array [.nat 17,
      .array [_,_,.nat epoch,.array fresh,.array retired,.array cuts]]]] := d | none
  let a ← fresh.mapM JobEntryWire.addedKey
  let b ← retired.mapM (JobEntryWire.removals repo)
  return ⟨repo,epoch,a.map name,b.map name,← cuts.mapM text⟩

structure Cut where
  id : String
  expires : Nat
  held : Bool
  original : List Nat
  roots : List Nat

def active (c : Cut) (now : Nat) := decide (now < c.expires) || c.held

def after (p : Plan) (prior : List Nat) :=
  prior.filter (fun k => decide (k ∉ p.retired)) ++ p.added

def effective (p : Plan) (prior : List Nat) (k : Nat) :=
  (k ∈ prior ∧ k ∉ p.retired) ∨ k ∈ p.added

theorem selected : k ∈ after p ks ↔ effective p ks k := by simp [after,effective]

def retained (cuts : List Cut) (now : Nat) (k : Nat) :=
  cuts.any (fun c => active c now && decide (k ∈ c.original))

theorem unpaid (hold : c ∈ cuts) (live : now < c.expires ∨ c.held = true)
    (owns : k ∈ c.original) : retained cuts now k = true := by
  apply List.any_eq_true.mpr
  exact ⟨c,hold,by simp [active,owns,live]⟩

def needs (cuts : List Cut) (now : Nat) (permanent : List Nat) :=
  permanent ++ (cuts.filter (fun c => active c now)).flatMap Cut.roots

def dictionary (index : Index) (repo id : Nat) (pins : List Nat) :=
  (index.lookup id).any fun r =>
    decide (r.repo = repo ∧ r.kind = 5 ∧ r.raw = true ∧ r.verified = true ∧
      r.plain ≤ 65536 ∧ r.dictionary = none ∧ r.chunks = [] ∧ r.pack ∈ pins)

def closure (index : Index) (repo id : Nat) (pins : List Nat) :=
  check index repo id pins || dictionary index repo id pins

theorem path {index : Index} (h : closure index repo root pins = true)
    (reach : Graph.Reach (edge index) root m) :
    ∃ r, index.lookup m = some r ∧ r.repo = repo ∧ r.verified = true ∧ r.pack ∈ pins := by
  rcases Bool.or_eq_true_iff.mp h with ordinary | dict
  · exact pinned ordinary reach
  obtain ⟨r,row,localRepo,_,_,verified,_,leaf,noChunks,here⟩ := (show
      ∃ r, index.lookup root = some r ∧ r.repo = repo ∧ r.kind = 5 ∧ r.raw = true ∧
        r.verified = true ∧ r.plain ≤ 65536 ∧ r.dictionary = none ∧ r.chunks = [] ∧ r.pack ∈ pins
      by simpa [dictionary,Option.any_eq_true] using dict)
  have eq : m = root := by
    induction reach with
    | root => rfl
    | edge _ step ih => simp [DependencyWalk.edge,ih,children,row,leaf,noChunks] at step
  subst m
  exact ⟨r,row,localRepo,verified,here⟩

def admit (p : Plan) (pause : Maintenance.Pause) (prior : List Nat)
    (cuts : List Cut) (permanent : List Nat) (index : Index) :=
  Maintenance.canRetire pause p.epoch &&
    decide ((index.map Prod.fst).Nodup ∧ (prior ++ p.added).Nodup ∧ p.retired.Nodup) &&
    p.retired.all (fun k => decide (k ∈ prior)) &&
    cuts.all (fun c => !(active c pause.now) || decide (c.id ∈ p.backups)) &&
    (needs cuts pause.now permanent).all (fun id => closure index (name p.repo) id (after p prior))

theorem complete (h : admit p pause prior cuts permanent index = true)
    (covered : root ∈ needs cuts pause.now permanent)
    (reach : Graph.Reach (edge index) root m) :
    ∃ r, index.lookup m = some r ∧ r.repo = name p.repo ∧ r.verified = true ∧
      effective p prior r.pack ∧ r.pack ∉ p.retired := by
  simp only [admit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_,_,fresh,_⟩,old⟩,_⟩,allRoots⟩ := h
  obtain ⟨r,row,bound,verified,inside⟩ := path (allRoots _ covered) reach
  have act := selected.mp inside
  refine ⟨r,row,bound,verified,act,?_⟩
  rcases act with stays | added
  · exact stays.2
  · exact fun retired => (List.nodup_append.mp fresh).2.2 _ (old _ retired) _ added rfl

theorem held (h : admit p pause prior cuts permanent index = true)
    (mem : c ∈ cuts) (activeHold : c.held = true) (item : root ∈ c.roots)
    (reach : Graph.Reach (edge index) root m) :
    ∃ r, index.lookup m = some r ∧ r.repo = name p.repo ∧ r.verified = true ∧
      effective p prior r.pack ∧ r.pack ∉ p.retired := by
  apply complete h _ reach
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨c,List.mem_filter.mpr ⟨mem,by simp [active,activeHold]⟩,item⟩)

#print axioms selected
#print axioms unpaid
#print axioms path
#print axioms complete
#print axioms held
end Wvn.OfflineClosure
