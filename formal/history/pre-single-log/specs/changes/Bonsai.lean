import Fetch
/- §§3.1–3.2. A flat map of canonical leaf paths models the observable
   file Tree. Byte strings, OIDs and resolved conflict sides use immutable
   identities. Encoding and directory hashing remain separate obligations. -/
namespace Wvn.Bonsai

structure CopyInfo where
  fromRev : Nat
  fromPath : Nat
  deriving DecidableEq

inductive FileChange where
  | upsertFile (blob : Nat) (executable : Bool) (size : Nat)
      (copyFrom : Option CopyInfo) (nonCanonicalLfs : Option Nat)
  | upsertSymlink (target : List UInt8) (copyFrom : Option CopyInfo)
  | upsertSubmodule (oid : Nat)
  | upsertConflict (base : Option Nat) (sides : List Nat)
  | delete
  deriving DecidableEq

inductive TreeEntry where
  | file (blob : Nat) (executable : Bool) (size : Nat)
  | symlink (target : List UInt8)
  | gitSubmodule (oid : Nat)
  | conflict (base : Option Nat) (sides : List Nat)
  deriving DecidableEq

def materialize : FileChange → Option TreeEntry
  | .upsertFile b x n _ _ => some (.file b x n)
  | .upsertSymlink bytes _ => some (.symlink bytes)
  | .upsertSubmodule oid => some (.gitSubmodule oid)
  | .upsertConflict base sides => some (.conflict base sides)
  | .delete => none

def source : FileChange → Option CopyInfo
  | .upsertFile _ _ _ fromRev _ | .upsertSymlink _ fromRev => fromRev
  | _ => none

abbrev Edit := Nat × FileChange
abbrev Tree := Nat → Option TreeEntry
def Sorted (xs : List Edit) := xs.Pairwise (fun a b => a.1 < b.1)
def splice (base : Tree) (xs : List Edit) (p : Nat) : Option TreeEntry :=
  match xs.lookup p with
  | none => base p
  | some ch => materialize ch

-- A submitted map must enumerate all removed leaves and both sides of
-- directory moves. Sparse omissions are never interpreted as deletions.
structure Rights where
  read : Nat → Prop
  write : Nat → Prop
  published : Nat → Prop
  resolves : Nat → Nat → Prop
  supplied : Nat → Prop
  readableSource : Nat → Prop
  -- Complete references of a decoded conflict base or side.
  references : Nat → Nat → Prop
  allowsSubmodules : Prop

def Both (r : Rights) (p : Nat) := r.read p ∧ r.write p

def Inputs (r : Rights) : FileChange → Prop
  | .upsertFile b _ _ _ lfs =>
    (r.supplied b ∨ r.readableSource b) ∧ (∀ ptr, lfs = some ptr → r.supplied ptr ∨ r.readableSource ptr)
  | .upsertConflict base sides =>
    ∀ entry, base = some entry ∨ entry ∈ sides → ∀ b, r.references entry b →
      r.supplied b ∨ r.readableSource b
  | .upsertSubmodule _ => r.allowsSubmodules
  | _ => True

structure Admitted (r : Rights) (base : Nat) (xs : List Edit)
    (descendants : Nat → Nat → Prop) : Prop where
  published : r.published base
  canonical : Sorted xs
  target : ∀ p change, xs.lookup p = some change → Both r p
  sourcePath : ∀ p change c, xs.lookup p = some change → source change = some c →
    Both r c.fromPath ∧ r.published c.fromRev ∧ r.resolves c.fromRev c.fromPath
  subtree : ∀ p change, xs.lookup p = some change → ∀ q, descendants p q → Both r q
  bytes : ∀ p change, xs.lookup p = some change → Inputs r change

variable {xs : List Edit} {r : Rights} {desc : Nat → Nat → Prop} {rev : Nat}

theorem unique (sorted : Sorted xs) : (xs.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact sorted.imp (fun h => Nat.ne_of_lt h)

theorem sparse (base : Tree) (absent : xs.lookup p = none) :
    splice base xs p = base p := by simp [splice,absent]

theorem hidden (ok : Admitted r rev xs desc) (base : Tree) (deny : ¬r.read p) :
    splice base xs p = base p := by
  cases h : xs.lookup p with
  | none => exact sparse base h
  | some change => exact False.elim (deny (ok.target _ _ h).1)

theorem inaccessibleDescendant (ok : Admitted r rev xs desc) (affected : desc p q)
    (deny : ¬Both r q) : xs.lookup p = none := by
  cases h : xs.lookup p with
  | none => rfl
  | some change => exact False.elim (deny (ok.subtree _ _ h _ affected))

theorem endpoints (ok : Admitted r rev xs desc) (hit : xs.lookup p = some change)
    (copied : source change = some c) :
    Both r p ∧ Both r c.fromPath ∧ r.published c.fromRev ∧ r.resolves c.fromRev c.fromPath :=
  ⟨ok.target p change hit,ok.sourcePath p change c hit copied⟩

theorem cannotGraft (ok : Admitted r rev xs desc)
    (hit : xs.lookup p = some (.upsertFile b x n origin lfs)) (unsupplied : ¬r.supplied b) :
    r.readableSource b := (ok.bytes p _ hit).1.resolve_left unsupplied

theorem delete (base : Tree) (hit : xs.lookup p = some .delete) :
    splice base xs p = none := by simp [splice,hit,materialize]

theorem symlink (base : Tree) (hit : xs.lookup p = some (.upsertSymlink bytes origin)) :
    splice base xs p = some (.symlink bytes) := by simp [splice,hit,materialize]

theorem submodule (ok : Admitted r rev xs desc)
    (hit : xs.lookup p = some (.upsertSubmodule oid)) : r.allowsSubmodules := ok.bytes p _ hit

theorem conflict (base : Tree) (hit : xs.lookup p = some (.upsertConflict old sides)) :
    splice base xs p = some (.conflict old sides) := by simp [splice,hit,materialize]

theorem metadata (a b : CopyInfo) (blob size ptr : Nat) (exe : Bool) :
    let x := FileChange.upsertFile blob exe size (some a) (some ptr)
    let y := FileChange.upsertFile blob exe size (some b) none
    materialize x = some (.file blob exe size) ∧ materialize x = materialize y ∧
    source x = some a ∧ x ≠ y := by
  simp [materialize,source]

theorem deterministic (base : Tree) (xs ys : List Edit)
    (same : ∀ p, xs.lookup p = ys.lookup p) (derive : Tree → Nat) :
    derive (splice base xs) = derive (splice base ys) := by
  have eq : splice base xs = splice base ys := by funext p; simp [splice,same]
  rw [eq]

-- Steps 4c and 4d check the published path behind every reused identity.
-- Active membership alone establishes storage custody only.
def AtSource (db : Fetch.Catalog) (client : Fetch.Client) (b : Nat) :=
  ∃ root p, db.published client.repo root ∧ db.lookup client.repo root p = some b ∧
    Fetch.effective client p

theorem reuse (ok : Admitted r rev xs desc)
    (basis : ∀ b, r.readableSource b → AtSource db client b)
    (hit : xs.lookup p = some (.upsertFile b x n origin lfs)) (unsupplied : ¬r.supplied b) :
    ∃ root path, Fetch.Authorized db client b (.anchored root path) := by
  obtain ⟨root,path,valid,lookup,read⟩ := basis b (cannotGraft ok hit unsupplied)
  exact ⟨root,path,.path _ _ valid lookup read⟩

theorem conflictSource {id : Nat} (ok : Admitted r rev xs desc)
    (hit : xs.lookup p = some (.upsertConflict base sides))
    (entry : base = some id ∨ id ∈ sides) (dependency : r.references id b)
    (unsupplied : ¬r.supplied b) : r.readableSource b :=
  (ok.bytes p _ hit id entry b dependency).resolve_left unsupplied

theorem pointerSource (ok : Admitted r rev xs desc)
    (hit : xs.lookup p = some (.upsertFile b x n origin (some ptr)))
    (unsupplied : ¬r.supplied ptr) : r.readableSource ptr :=
  ((ok.bytes p _ hit).2 ptr rfl).resolve_left unsupplied

-- Every decoded reference that can select pre-existing bytes.
inductive Refers (refs : Nat → Nat → Prop) : FileChange → Nat → Prop where
  | file : Refers refs (.upsertFile b mode size origin ptr) b
  | pointer : Refers refs (.upsertFile b mode size origin (some ptr)) ptr
  | side (entry : base = some e ∨ e ∈ sides) (dependency : refs e blob) :
      Refers refs (.upsertConflict base sides) blob

theorem provenance (ok : Admitted r rev xs desc) (hit : xs.lookup p = some ch)
    (uses : Refers r.references ch blob) : r.supplied blob ∨ r.readableSource blob := by
  cases uses with
  | file => exact (ok.bytes p _ hit).1
  | pointer => exact (ok.bytes p _ hit).2 _ rfl
  | side entry dependency => exact ok.bytes p _ hit _ entry _ dependency

theorem custodySeparate (client : Fetch.Client) :
    ∃ db : Fetch.Catalog, db.published client.repo 0 ∧ db.stored client.repo 1 ∧
      ¬AtSource db client 1 := by
  exact ⟨⟨fun _ r => r = 0,fun _ _ _ => none,fun _ b => b = 1⟩,rfl,rfl,
    by simp [AtSource]⟩

#print axioms unique
#print axioms sparse
#print axioms hidden
#print axioms inaccessibleDescendant
#print axioms endpoints
#print axioms cannotGraft
#print axioms delete
#print axioms symlink
#print axioms submodule
#print axioms conflict
#print axioms metadata
#print axioms deterministic
#print axioms reuse
#print axioms conflictSource
#print axioms pointerSource
#print axioms provenance
#print axioms custodySeparate
end Wvn.Bonsai
