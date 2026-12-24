import ScopeCapacity
/- sharded WIRE-CHK-02. Bind a supplied ScopeManifest to the decoded Tree
   and a concrete scope expansion. A narrow rule compiler still needs a
   semantics for package graphs, macros and globs. A listed directory
   observes every immediate child name, including unselected siblings. -/
namespace Wvn.ScopeImage
open WireCbor BonsaiWire

inductive Atom where
  | file (id : List UInt8) (executable : Bool) (size : Nat)
  | link (target : List UInt8)
  | submodule (oid : List UInt8)
  deriving DecidableEq

def ofLeaf : Data → Option Atom
  | .array [.nat 0,.array [.bytes b,_,_,.flag flag,.nat n]] => some (.file b.toList flag n)
  | .array [.nat 1,.array [.bytes t]] => some (.link t.toList)
  | .array [.nat 3,.array [.bytes oid]] => some (.submodule oid.toList)
  | _ => none

def ofEntry : Data → Option Atom
  | .array [.nat 0,.array [.bytes b,.flag flag,.nat n]] => some (.file b.toList flag n)
  | .array [.nat 1,.array [.bytes t]] => some (.link t.toList)
  | .array [.nat 2,.array [.bytes oid]] => some (.submodule oid.toList)
  | _ => none

abbrev File := Path × Atom
abbrev Directory := Path × List String

def ofMapping (row : Data × Data) : Option File := do
  return (← RevisionWire.path row.1,← ofEntry row.2)

def ofDirectory : Data → Option Directory
  | .array [p,.array xs] => do
    let path ← match p with
      | .null => some []
      | _ => RevisionWire.path p
    let names ← xs.mapM fun v => match v with
      | .text t => some t
      | _ => none
    return (path,names)
  | _ => none

structure Expansion where
  whole : Bool
  files : List Path
  directories : List Path

def selected (x : Expansion) (p : Path) := x.whole || decide (p ∈ x.files)

def needed (x : Expansion) (p : Path) := x.whole || decide (p ∈ x.directories)

def nextName (p q : Path) : Option String :=
  if p.isPrefixOf q then (q.drop p.length).head? else none

theorem child : nextName p q = some a ↔ ∃ rest, q = p ++ a :: rest := by
  constructor
  · intro yes
    unfold nextName at yes
    split at yes
    · rename_i h
      obtain ⟨suffix,eq⟩ := List.isPrefixOf_iff_prefix.mp h
      change p ++ suffix = q at eq
      subst q
      cases suffix <;> simp_all
    · contradiction
  · rintro ⟨rest,rfl⟩
    simp [nextName]

def names (xs : List Row) (p : Path) : List String :=
  xs.filterMap fun row => nextName p row.1

theorem visible : a ∈ names xs p ↔ ∃ rest e, (p ++ (a :: rest),e) ∈ xs := by
  simp only [names,List.mem_filterMap,child]
  constructor
  · rintro ⟨⟨q,e⟩,hit,r,eq⟩
    change q = _ at eq
    exact ⟨r,e,eq ▸ hit⟩
  · rintro ⟨r,e,hit⟩
    exact ⟨_,hit,r,rfl⟩

def sameSet {α : Type} [DecidableEq α] (xs ys : List α) :=
  xs.all (fun a => decide (a ∈ ys)) && ys.all (fun a => decide (a ∈ xs))

theorem same {α : Type} [DecidableEq α] {xs ys : List α} (ok : sameSet xs ys = true) :
    ∀ a, a ∈ xs ↔ a ∈ ys := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact fun a => ⟨ok.1 a,ok.2 a⟩

def wantFiles (x : Expansion) (xs : List Row) : Option (List File) :=
  (xs.filter fun row => selected x row.1).mapM fun row => return (row.1,← ofLeaf row.2)

theorem requested (ok : wantFiles x xs = some ys) :
    (p,a) ∈ ys ↔ selected x p = true ∧ ∃ e, (p,e) ∈ xs ∧ ofLeaf e = some a := by
  rw [BonsaiTree.mapExact ok]
  simp [List.mem_filter,Option.bind_eq_some_iff]
  grind

def ancestors (p : Path) := (List.range p.length).map p.take

theorem ancestor : p ∈ ancestors q ↔ ∃ a rest, q = p ++ (a :: rest) := by
  simp only [ancestors,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,lt,rfl⟩
    have nonempty : q.drop i ≠ [] := by
      intro h
      have : (q.drop i).length = q.length - i := List.length_drop
      rw [h] at this
      simp at this
      omega
    obtain ⟨a,t,h⟩ := List.exists_cons_of_ne_nil nonempty
    exact ⟨a,t,by rw [← h,List.take_append_drop]⟩
  · rintro ⟨a,r,rfl⟩
    exact ⟨p.length,by simp,by simp⟩

def wantDirs (x : Expansion) (xs : List Row) :=
  ([] :: xs.flatMap (fun row => ancestors row.1)).filter (needed x)

def listed (x : Expansion) (xs : List Row) (ds : List Directory) :=
  sameSet (ds.map Prod.fst) (wantDirs x xs) &&
    ds.all (fun d => sameSet d.2 (names xs d.1))

theorem includes (ok : listed x xs ds = true) (need : needed x p = true)
    (existsPath : p = [] ∨ ∃ a t e, (p ++ a :: t,e) ∈ xs) :
    ∃ ms, (p,ms) ∈ ds ∧ ∀ name, name ∈ ms ↔ ∃ t e, (p ++ name :: t,e) ∈ xs := by
  have required : p ∈ wantDirs x xs := by
    refine List.mem_filter.mpr ⟨?_,need⟩
    rw [List.mem_cons]
    rcases existsPath with eq|⟨a,t,e,hit⟩
    · exact .inl eq
    · exact .inr (List.mem_flatMap.mpr ⟨_,hit,ancestor.mpr ⟨a,t,rfl⟩⟩)
  obtain ⟨⟨dir,ms⟩,hit,eq⟩ := List.mem_map.mp ((same (Bool.and_eq_true_iff.mp ok).1 p).mpr required)
  change dir = p at eq
  subst dir
  have members := same (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ hit)
  exact ⟨ms,hit,fun n => (members n).trans visible⟩

structure Image where
  files : List File
  directories : List Directory

def inspect (x : Expansion) (xs : List Row) (raw : ByteArray) : Option Image := do
  let value ← ProtocolCbor.read raw
  guard (CheckWire.manifest value)
  let .array [.nat 1,.flag w,.map entries,.array dirs] := value | none
  let actual ← entries.mapM ofMapping
  let projected ← wantFiles x xs
  let ds ← dirs.mapM ofDirectory
  guard (x.whole = w ∧ sameSet actual projected = true ∧ listed x xs ds = true)
  return ⟨actual,ds⟩

theorem committed (ok : inspect x xs raw = some y) :
    ∃ es ds, ProtocolCbor.Canonical raw (.array [.nat 1,.flag x.whole,.map es,.array ds]) ∧
      es.mapM ofMapping = some y.files ∧ ds.mapM ofDirectory = some y.directories ∧
      listed x xs y.directories = true ∧
      ∀ p a, (p,a) ∈ y.files ↔ selected x p = true ∧ ∃ e, (p,e) ∈ xs ∧ ofLeaf e = some a := by
  simp [inspect,Option.bind_eq_some_iff] at ok
  obtain ⟨v,h,checked,more⟩ := ok
  split at more
  · simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨f,hm,proj,hp,dirs,hd,⟨rfl,equal,valid⟩,rfl⟩ := more
    exact ⟨_,_,ProtocolCbor.exact.mp h,hm,hd,valid,fun p a => (same equal (p,a)).trans (requested hp)⟩
  · contradiction

def checkDigest (s : TreeReader.Store) (x : Expansion) (key raw digest : ByteArray) : Option Image := do
  let tree ← TreeReader.read s key
  guard (!tree.node.conflict ∧ digest.size = 32 ∧ s.digest (preimage .scope raw) = digest)
  inspect x tree.rows raw

theorem exactInput (ok : checkDigest s x key raw digest = some y) :
    ∃ t, TreeReader.read s key = some t ∧ s.digest (preimage .scope raw) = digest ∧
      (∀ p a, (p,a) ∈ y.files ↔ selected x p = true ∧
        ∃ e, TreeReader.Resolves s t.node p e ∧ ofLeaf e = some a) ∧ listed x t.rows y.directories = true := by
  simp [checkDigest,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,read,⟨_,_,id⟩,ok⟩ := ok
  obtain ⟨_,_,_,_,_,lists,entries⟩ := committed ok
  refine ⟨t,read,id,?_,lists⟩
  simpa only [(TreeReader.exact read).2.2.2] using entries

#print axioms child
#print axioms visible
#print axioms same
#print axioms requested
#print axioms ancestor
#print axioms includes
#print axioms committed
#print axioms exactInput
end Wvn.ScopeImage
