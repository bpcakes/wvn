import BonsaiTree
/- sharded WIRE-TREE-01. Read a Tree DAG from a partial map of verified
   member bytes. Resolve every referenced child, rechecking the two
   rollup bits. Enumeration is exact even for a shared subtree. -/
namespace Wvn.TreeReader
open WireCbor BonsaiTree BonsaiWire

structure Store where
  digest : ByteArray → ByteArray
  get : ByteArray → Option ByteArray

def load (s : Store) (root : Bool) (id : ByteArray) : Option Node := do
  let raw ← s.get id
  guard (id.size = 32 ∧ raw.size ≤ 52428800 ∧ s.digest (preimage .tree raw) = id)
  let .array [.nat 1,.flag c,.flag m,.array rows] ← ProtocolCbor.read raw | none
  guard (TreeWire.valid root (body c m rows))
  return ⟨id,raw,rows,c,m⟩

variable {id : ByteArray}

theorem authenticated (ok : load s root id = some n) :
    n.id = id ∧ s.get id = some n.raw ∧
    ProtocolCbor.Canonical n.raw (body n.conflict n.submodule n.entries) ∧
    Verified (fun b => some (s.digest b)) root n := by
  unfold load at ok
  cases h : s.get id with
  | none => simp [h] at ok
  | some raw =>
    simp [h,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨size,cap,hash⟩,d,bytes,inside⟩ := ok
    split at inside <;> try contradiction
    split at inside <;> try contradiction
    rename_i valid
    cases Option.some.inj inside
    exact ⟨rfl,rfl,ProtocolCbor.exact.mp bytes,valid,(ProtocolCbor.exact.mp bytes).2.2,cap,
      congrArg some hash,size⟩

theorem unique (l : load s root id = some a) (r : load s root id = some b) :
    a = b := Option.some.inj (l.symm.trans r)

structure View where
  node : Node
  rows : List Row

def under (s : String) (row : Row) : Row := (s::row.1,row.2)

def folder : Data → Option (ByteArray × Bool × Bool)
  | .array [.nat 2,.array [.bytes id,.flag c,.flag m]] => some (id,c,m)
  | _ => none

def expand (visit : ByteArray → Option View) : Data → Option (List Row)
  | .array [.text name,value] => do
    match folder value with
    | none =>
      guard (leaf value)
      return [([name],value)]
    | some (id,c,m) =>
      let child ← visit id
      guard (child.node.conflict = c ∧ child.node.submodule = m)
      return child.rows.map (under name)
  | _ => none

def walk (s : Store) : Nat → Bool → ByteArray → Option View
  | 0,_,_ => none
  | k+1,root,id => do
    let n ← load s root id
    let xss ← n.entries.mapM (expand (walk s k false))
    return ⟨n,xss.flatten⟩

def wellSpelled (p : Path) :=
  RepoPath.normalized (String.intercalate "/" p).toUTF8 == some p

def read (s : Store) (id : ByteArray) : Option View := do
  let v ← walk s 2049 true id
  guard (v.rows.all (wellSpelled ∘ Prod.fst) && safe v.rows)
  return v

theorem opened (ok : walk s (k+1) root id = some v) :
    load s root id = some v.node ∧
    ∃ ys, v.node.entries.mapM (expand (walk s k false)) = some ys ∧ v.rows = ys.flatten := by
  rw [walk] at ok
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨n,here,ys,hit,rfl⟩ := ok
  exact ⟨here,ys,hit,rfl⟩

theorem linked (ok : walk s k root id = some v) :
    load s root id = some v.node := by
  cases k
  · contradiction
  · exact (opened ok).1

theorem leaves (ok : walk s (k+1) root id = some v) :
    r ∈ v.rows ↔ ∃ e ∈ v.node.entries, ∃ rows, expand (walk s k false) e = some rows ∧ r ∈ rows := by
  obtain ⟨_,ys,source,rows⟩ := opened ok
  rw [rows,List.mem_flatten]
  constructor
  · rintro ⟨zs,inside,hit⟩
    obtain ⟨e,occur,atE⟩ := (mapExact source).mp inside
    exact ⟨e,occur,zs,atE,hit⟩
  · rintro ⟨e,inside,zs,atE,hit⟩
    exact ⟨zs,(mapExact source).mpr ⟨e,inside,atE⟩,hit⟩

inductive Resolves (s : Store) : Node → Path → Data → Prop where
  | here {n : Node} (hit : Data.array [.text name,e] ∈ n.entries)
      (file : leaf e = true) : Resolves s n [name] e
  | childPath {n child : Node} (hit : Data.array [.text name,dir child] ∈ n.entries)
      (lookup : load s false child.id = some child)
      (step : Resolves s child p e) : Resolves s n (name::p) e

theorem notDir (ok : leaf d = true) : folder d = none := by
  cases h : folder d with
  | none => rfl
  | some row =>
    unfold folder at h
    split at h
    · simp [leaf] at ok
    · contradiction

theorem sound (ok : walk s k root id = some v) (hit : (p,e) ∈ v.rows) :
    Resolves s v.node p e := by
  induction k generalizing v p root id with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨entry,there,rows,found,here⟩ := (leaves ok).mp hit
    unfold expand at found
    split at found <;> try contradiction
    rename_i name value
    cases f : folder value with
    | none =>
      simp [f,guard,Option.bind_eq_some_iff] at found
      obtain ⟨file,rfl⟩ := found
      simp only [List.mem_singleton,Prod.mk.injEq] at here
      obtain ⟨rfl,rfl⟩ := here
      exact .here there file
    | some row =>
      obtain ⟨key,c,m⟩ := row
      simp [f,guard,Option.bind_eq_some_iff] at found
      obtain ⟨child,walked,⟨hc,hm⟩,rfl⟩ := found
      have openedChild := linked walked
      have hid := (authenticated openedChild).1
      have valueDir : value = dir child.node := by
        unfold folder at f
        split at f <;> try contradiction
        simp only [Option.some.injEq,Prod.mk.injEq] at f
        simp [dir,f,hc,hm,hid]
      obtain ⟨⟨q,d⟩,sub,eq⟩ := List.mem_map.mp here
      simp only [under,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .childPath (valueDir ▸ there) (hid.symm ▸ openedChild) (ih walked sub)

theorem completePath (ok : walk s k root id = some v) (path : Resolves s v.node p e) :
    (p,e) ∈ v.rows := by
  induction k generalizing v p root id with
  | zero => contradiction
  | succ k ih =>
    rw [leaves ok]
    cases path with
    | @here name _ _ hit file =>
      refine ⟨_,hit,[([name],e)],?_,.head _⟩
      simp [expand,notDir file,guard,file]
    | @childPath name _ _ _ child hit loaded step =>
      obtain ⟨_,ys,allEntries,_⟩ := opened ok
      obtain ⟨rows,_,got⟩ := complete allEntries hit
      refine ⟨_,hit,rows,got,?_⟩
      simp [expand,dir,folder,guard,Option.bind_eq_some_iff] at got
      obtain ⟨sub,walked,_,rfl⟩ := got
      have same := unique (linked walked) loaded
      exact List.mem_map.mpr ⟨_,ih walked (same.symm ▸ step),rfl⟩

theorem exact (ok : read s id = some v) :
    load s true id = some v.node ∧ RepoPath.safeSet (v.rows.map Prod.fst) ∧
    (∀ p e, (p,e) ∈ v.rows → RepoPath.normalized (String.intercalate "/" p).toUTF8 = some p) ∧
    (∀ p e, (p,e) ∈ v.rows ↔ Resolves s v.node p e) := by
  simp [read,guard,Option.bind_eq_some_iff,wellSpelled,List.all_eq_true] at ok
  obtain ⟨walked,spelled,paths⟩ := ok
  refine ⟨linked walked,?_,spelled,fun p e => ⟨sound walked,completePath walked⟩⟩
  simpa only [RepoPath.safeSet,safe,Bool.and_eq_true,RepoPath.separateExact,
    RepoPath.spellingExact] using paths

#print axioms authenticated
#print axioms unique
#print axioms opened
#print axioms linked
#print axioms leaves
#print axioms notDir
#print axioms sound
#print axioms completePath
#print axioms exact
end Wvn.TreeReader
