import BonsaiProjection

/- V01. Materialize the leaves of a validated DAG, retaining a row per
   occurrence. Apply FileChange at the path cut. The catalog enforces the rule that a non-root directory without a leaf cannot be stored. -/
namespace Wvn.TreeSplice
open WireCbor (Data)
open SequenceWire (Digest)
open TreeCatalog (Source Catalog)
open BonsaiProjection
open RepositoryAccess (Lanes)
open EntryMerkle (Hash)

abbrev Leaves := List Leaf
abbrev Trees := List (Digest × Leaves)

def lift (name : String) (rows : Leaves) : Leaves := rows.map fun (p,v) => (name::p,v)

def contribution (prune : Bool) (ts : Trees) : Data → Option Leaves
  | .array [.text name,.array [.nat 2,.array [sub,_,_]]] => do
    let leaves ← ts.lookup (← Digest.read sub)
    guard (!prune || !leaves.isEmpty)
    return lift name leaves
  | .array [.text name,item] => do
    guard (nondirectory item)
    return [([name],item)]
  | _ => none

def append (hash : Hash) (prune : Bool) (s : Catalog × Trees) (x : Source) :
    Option (Catalog × Trees) := do
  let next ← TreeCatalog.push hash s.1 x
  let (d,totals) ← next.head?
  let .array [_,_,_,.array rows] ← RecordCbor.decode x.2 | none
  let chunks ← rows.mapM (contribution prune s.2)
  let leaves := chunks.flatten
  guard (leaves.length = totals.size.files ∧ leaves.length ≤ 1048576)
  return (next,(d,leaves)::s.2)

variable {hash : Hash} {ts : Trees} {s t : Catalog × Trees}
def run (hash : Hash) (prune : Bool) := LogReplay.replay (append hash prune) ([],[])

theorem lifted : (p,v) ∈ lift name leaves ↔
    ∃ prior, (prior,v) ∈ leaves ∧ name::prior = p := by
  simp [lift]

theorem subtree (ok : contribution prune ts
    (.array [.text name,.array [.nat 2,.array [sub,c,g]]]) = some rows) :
    ∃ d leaves, Digest.read sub = some d ∧ ts.lookup d = some leaves ∧
      (prune = true → leaves ≠ []) ∧ rows = lift name leaves := by
  simp [contribution,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,r,l,h,k,rfl⟩ := ok
  exact ⟨d,l,r,h,by grind,rfl⟩

theorem node (ok : append hash prune s src = some t) :
    TreeCatalog.push hash s.1 src = some t.1 ∧
    ∃ d rows summary,
    t.2 = (d,rows)::s.2 ∧ t.1.head? = some (d,summary) ∧
    MemberInput.identify hash src.1 1 src.2 = some d ∧
    rows.length = summary.size.files ∧ rows.length ≤ 1048576 := by
  simp [append,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨next,push,key,totals,head,raw,decoded,rest⟩ := ok
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  obtain ⟨_,_,_,cond,rfl⟩ := rest
  split at cond <;> try contradiction
  rename_i size
  obtain ⟨id,_,summary,rfl,_,link,_⟩ := TreeCatalog.node push
  simp only [List.head?_cons,Option.some.injEq,Prod.mk.injEq] at head
  obtain ⟨rfl,rfl⟩ := head
  refine ⟨push,id,_,summary,rfl,rfl,link,?_⟩
  simpa only [List.length_flatten] using size

theorem refines (ok : LogReplay.replay (append hash prune) s xs = some t) :
    LogReplay.replay (TreeCatalog.push hash) s.1 xs = some t.1 := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨m,left,right⟩ := LogReplay.committedPrefixes _ s t (before := [x]) (after := xs) ok
    have eq := (node (show append hash prune s x = some m from left)).1
    rw [show x::xs = [x]++xs from rfl,LogReplay.append]
    change (TreeCatalog.push hash s.1 x).bind _ = _
    rw [eq]
    exact ih right

def accepts (prune : Bool) (hash : Hash) (xs : List Source)
    (base proposed : Digest) (lanes : Lanes) (edits : List Change) : Bool :=
  (run hash prune xs).any fun (_,ts) =>
    (ts.lookup base).any fun before =>
      (ts.lookup proposed).any fun after => valid lanes before after edits

theorem applied (ok : accepts prune hash xs base next lanes delta = true) :
    ∃ c ts before after, TreeCatalog.build hash xs = some c ∧
      run hash prune xs = some (c,ts) ∧ ts.lookup base = some before ∧ ts.lookup next = some after ∧
      (∀ leaf, leaf ∈ after ↔ leaf ∈ splice before delta) ∧
      ∀ p v, (p,v) ∈ before → RepositoryAccess.write p lanes = false → (p,v) ∈ after := by
  simp only [accepts,Option.any_eq_true] at ok
  obtain ⟨⟨cat,trees⟩,done,b,earlier,a,later,correct⟩ := ok
  exact ⟨cat,trees,b,a,refines done,done,earlier,later,exactPost correct,fun _ _ => preserved correct⟩

def inspect (prune : Bool) (hash : Hash) (xs : List Source) (raw : ByteArray) :=
  (do
    let .array [base,next,allow,deny,delta] ← RecordCbor.decode raw | none
    guard (SignedRecords.rule allow && SignedRecords.rule deny)
    let .array a := allow | none
    let .array d := deny | none
    let l : Lanes := ⟨← a.mapM DelegatedGrant.rule,← d.mapM DelegatedGrant.rule⟩
    return accepts prune hash xs (← Digest.read base) (← Digest.read next) l (← changes delta)
    : Option Bool).getD false

theorem emptyDirectory (existsEmpty : ts.lookup d = some []) :
    contribution false ts (.array [.text n,.array [.nat 2,.array [d.wire,c,g]]]) = some [] ∧
    contribution true ts (.array [.text n,.array [.nat 2,.array [d.wire,c,g]]]) = none := by
  simp [contribution,Digest.read,Digest.wire,existsEmpty,guard,lift]

#print axioms lifted
#print axioms subtree
#print axioms node
#print axioms refines
#print axioms applied
#print axioms emptyDirectory

end Wvn.TreeSplice
