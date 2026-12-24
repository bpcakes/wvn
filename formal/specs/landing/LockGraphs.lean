import ResidualPlan

/- PS-WIRE-POL-01. The four graph records must be the exact InternalBlob
   artifacts in the protected output map. Derive their names from the
   affected lockfile and role. Parser correctness at the Protected Runner
   is a separate premise, never an ambient parser during replay. -/
namespace Wvn.LockGraphs
open SequenceWire (Digest)
open RepositoryAccess (Path)
open EvidenceClosure (Reader closure checkedFile)
open ReceiptBytes (Artifact)
open ResidualPlan (Lock)

def roles := ["prior","approved","base","cand"]

def key (p : Path) (role : String) :=
  "__wvn_lockgraph/" ++ ScopeMaterial.path p ++ "/" ++ role

abbrev Outputs := List (String × Artifact)
abbrev Fetch := Artifact → Option ByteArray

def resolve (r : Reader) (a : Artifact) : Option ByteArray := do
  let _ ← closure r a
  checkedFile r a

def one (get : Fetch) (outputs : Outputs) (p : Path) (role : String) :
    Option ByteArray := do
  let k := key p role
  guard (RecordCbor.slash (.text k))
  let a ← outputs.lookup k
  get a

def read (get : Fetch) (outputs : Outputs) (p : Path) :=
  roles.mapM (one get outputs p)

def bound (r : Reader) (outputs : Outputs) (w : Lock) :=
  decide (read (resolve r) outputs w.path = some w.graphs)

-- Role order is the order of the four signed names. An absent path
-- yields a successful null observation. An unreadable, malformed or
-- pre-cut redacted lockfile fails closed.
def file (removed : List Digest) (p : Path) (xs : TreeSplice.Leaves) :
    Option (Option Digest) := do
  match xs.lookup p with
  | none => return none
  | some value =>
    let a ← ResidualFiles.plain value
    guard (a.blob ∉ removed ∧ a.representation ∉ removed)
    return some a.blob

def treeBindings (removed : List Digest) (trees : List TreeSplice.Leaves) (w : Lock) :=
  trees.length == 4 && (trees.mapM (file removed w.path)).any fun bindings =>
    decide (w.graphs.mapM LockWitness.header = some bindings)

theorem required (ok : treeBindings removed trees w = true) :
    trees.length = 4 ∧ ∃ ids, trees.mapM (file removed w.path) = some ids ∧
      w.graphs.mapM LockWitness.header = some ids := by
  simpa [treeBindings,Option.any_eq_true] using ok

theorem absent (ok : file removed p leaves = some none) : leaves.lookup p = none := by
  unfold file at ok
  split at ok
  · assumption
  · simp [Option.bind_eq_some_iff] at ok

theorem live (ok : file removed p leaves = some (some d)) :
    ∃ a, ResidualFiles.regular leaves p = some a ∧ a.blob = d ∧
      d ∉ removed ∧ a.representation ∉ removed := by
  unfold file at ok
  split at ok
  · simp at ok
  next v hit =>
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨a,yes,auth,rfl⟩ := ok
    exact ⟨a,by simpa [ResidualFiles.regular,hit] using yes,rfl,auth⟩

theorem atRole {i : Nat} (ok : treeBindings removed trees w = true) (tree : trees[i]? = some rows)
    (bytes : w.graphs[i]? = some raw) :
    ∃ id', file removed w.path rows = some id' ∧ LockWitness.header raw = some id' := by
  obtain ⟨_,ids,seen,decoded⟩ := required ok
  have maps {α β : Type} {xs : List α} {ys : List β} {f : α → Option β} {x : α}
      (eq : xs.mapM f = some ys) (member : xs[i]? = some x) :
      ∃ y, ys[i]? = some y ∧ f x = some y := by
    clear tree bytes
    induction xs generalizing i ys with
    | nil => simp at member
    | cons h t ih =>
      simp [Option.bind_eq_some_iff] at eq
      obtain ⟨a,first,b,rest,rfl⟩ := eq
      cases i with
      | zero => simp at member; subst x; exact ⟨_,rfl,first⟩
      | succ i => exact ih (i := i) (ys := b) rest member
  obtain ⟨a,h,found⟩ := maps seen tree
  obtain ⟨b,h',bid⟩ := maps decoded bytes
  cases Option.some.inj (h.symm.trans h')
  exact ⟨_,found,bid⟩

theorem physical (h : resolve r a = some raw) :
    ∃ refs, closure r a = some refs ∧ checkedFile r a = some raw := by
  simpa [resolve,Option.bind_eq_some_iff] using h

variable {get : Fetch}

theorem signed (h : one get outputs p role = some raw) :
    RecordCbor.slash (.text (key p role)) = true ∧
    ∃ a, outputs.lookup (key p role) = some a ∧ get a = some raw := by
  simpa [one,guard,Option.bind_eq_some_iff] using h

theorem four (h : read get outputs p = some xs) :
    ∃ a b c d, xs = [a,b,c,d] ∧
      one get outputs p "prior" = some a ∧
      one get outputs p "approved" = some b ∧
      one get outputs p "base" = some c ∧
      one get outputs p "cand" = some d := by
  simp [read,roles,Option.bind_eq_some_iff] at h
  obtain ⟨a,A,_,⟨b,B,_,⟨c,C,_,⟨d,D,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  exact ⟨_,_,_,_,rfl,A,B,C,D⟩

theorem member (yes : bound r outputs w = true) (name : role ∈ roles) :
    ∃ a refs file, outputs.lookup (key w.path role) = some a ∧
      closure r a = some refs ∧ checkedFile r a = some file ∧ file ∈ w.graphs := by
  have eq := of_decide_eq_true yes
  obtain ⟨bs,mem,readOne⟩ := EvidenceClosure.allInputs eq name
  obtain ⟨a,lookup,bytes⟩ := (signed readOne).2
  obtain ⟨refs,ok,seen⟩ := physical bytes
  exact ⟨_,_,_,lookup,ok,seen,mem⟩

#print axioms required
#print axioms absent
#print axioms live
#print axioms atRole
#print axioms physical
#print axioms signed
#print axioms four
#print axioms member

end Wvn.LockGraphs
