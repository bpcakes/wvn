import DerivedWire
import ScopeRoots
/- sharded MUT-DER-01. Exact literal search using the first three bytes as
   a required posting. Short queries scan directly. A changed, added
   or unindexed file uses the requested Tree, even at a stale cut. -/
namespace Wvn.SearchCut
open WireCbor WireFields

abbrev Bytes := List UInt8

def occurs (q : Bytes) : Bytes → Bool
  | [] => q.isEmpty
  | x::xs => q.isPrefixOf (x::xs) || occurs q xs

theorem necessary (q data : Bytes) (hit : occurs q data = true) :
    occurs (q.take 3) data = true := by
  induction data with
  | nil => cases q <;> simp [occurs] at hit ⊢
  | cons x rest ih =>
    rw [occurs,Bool.or_eq_true] at hit ⊢
    rcases hit with now | later
    · exact .inl (List.isPrefixOf_iff_prefix.mpr
        ((List.take_prefix 3 q).trans (List.isPrefixOf_iff_prefix.mp now)))
    · exact .inr (ih later)

structure Probe where
  query : Bytes
  old : Option Bytes
  posted : Bool

def complete (s : Probe) := s.old.all fun data =>
  decide (s.query.length < 3) || (!occurs (s.query.take 3) data || s.posted)

def candidate (s : Probe) (data : Bytes) :=
  decide (s.old ≠ some data ∨ s.query.length < 3) || s.posted

def result (s : Probe) (allowed : Bool) (data : Bytes) :=
  allowed && candidate s data && occurs s.query data

theorem faithful (ok : complete s = true) :
    result s allowed data = (allowed && occurs s.query data) := by
  by_cases hit : occurs s.query data = true
  · have selected : candidate s data = true := by
      by_cases unchanged : s.old = some data
      · simp [complete,unchanged,necessary _ _ hit] at ok
        simp [candidate,unchanged,ok]
      · simp [candidate,unchanged]
    simp [result,selected]
  · simp [result,show occurs s.query data = false from Bool.eq_false_iff.mpr hit]

theorem parity (a : complete s = true) (b : complete t = true)
    (same : s.query = t.query) : result s allowed data = result t allowed data := by
  rw [faithful a,faithful b,same]

theorem denied : result s false data = false := by simp [result]

structure File where
  id : ByteArray
  body : Bytes
  path : BonsaiWire.Path

def parseFile : Data → Option File
  | .array [.text path,.bytes b] => return ⟨path.toUTF8,b.toList,← RepoPath.normalized path.toUTF8⟩
  | _ => none

def files : Data → Option (List File)
  | .array rows => do
    let fs ← rows.mapM parseFile
    guard (RepoPath.check (fs.map File.id))
    return fs
  | _ => none

def posting (q : Bytes) (rows : List Data) (n : Nat) :=
  rows.any fun x => match x with
    | .array [.bytes term,.array indices] =>
      decide (term.toList = q.take 3) && indices.any (fun i => decide (DerivedWire.docIndex i = n))
    | _ => false

def probe (old : List File) (q : Bytes) (rows : List Data) (f : File) : Probe :=
  let matchAt := old.zipIdx.find? fun p => decide (p.1.id = f.id)
  ⟨q,matchAt.map (fun p => p.1.body),matchAt.any (fun p => posting q rows p.2)⟩

def exactHit (g : ScopeRoots.Grant) (q : Bytes) (f : File) :=
  ScopeRoots.read g f.path && occurs q f.body

def search (g : ScopeRoots.Grant) (q : Bytes) (old current : List File)
    (rows : List Data) : Option (List ByteArray) := do
  let pred := fun f => probe old q rows f
  guard (current.all (fun f => complete (pred f)))
  let hits := current.filter fun f => result (pred f) (ScopeRoots.read g f.path) f.body
  return hits.map File.id

theorem exact (ok : search g q old current rows = some paths) :
    paths = (current.filter (exactHit g q)).map File.id := by
  simp [search,guard,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨ready,rfl⟩ := ok
  apply congrArg (List.map File.id)
  apply List.filter_congr
  intro f yes
  exact faithful (ready f yes)

theorem allWatermarks (a : search g q old current rows = some hits)
    (b : search g q base current other = some out) : hits = out :=
  (exact a).trans (exact b).symm

def evaluate (claim query input : ByteArray) : Option (List ByteArray) := do
  let c ← TokenWire.body claim
  guard (TokenWire.grantsVerb c.verbs .read)
  let grant ← ScopeRoots.policy c
  let .array [base,target,segment,rev] ← ProtocolCbor.read input | none
  let old ← files base
  let current ← files target
  let postings : List Data ← match segment,rev with
    | .null,.null => do
      guard old.isEmpty
      pure []
    | .array [.nat 1,.bytes id,paths,.array ps],.bytes expected => do
      guard (DerivedWire.trigram segment)
      guard (id = expected ∧ strings paths = some (old.map File.id))
      pure ps
    | _,_ => none
  search grant query.toList old current postings

#print axioms necessary
#print axioms faithful
#print axioms parity
#print axioms denied
#print axioms exact
#print axioms allWatermarks
end Wvn.SearchCut
