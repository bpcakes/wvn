import ParentRank
import BlameRuns
import DagPages
import TrainOracle

/- Executable V03 candidates. Identifiers and content indexes are
   equality-preserving. The caller supplies per-parent line matches.
   Base-first priority does not depend on inter-parent input order. -/
namespace Wvn.DerivedOracle
open OracleCbor OracleArgs
open LineHistory

def vertex : Value → Option DagSlots.Vertex
  | .array [.nat r,ps] => return ⟨r,← numbers ps⟩
  | _ => none

def segment (s : DagSlots.Segment) :=
  Value.array [.nat 1,.nat 0,.nat s.low,.nat s.high,TrainOracle.natList s.parents,.nat s.head]

def dag (vs : List DagSlots.Vertex) :=
  if DagSlots.ordered vs && decide (vs.map DagSlots.Vertex.revision).Nodup then
    Value.array ((DagPages.wire vs).map segment)
  else .null

def site : Value → Option Site
  | .array [.nat i,.nat p,.nat j] => some ⟨i,p,j⟩
  | _ => none

def pair : Value → Option (Nat × Nat)
  | .array [.nat a,.nat b] => some (a,b)
  | _ => none

def attribution : Value → Option Attribution
  | .array [.nat r,.nat c,intent,task,.nat p] =>
    return ⟨r,c,← nat intent,← optional nat task,p⟩
  | _ => none

def revision : Value → Option (Attribution × List Nat)
  | .array [a,base,ps] => do
    let ids ← numbers ps
    guard (ids.length ≤ 64)
    return (← attribution a,ParentRank.rank (← optional nat base) ids)
  | _ => none

def line : Value → Option (Nat × List Site)
  | .array [.nat content,aligned] => return (content,← vector site aligned)
  | _ => none

structure File where
  key : Nat × Nat
  copied : Option (Nat × Nat)
  lines : List (Nat × List Site)

def file : Value → Option File
  | .array [k,c,ls] => return ⟨← pair k,← optional pair c,← vector line ls⟩
  | _ => none

def lookup (files : List File) (key : Nat × Nat) := files.find? (fun f => f.key == key)
def findLine (files : List File) (s : Site) := do
  let f ← lookup files (s.vertex,s.path)
  f.lines[s.line]?

def validFile (n : Nat) (files : List File) (f : File) :=
  decide (f.key.1 < n) &&
  f.copied.all (fun k => decide (k.1 < f.key.1) && (lookup files k).isSome) &&
  f.lines.all (fun l => l.2.all (fun a =>
    decide (a.vertex < f.key.1) && (findLine files a).isSome))

abbrev Rows := List (Attribution × List Nat)

def db (vs : Rows) (files : List File) : Index where
  parents := fun i => (vs[i]?.map Prod.snd).getD []
  copied := fun i p => (lookup files (i,p)).bind File.copied
  content := fun s => (findLine files s).map Prod.fst
  align := fun s => ((findLine files s).map Prod.snd).getD []
  source := fun i => (vs[i]?.map Prod.fst).getD ⟨0,0,0,none,0⟩

def span (s : BlameRuns.Span) :=
  Value.array [.nat 1,.nat s.start,.nat s.count,.nat s.source.revision,.nat s.source.change,
    .nat s.source.intent,LogOracle.optionNat s.source.task,.nat s.source.provenance]

def query (k : Nat × Nat) (n : Nat) := (List.range n).map (fun i => Site.mk k.1 k.2 i)

def build (vs : Rows) (files : List File) (k : Nat × Nat) := do
  let vs' := vs.reverse.map (fun (v : Attribution × List Nat) => DagSlots.Vertex.mk v.1.revision v.2)
  guard (vs.zipIdx.all (fun (v,i) => v.2.all (· < i)) && decide (vs'.map DagSlots.Vertex.revision).Nodup &&
    decide (files.map File.key).Nodup && files.all (validFile vs.length files))
  let f ← lookup files k
  BlameRuns.build (db vs files) (query k f.lines.length)

def compute (op : Nat) (args : List Value) : Option Value :=
  match op,args with
  | 240,[rows] => do return dag (← vector vertex rows).reverse
  | 241,[rows,fs,name] => do
    let some versions := vector revision rows | return .null
    let some spans := build versions (← vector file fs) (← pair name) | return .null
    return .array (spans.map span)
  | _,_ => none

theorem bases (ok : dag vs = .array segs) :
    segs = (DagPages.wire vs).map segment ∧
    ∀ a b c, DerivedData.MergeBase (DagSlots.read (DagPages.wire vs)) a b c ↔
      DerivedData.MergeBase (DagSlots.parent vs) a b c := by
  unfold dag at ok
  split at ok
  · exact ⟨(Value.array.inj ok).symm,fun _ _ _ => DerivedData.sameRelation (DagPages.exact vs)⟩
  · contradiction

theorem spans (ok : build vs fs k = some ss) :
    BlameRuns.fits 0 ss ∧ BlameRuns.maximal ss ∧ ∃ f, lookup fs k = some f ∧
    (query k f.lines.length).mapM (blame (db vs fs)) = some (BlameRuns.expand ss) := by
  simp [build,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,f,hit,result⟩ := ok
  obtain ⟨a,b,c,_⟩ := BlameRuns.complete result
  exact ⟨a,b,f,hit,c⟩

#print axioms bases
#print axioms spans

end Wvn.DerivedOracle
