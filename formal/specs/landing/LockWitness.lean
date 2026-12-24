import PolicyConfiguration
import LockReach
/- PS-WIRE-POL-01. Derive every endpoint from a canonical node. Match
   exact edges including dependency kind. Manifest stability and file
   confinement are proved by the carry-forward check at its input cut. -/
namespace Wvn.LockWitness
open LockEndpoint (Value)
open LockReach (Graph Edge closed)
open WireCbor (Data)
open RecordCbor SignedRecords

def nodeId := counted 1 512
def localNode := fields [counted 1 256,counted 1 256,path]
def external := fields [counted 1 256,counted 1 256,counted 1 2048,counted 1 256]
def node := tagged [localNode,external]
def edge := fields [nodeId,nodeId,num 0 2]
def graph := fields [version,bit,optional digest,many 0 65536 node,many 0 65536 edge,many 0 65536 nodeId]

def hexDigit (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def fullOid (oid : String) := decide (oid.length = 40 ∨ oid.length = 64) &&
  oid.toList.all hexDigit

def pinned (source pin : String) :=
  if source.startsWith "git+" then
    fullOid pin && decide ((source.splitOn "#").length = 2) && source.endsWith ("#" ++ pin)
  else (source.startsWith "registry+" || source.startsWith "sparse+") && !pin.isEmpty

def readNode : Data → Option Value
  | .array [.nat 0,.array [.text name,.text ver,.text manifest]] =>
      some (.workspace name ver manifest)
  | .array [.nat 1,.array [.text name,.text ver,.text uri,.text pin]] =>
      if pinned uri pin then some (.dependency name ver uri pin) else none
  | _ => none

def decodeNode (raw : ByteArray) : Option Value := do
  let value ← decode raw
  guard (node value)
  readNode value

def cleanId (raw : ByteArray) : Option String := do
  let value ← decodeNode raw
  match value with
  | .workspace .. => return LockEndpoint.identifier value
  | _ => none

def readEdge : Data → Option Edge
  | .array [.text a,.text b,.nat kind] => some (a,b,kind)
  | _ => none

def localIds (id' : String) : Value → Option String
  | .workspace .. => some id'
  | _ => none

-- A missing lockfile has no graph. Sort the *reachable identifiers*
-- independently of the order of the node and edge arrays.
def graphBlob : Data → Option (Option SequenceWire.Digest)
  | .array [_,_,bid,.array ns,.array es,.array rs] => do
    let blob ← SequenceWire.readDigest bid
    let names ← rs.mapM PolicyConfiguration.str
    guard (names.Pairwise (· < ·))
    guard (blob.isSome || (ns.isEmpty && es.isEmpty && rs.isEmpty))
    return blob
  | _ => none

def header (raw : ByteArray) : Option (Option SequenceWire.Digest) := do
  let value ← decode raw
  guard (graph value)
  graphBlob value

theorem absent {names : List Data} (h : graphBlob (.array [v,f,key,.array nodes,.array edges,.array names]) =
    some none) : key = .null ∧ nodes = [] ∧ edges = [] ∧ names = [] := by
  simp [graphBlob,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,read,_,_,_,empty,rfl⟩ := h
  have nul : key = .null := by
    cases key <;> simp [SequenceWire.readDigest,Option.map_eq_some_iff] at read ⊢
  exact ⟨nul,empty rfl⟩

theorem sorted (h : graphBlob (.array [v,f,key,.array ns,.array es,.array rs]) = some blob) :
    ∃ names, rs.mapM PolicyConfiguration.str = some names ∧ names.Pairwise (· < ·) := by
  simp [graphBlob,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,names,read,order,_⟩ := h
  exact ⟨names,read,order⟩

def parse : Data → Option Graph
  | .array [_,.nat f,_,.array ns,.array es,.array rs] => do
    let values ← ns.mapM readNode
    let ids := values.map LockEndpoint.identifier
    let roots := values.filterMap fun v => localIds (LockEndpoint.identifier v) v
    let g : Graph := ⟨f,ids,roots,← es.mapM readEdge,← rs.mapM PolicyConfiguration.str⟩
    guard (closed g && ids.all (fun k => decide (1 ≤ k.toUTF8.size ∧ k.toUTF8.size ≤ 512)))
    return g
  | _ => none

def read (bs : ByteArray) : Option Graph := do
  let value ← decode bs
  guard (graph value && (graphBlob value).isSome)
  parse value

def externalOrLocal (allowed : List String) (base approved out : Graph) :=
  out.ids.all fun k => decide ((k ∈ out.localNodes → k ∈ allowed) ∧
    (k ∈ base.ids ∨ k ∈ approved.ids))

def retained (stable : List String) (before approved base out : Graph) :=
  decide (before.format = out.format ∧ approved.format = out.format ∧ base.format = out.format) &&
  externalOrLocal stable base approved out &&
  out.edges.all (fun e => decide (e ∈ base.edges ∨ e ∈ approved.edges)) &&
  approved.ids.all (fun n => decide (n ∈ before.ids ∨ n ∈ out.ids)) &&
  approved.edges.all (fun e => decide (e ∈ before.edges ∨ e ∈ out.edges))

def removed (before approved base out : Graph) :=
  before.ids.all (fun n => decide (n ∈ approved.ids ∨ n ∈ base.reachable ∨ n ∉ out.ids)) &&
  before.edges.all (fun e => decide (e ∈ approved.edges ∨ LockReach.required base e = true ∨ e ∉ out.edges))

def union (stable : List String) (before approved base out : Graph) :=
  (retained stable before approved base out && removed before approved base out) &&
    decide (base.ids ⊆ base.reachable ∧ out.ids ⊆ out.reachable)

theorem noOrphans (ok : union stable prior approved base out = true)
    (b : closed base = true) (d : closed out = true) :
    (∀ n ∈ base.ids, LockReach.Path base n) ∧ (∀ n ∈ out.ids, LockReach.Path out n) := by
  obtain ⟨coversBase,coversCand⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  exact ⟨fun _ h => (LockReach.exactSet b).mp (coversBase h),
    fun _ h => (LockReach.exactSet d).mp (coversCand h)⟩

def check (stable : List String) (raw : List ByteArray) :=
  (raw.mapM read).any fun
    | [a,b,c,d] => union stable a b c d
    | _ => false

theorem git (ok : pinned src p = true) (fromGit : src.startsWith "git+" = true) :
    (p.length = 40 ∨ p.length = 64) ∧ p.toList.all hexDigit = true ∧
    (src.splitOn "#").length = 2 ∧ src.endsWith ("#" ++ p) = true := by
  simp only [pinned,fromGit,if_true,fullOid,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem endpoints (ok : closed g = true) (m : (x,y,k) ∈ g.edges) :
    x ∈ g.ids ∧ y ∈ g.ids ∧ (x ∈ g.reachable → y ∈ g.reachable) :=
  LockReach.links ok m

theorem obligations (ok : union stable prior approved base out = true) :
    (∀ n ∈ out.ids, n ∈ out.localNodes → n ∈ stable) ∧
    (∀ n ∈ out.ids, n ∈ base.ids ∨ n ∈ approved.ids) ∧
    (∀ e ∈ out.edges, e ∈ base.edges ∨ e ∈ approved.edges) ∧
    (∀ n ∈ approved.ids, n ∉ prior.ids → n ∈ out.ids) ∧
    (∀ e ∈ approved.edges, e ∉ prior.edges → e ∈ out.edges) := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simp only [retained,externalOrLocal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,nodes⟩,edges⟩,added⟩,extra⟩ := ok
  refine ⟨fun n m => (nodes n m).1,fun n m => (nodes n m).2,edges,?_,?_⟩
  · exact fun n m no => (added n m).resolve_left no
  · exact fun e m no => (extra e m).resolve_left no

theorem removals (ok : union stable prior approved base out = true)
    (graphOk : closed base = true) :
    (∀ n ∈ prior.ids, n ∉ approved.ids → n ∈ out.ids → LockReach.Path base n) ∧
    (∀ e ∈ prior.edges, e ∉ approved.edges → e ∈ out.edges →
      e ∈ base.edges ∧ LockReach.Path base e.1) := by
  have must := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [removed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at must
  constructor
  · intro n was deleted restored
    have needed := ((must.1 n was).resolve_left deleted).resolve_right (fun no => no restored)
    exact (LockReach.exactSet graphOk).mp needed
  · rintro ⟨x,y,k⟩ was deleted restored
    have needed := ((must.2 _ was).resolve_left deleted).resolve_right (fun no => no restored)
    exact (LockReach.necessary graphOk).mp needed

theorem verified (h : read raw = some g) : closed g = true := by
  simp [read,guard,Option.bind_eq_some_iff] at h
  obtain ⟨value,_,_,proof⟩ := h
  unfold parse at proof
  split at proof
  · simp [guard,Option.bind_eq_some_iff] at proof
    obtain ⟨_,_,_,_,_,_,⟨ok,_⟩,rfl⟩ := proof
    exact ok
  · contradiction

theorem widths (h : read raw = some g) (hit : key ∈ g.ids) :
    1 ≤ key.toUTF8.size ∧ key.toUTF8.size ≤ 512 := by
  simp [read,guard,Option.bind_eq_some_iff] at h
  obtain ⟨value,_,_,proof⟩ := h
  unfold parse at proof
  split at proof
  · simp [guard,Option.bind_eq_some_iff] at proof
    obtain ⟨_,_,_,_,_,_,⟨_,yes⟩,rfl⟩ := proof
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp hit
    simpa using yes v m
  · contradiction

theorem four (yes : check clean [a,b,c,d] = true) :
    ∃ prior approved base out,
      read a = some prior ∧ read b = some approved ∧ read c = some base ∧ read d = some out ∧
      closed prior = true ∧ closed approved = true ∧ closed base = true ∧ closed out = true ∧
      union clean prior approved base out = true := by
  simp [check,List.mapM_cons,Option.any_eq_true,Option.bind_eq_some_iff] at yes
  obtain ⟨_,⟨x,one,_,⟨y,two,_,⟨z,three,_,⟨v,last,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ok⟩ := yes
  exact ⟨x,y,z,v,one,two,three,last,verified one,verified two,verified three,verified last,ok⟩

#print axioms absent
#print axioms sorted
#print axioms noOrphans
#print axioms git
#print axioms endpoints
#print axioms obligations
#print axioms removals
#print axioms verified
#print axioms widths
#print axioms four

end Wvn.LockWitness
