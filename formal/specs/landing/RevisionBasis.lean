import LandingGroup
/- PS-WIRE-TREE-02, PS-WIRE-POL-01 and PS-WIRE-LOG-05.
   An Approval names the base Tree, whereas a LandedRevisionItem names
   the base Revision. Resolve both sides through kind 6 before relating
   the two cuts or invoking the direct restack rule. -/
namespace Wvn.RevisionBasis
open WireCbor (Data)
open SequenceWire (Digest)
open EntryMerkle (Hash)
open LandingGroup (Row)

structure Header where
  repo : String
  change : String
  base : Option Digest
  root : Digest
  intent : Digest
  description : Option Digest
  tip : Bool
  origin : Nat
  created : Nat
  actor : String
  sponsor : String
  thread : String
  deriving DecidableEq

def read : Data → Option Header
  | .array [_,.text r,.text c,base,_,_,root,intent,.flag tip,.nat origin,description,
      .array [.text a,_,.text s,_,_,.text t,_,_],.nat created] =>
    return ⟨r,c,← SequenceWire.readDigest base,← Digest.read root,
      ← Digest.read intent,← SequenceWire.readDigest description,tip,origin,created,a,s,t⟩
  | _ => none

def fetch (h : Hash) (rev : Digest) (raw : ByteArray) : Option Header := do
  guard (MemberInput.identify h rev.alg 6 raw = some rev)
  read (← RecordCbor.decode raw)

def base (h : Hash) (repo : String) : Option Digest → Option ByteArray → Option (Option Digest)
  | none,none => some none
  | some rev,some raw => do
    let x ← fetch h rev raw
    guard (x.repo = repo)
    return some x.root
  | _,_ => none

structure Pair where
  header : ByteArray
  prior : Option ByteArray

def subject (rev : Digest) (beforeTree : Option Digest) (x : Header) : ApprovalAuthority.Target :=
  ⟨x.repo,x.change,rev,x.root,beforeTree,x.actor,x.sponsor,x.thread,x.created⟩

def source (h : Hash) (rev : Digest) (p : Pair) : Option ApprovalAuthority.Target := do
  let x ← fetch h rev p.header
  return subject rev (← base h x.repo x.base p.prior) x

def ended (x : Row) (y : Header) :=
  decide (x.approval.repo = y.repo ∧ x.change = y.change ∧ x.base = y.base ∧
    x.root = y.root ∧ x.intent = y.intent ∧ x.last = y.tip)

def destination (h : Hash) (row : Row) (p : Pair) : Option (Option Digest) := do
  let x ← fetch h row.revision p.header
  guard (ended row x)
  base h x.repo x.base p.prior

variable {h : Hash}

theorem indexed (ok : fetch h rev raw = some x) :
    MemberInput.identify h rev.alg 6 raw = some rev ∧
    ∃ header, RecordCbor.decode raw = some header ∧ read header = some x ∧
      CoreRevision.revision header = true := by
  simp [fetch,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨found,v,decoded,readV⟩ := ok
  obtain ⟨msg,preimage,_⟩ := (MemberInput.exactInput found).2.2
  obtain ⟨_,y,dec,_,valid⟩ := MemberInput.standalone
    (show MemberInput.encoded "wvn-rev-v1" CoreRevision.revision raw = some msg from preimage)
  cases Option.some.inj (dec.symm.trans decoded)
  exact ⟨found,_,dec,readV,valid⟩

theorem absent (ok : base h r rev prior = some t) : t = none ↔ rev = none := by
  unfold base at ok
  split at ok
  · cases ok; simp
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨x,_,_,rfl⟩ := ok
    simp
  · contradiction

theorem original (ok : source h rev p = some q) :
    ∃ x t, fetch h rev p.header = some x ∧ base h x.repo x.base p.prior = some t ∧
      q = subject rev t x ∧ (q.base = none ↔ x.base = none) := by
  simp [source,Option.bind_eq_some_iff] at ok
  obtain ⟨x,a,t,b,rfl⟩ := ok
  exact ⟨x,t,a,b,rfl,absent b⟩

theorem landing (ok : destination h row p = some t) :
    ∃ x, fetch h row.revision p.header = some x ∧
      base h x.repo x.base p.prior = some t ∧
      row.approval.repo = x.repo ∧ row.change = x.change ∧ row.base = x.base ∧
      row.root = x.root ∧ row.intent = x.intent ∧ row.last = x.tip := by
  simp [destination,ended,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨x,f,eq,prior⟩ := ok
  exact ⟨x,f,prior,eq⟩

#print axioms indexed
#print axioms absent
#print axioms original
#print axioms landing

end Wvn.RevisionBasis
